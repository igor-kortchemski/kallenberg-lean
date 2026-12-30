/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.FunctionalConvergence.ChainModels
public import Kallenberg.Internal.FunctionalConvergence.TransitionTests
public import Kallenberg.Internal.FunctionalConvergence.CompactProducts
public import Kallenberg.Internal.FunctionalConvergence.StoppedDistances
public import Kallenberg.Internal.FunctionalConvergence.BranchTests
public import Kallenberg.Internal.FunctionalConvergence.EmbeddingLimits
public import Kallenberg.Internal.FunctionalConvergence.SquareRootLaw
-- `import all` for the private `continuous_encode`, `encode_coe_of_nonneg`, `measurable_eval_solution`
import all Kallenberg.Internal.FunctionalConvergence.BranchTests
import Kallenberg.Internal.JumpProcess.GeneratingFunctions
-- `import all` for the private `measurable_of_hasTransitionKernels`, `timeChange`, `hasTransitionKernels_timeChange`
import all Kallenberg.Internal.Markov.PathLaws
import Kallenberg.VagueConvergence.DefinitionsMeasurePaths
import Kallenberg.Internal.VagueConvergence.ProjectionChecks
import Mathlib.Analysis.SpecificLimits.Basic
import Kallenberg.FunctionalConvergence.PathSpaceChecks
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Metrizable.Uniformity

/-! # Auxiliary results: Branching paths converge to the square-root diffusion

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.BranchingProcessLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

namespace BranchingLimit

/-- The floor index `⌊n t⌋` of the discrete time grid. -/
private noncomputable def floorIndex (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(n : ℝ≥0) * t⌋₊

/-- The floor index is monotone in time. -/
private lemma monotone_floorIndex (n : ℕ) : Monotone (floorIndex n) := by
  intro s t hst
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))

/-- The floor index is also `⌊t / n⁻¹⌋`. -/
private lemma floor_div_inv (n : ℕ) (t : ℝ≥0) :
    ⌊t / ((n : ℝ≥0)⁻¹)⌋₊ = floorIndex n t := by
  rw [floorIndex, div_inv_eq_mul, mul_comm]

/-- The encoding of `ℝ≥0` into the unit interval, `x ↦ exp (-x)`. -/
private noncomputable def encodeState : ℝ≥0 → unitInterval :=
  fun x => BranchTests.encode (x : ℝ)

/-- The encoding of `ℝ≥0` into the unit interval is continuous. -/
private lemma continuous_encodeState : Continuous encodeState :=
  BranchTests.continuous_encode.comp continuous_subtype_val

/-- The real value of the encoding on `ℝ≥0`. -/
private lemma encodeState_coe (x : ℝ≥0) :
    (encodeState x : ℝ) = Real.exp (-(x : ℝ)) :=
  BranchTests.encode_coe_of_nonneg x.2

/-- The encoding of `ℝ≥0` into the unit interval is positive. -/
private lemma encodeState_pos (x : ℝ≥0) : 0 < (encodeState x : ℝ) := by
  rw [encodeState_coe]
  exact Real.exp_pos _

/-- The encoding of `ℝ≥0` into the unit interval is strictly antitone. -/
private lemma strictAnti_encodeState : StrictAnti encodeState := by
  intro x y hxy
  have hx0 : 0 ≤ (x : ℝ) := x.2
  have hy0 : 0 ≤ (y : ℝ) := y.2
  have hxy' : (x : ℝ) < (y : ℝ) := hxy
  rw [← Subtype.coe_lt_coe]
  change (encodeState y : ℝ) < (encodeState x : ℝ)
  rw [encodeState_coe y, encodeState_coe x]
  exact Real.exp_strictMono (by linarith)

/-- The range of the encoding of `ℝ≥0` is order-connected. -/
private lemma ordConnected_range_encodeState : Set.OrdConnected (Set.range encodeState) := by
  rw [Set.ordConnected_iff]
  intro a ha _ _ _ c hc
  obtain ⟨x, rfl⟩ := ha
  have hc_pos : 0 < (c : ℝ) :=
    (encodeState_pos x).trans_le (Subtype.coe_le_coe.2 hc.1)
  have hc_le_one : (c : ℝ) ≤ 1 := c.2.2
  have hlog_nonpos : Real.log (c : ℝ) ≤ 0 := by
    have := Real.log_le_log hc_pos hc_le_one
    simpa using this
  let z : ℝ≥0 := ⟨-Real.log (c : ℝ), neg_nonneg.2 hlog_nonpos⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  rw [encodeState_coe z]
  have hz : (z : ℝ) = -Real.log (c : ℝ) := rfl
  rw [hz, neg_neg, Real.exp_log hc_pos]

/-- The order dual of the encoding of `ℝ≥0` is strictly monotone. -/
private lemma strictMono_encodeState_dual :
    StrictMono (fun x : ℝ≥0 => OrderDual.toDual (encodeState x)) := by
  intro x y hxy
  exact OrderDual.toDual_lt_toDual.2 (strictAnti_encodeState hxy)

/-- The range of the order dual of the encoding is order-connected. -/
private lemma ordConnected_range_encodeState_dual :
    Set.OrdConnected (Set.range (fun x : ℝ≥0 => OrderDual.toDual (encodeState x))) := by
  rw [Set.ordConnected_iff]
  intro a ha b hb hab c hc
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have hmem : OrderDual.ofDual c ∈ Set.Icc (encodeState y) (encodeState x) := by
    constructor
    · exact OrderDual.ofDual_le_ofDual.2 hc.2
    · exact OrderDual.ofDual_le_ofDual.2 hc.1
  have hy : encodeState y ∈ Set.range encodeState := ⟨y, rfl⟩
  have hx : encodeState x ∈ Set.range encodeState := ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := ordConnected_range_encodeState.out hy hx hmem
  refine ⟨z, ?_⟩
  change OrderDual.toDual (encodeState z) = c
  rw [hz, OrderDual.toDual_ofDual]

/-- The encoding of `ℝ≥0` into the unit interval is a topological embedding. -/
private lemma isEmbedding_encodeState : Topology.IsEmbedding encodeState := by
  have hdual : Topology.IsEmbedding
      (fun x : ℝ≥0 => OrderDual.toDual (encodeState x)) :=
    strictMono_encodeState_dual.isEmbedding_of_ordConnected ordConnected_range_encodeState_dual
  change Topology.IsEmbedding (OrderDual.toDual ∘ encodeState) at hdual
  exact Topology.IsEmbedding.of_comp continuous_encodeState continuous_toDual hdual

/-- Postcomposition with the encoding of `ℝ≥0` into the unit interval on càdlàg paths. -/
private noncomputable def encodeNN :
    CadlagMap ℝ≥0 ℝ≥0 → CadlagMap ℝ≥0 unitInterval :=
  CadlagMap.postcomp ⟨encodeState, continuous_encodeState⟩

/-- Postcomposition with the encoding of `ℝ≥0` into the unit interval is inducing. -/
private lemma isInducing_encodeNN : Topology.IsInducing encodeNN :=
  EmbeddingLimits.isInducing_cadlagMap_postcomp isEmbedding_encodeState

/-- Postcomposition with the encoding of `ℝ≥0` into the unit interval is continuous. -/
private lemma continuous_encodeNN : Continuous encodeNN :=
  Kallenberg.Internal.VagueConvergence.continuous_cadlagMap_postcomp _

/-- The scaled population process in `ℝ≥0`. -/
private noncomputable def popPath (n : ℕ) {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω) :
    CadlagMap ℝ≥0 ℝ≥0 :=
  ⟨fun t => (X (floorIndex n t) ω : ℝ≥0) / (n : ℝ≥0), by
    have h := isCadlag_comp_floor_div
      (y := fun j : ℕ => (X j ω : ℝ≥0) / (n : ℝ≥0)) ((n : ℝ≥0)⁻¹)
    simpa only [floor_div_inv] using h⟩

/-- The encoded scaled population process in the unit interval. -/
private noncomputable def popEncoded (n : ℕ) {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω) :
    CadlagMap ℝ≥0 unitInterval :=
  encodeNN (popPath n X ω)

/-- The solution of the square-root equation, projected to `ℝ≥0`. -/
private noncomputable def solutionNN {Ω : Type*} (Z : Ω → C(ℝ≥0, Fin 1 → ℝ)) (ω : Ω) :
    CadlagMap ℝ≥0 ℝ≥0 :=
  ⟨fun t => Real.toNNReal (Z ω t 0), by
    have hcont : Continuous fun t : ℝ≥0 => Z ω t 0 :=
      (continuous_apply (0 : Fin 1)).comp (Z ω).continuous
    exact (continuous_real_toNNReal.comp hcont).isCadlag⟩

/-- The encoded solution of the square-root equation in the unit interval. -/
private noncomputable def solutionEncoded {Ω : Type*} (Z : Ω → C(ℝ≥0, Fin 1 → ℝ)) (ω : Ω) :
    CadlagMap ℝ≥0 unitInterval :=
  encodeNN (solutionNN Z ω)

/-- The encoded value of the scaled population at a time. -/
private lemma popEncoded_apply (n : ℕ) {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω) (t : ℝ≥0) :
    popEncoded n X ω t = BranchTests.encode ((X (floorIndex n t) ω : ℝ) / (n : ℝ)) := by
  change BranchTests.encode (((X (floorIndex n t) ω : ℝ≥0) / (n : ℝ≥0) : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]

/-- The encoded value of the projected solution at a time. -/
private lemma solutionEncoded_apply {Ω : Type*} (Z : Ω → C(ℝ≥0, Fin 1 → ℝ)) (ω : Ω) (t : ℝ≥0) :
    solutionEncoded Z ω t =
      BranchTests.encode (((Real.toNNReal (Z ω t 0) : ℝ≥0) : ℝ)) := rfl

/-- The encoding identifies `x` and its nonnegative part. -/
private lemma encode_toNNReal (x : ℝ) :
    BranchTests.encode ((Real.toNNReal x : ℝ≥0) : ℝ) = BranchTests.encode x := by
  by_cases hx : 0 ≤ x
  · rw [Real.coe_toNNReal x hx]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [Real.toNNReal_of_nonpos hx']
    apply Subtype.ext
    change Real.exp (-(max (0 : ℝ) 0)) = Real.exp (-(max x 0))
    rw [max_eq_right hx', max_self]

/-- The encoded scaled population is adapted to the floor filtration. -/
private lemma adapted_popEncoded {ν : Measure ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℕ} {F : Filtration ℕ m}
    (hX : HasTransitionKernels X F (fun i j ↦ bienaymeKernel ν ^ (j - i)) P) (n : ℕ) :
    Adapted (Kallenberg.Internal.Markov.timeChange F (monotone_floorIndex n)) (fun t ω => popEncoded n X ω t) := by
  intro t
  change Measurable[F (floorIndex n t)] (fun ω => popEncoded n X ω t)
  have hmeas : Measurable[F (floorIndex n t)] (X (floorIndex n t)) := hX.adapted _
  have hg : Measurable fun j : ℕ => BranchTests.encode ((j : ℝ) / (n : ℝ)) :=
    measurable_of_countable _
  have hcomp : Measurable[F (floorIndex n t)]
      (fun ω => BranchTests.encode ((X (floorIndex n t) ω : ℝ) / (n : ℝ))) :=
    hg.comp hmeas
  simpa only [popEncoded_apply] using hcomp

/-- The encoded solution is adapted to its filtration. -/
private lemma adapted_solutionEncoded {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {Z : Ω' → C(ℝ≥0, Fin 1 → ℝ)} {G : Filtration ℝ≥0 m'}
    (hZ : Adapted G (fun t ω => Z ω t)) :
    Adapted G (fun t ω => solutionEncoded Z ω t) := by
  intro t
  have h1 : Measurable[G t] (fun ω => Z ω t) := hZ t
  have h2 : Measurable[G t] (fun ω => Z ω t 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp h1
  have h3 : Measurable[G t] (fun ω => Real.toNNReal (Z ω t 0)) :=
    continuous_real_toNNReal.measurable.comp h2
  have h4 : Measurable[G t]
      (fun ω => BranchTests.encode (((Real.toNNReal (Z ω t 0) : ℝ≥0) : ℝ))) :=
    continuous_encodeState.measurable.comp h3
  simpa only [solutionEncoded_apply] using h4

/-- The scaled population process is measurable when each `X k` is measurable. -/
private lemma measurable_popPath (n : ℕ) {Ω : Type*} {m : MeasurableSpace Ω}
    {X : ℕ → Ω → ℕ} (hXm : ∀ k, Measurable (X k)) :
    Measurable (popPath n X) := by
  rw [Kallenberg.measurable_cadlagMap_iff]
  intro t
  have hg : Measurable fun j : ℕ => (j : ℝ≥0) / (n : ℝ≥0) :=
    measurable_of_countable _
  exact hg.comp (hXm (floorIndex n t))

/-- The encoded scaled population process is measurable. -/
private lemma measurable_popEncoded (n : ℕ) {Ω : Type*} {m : MeasurableSpace Ω}
    {X : ℕ → Ω → ℕ} (hXm : ∀ k, Measurable (X k)) :
    Measurable (popEncoded n X) :=
  continuous_encodeNN.measurable.comp (measurable_popPath n hXm)

/-- The projected solution is measurable when each evaluation is measurable. -/
private lemma measurable_solutionNN {Ω : Type*} {m : MeasurableSpace Ω}
    {Z : Ω → C(ℝ≥0, Fin 1 → ℝ)} (hZm : ∀ t, Measurable fun ω => Z ω t 0) :
    Measurable (solutionNN Z) := by
  rw [Kallenberg.measurable_cadlagMap_iff]
  intro t
  exact continuous_real_toNNReal.measurable.comp (hZm t)

/-- The encoded solution is measurable. -/
private lemma measurable_solutionEncoded {Ω : Type*} {m : MeasurableSpace Ω}
    {Z : Ω → C(ℝ≥0, Fin 1 → ℝ)} (hZm : ∀ t, Measurable fun ω => Z ω t 0) :
    Measurable (solutionEncoded Z) :=
  continuous_encodeNN.measurable.comp (measurable_solutionNN hZm)

/-- The floor of a sum of two nonnegative reals is the sum of the floors or its successor. -/
private lemma floor_add_eq_or {a b : ℝ≥0} :
    ⌊a + b⌋₊ = ⌊a⌋₊ + ⌊b⌋₊ ∨ ⌊a + b⌋₊ = ⌊a⌋₊ + ⌊b⌋₊ + 1 := by
  let m : ℕ := ⌊a⌋₊ + ⌊b⌋₊
  have ha0 : (⌊a⌋₊ : ℝ≥0) ≤ a := Nat.floor_le zero_le
  have hb0 : (⌊b⌋₊ : ℝ≥0) ≤ b := Nat.floor_le zero_le
  have ha1 : a < (⌊a⌋₊ : ℝ≥0) + 1 := Nat.lt_floor_add_one a
  have hb1 : b < (⌊b⌋₊ : ℝ≥0) + 1 := Nat.lt_floor_add_one b
  have hlow : (m : ℝ≥0) ≤ a + b := by
    dsimp only [m]
    push_cast
    gcongr
  have hhigh : a + b < (m : ℝ≥0) + 2 := by
    calc a + b < ((⌊a⌋₊ : ℝ≥0) + 1) + ((⌊b⌋₊ : ℝ≥0) + 1) := add_lt_add ha1 hb1
      _ = (m : ℝ≥0) + 2 := by
        dsimp only [m]
        push_cast
        ring
  have hfl_low : m ≤ ⌊a + b⌋₊ := Nat.le_floor hlow
  have hfl_high : ⌊a + b⌋₊ < m + 2 := by
    rw [Nat.floor_lt zero_le]
    simpa [Nat.cast_add, Nat.cast_ofNat] using hhigh
  omega

/-- Under the floor time change, the time lag is the floor of the increment or its successor. -/
private lemma floorIndex_add_eq_or (n : ℕ) (s d : ℝ≥0) :
    floorIndex n (s + d) = floorIndex n s + floorIndex n d ∨
      floorIndex n (s + d) = floorIndex n s + floorIndex n d + 1 := by
  have hmul : (n : ℝ≥0) * (s + d) = (n : ℝ≥0) * s + (n : ℝ≥0) * d := by ring
  simpa only [floorIndex, hmul] using floor_add_eq_or (a := (n : ℝ≥0) * s) (b := (n : ℝ≥0) * d)

/-- The grid lag over an increment `d` is `⌊n d⌋` or `⌊n d⌋ + 1`. -/
private lemma lag_eq_or (n : ℕ) (s d : ℝ≥0) :
    floorIndex n (s + d) - floorIndex n s = floorIndex n d ∨
      floorIndex n (s + d) - floorIndex n s = floorIndex n d + 1 := by
  rcases floorIndex_add_eq_or n s d with h | h
  · left
    omega
  · right
    omega

/-- The grid lag divided by `n` converges to `t - s`. -/
private lemma tendsto_lag_div (s t : ℝ≥0) (hst : s ≤ t) :
    Tendsto (fun n : ℕ => ((floorIndex n t - floorIndex n s : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 ((t : ℝ) - (s : ℝ))) := by
  have htend (a : ℝ≥0) :
      Tendsto (fun n : ℕ => ((floorIndex n a : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (a : ℝ)) := by
    refine ((tendsto_nat_floor_mul_div_atTop (a := (a : ℝ)) a.coe_nonneg).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply]
    rw [show floorIndex n a = ⌊(a : ℝ) * (n : ℝ)⌋₊ by
      dsimp only [floorIndex]
      change ⌊(((n : ℝ≥0) * a : ℝ≥0) : ℝ)⌋₊ = ⌊(a : ℝ) * (n : ℝ)⌋₊
      rw [NNReal.coe_mul, NNReal.coe_natCast, mul_comm]]
  refine (htend t).sub (htend s) |>.congr' ?_
  filter_upwards with n
  rw [Nat.cast_sub (monotone_floorIndex n hst)]
  ring

/-- The floor of `n d n`, divided by `n`, tends to zero when `d n → 0`. -/
private lemma tendsto_floorIndex_div_zero (d : ℕ → ℝ≥0) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (floorIndex n (d n) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hdR : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    have h := (NNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp hd
    exact h.congr (fun n => by rfl)
  have hupper : ∀ᶠ n in atTop, (floorIndex n (d n) : ℝ) / (n : ℝ) ≤ (d n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : (floorIndex n (d n) : ℝ) ≤ (n : ℝ) * (d n : ℝ) := by
      have h0 : (floorIndex n (d n) : ℝ≥0) ≤ (n : ℝ≥0) * d n := Nat.floor_le zero_le
      have h1 : ((floorIndex n (d n) : ℝ≥0) : ℝ) ≤ (((n : ℝ≥0) * d n : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 h0
      simpa [NNReal.coe_natCast] using h1
    have hle' : (floorIndex n (d n) : ℝ) ≤ (d n : ℝ) * (n : ℝ) := by linarith
    exact (div_le_iff₀ hnpos).2 hle'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdR ?_ hupper
  exact Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The successor of the floor of `n d n`, divided by `n`, tends to zero when `d n → 0`. -/
private lemma tendsto_floorIndex_add_one_div_zero (d : ℕ → ℝ≥0) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((floorIndex n (d n) + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 := tendsto_floorIndex_div_zero d hd
  have hone : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hadd := h1.add hone
  simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hadd

/-- The conditional expectation condition of
`CompactProducts.tendstoInFiniteDimDistribution_of_condExp` for the encoded processes. -/
private lemma conditional_condition {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ∫ k, (k : ℝ) ∂ν = 1) (hvar : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1)
    {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, ℕ → Ω n → ℕ} {𝓕 : ∀ n, Filtration ℕ (m n)}
    (hX : ∀ n, HasTransitionKernels (X n) (𝓕 n) (fun i j ↦ bienaymeKernel ν ^ (j - i)) (P n))
    {Z : Ω' → C(ℝ≥0, Fin 1 → ℝ)} {𝓖 : Filtration ℝ≥0 m'}
    {B : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    (hZ : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓖 P' B Z)
    (hZ0_nonneg : ∀ᵐ ω ∂P', 0 ≤ Z ω 0 0) :
    ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(unitInterval, ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ b : C(unitInterval, ℝ),
        (∀ᵐ ω ∂P', |P'[g ∘ (fun ω => solutionEncoded Z ω t) | 𝓖 s] ω -
          b (solutionEncoded Z ω s)| ≤ ε) ∧
        ∀ᶠ n in atTop, ∀ᵐ ω ∂P n,
          |(P n)[g ∘ (fun ω => popEncoded n (X n) ω t) | Kallenberg.Internal.Markov.timeChange (𝓕 n) (monotone_floorIndex n) s] ω -
            b (popEncoded n (X n) ω s)| ≤ ε := by
  intro s t hst g ε hε
  obtain ⟨b, -, hlimit, hseq⟩ := BranchTests.exists_continuous_approx_condExp (ν := ν) hmean hvar hZ hZ0_nonneg hst g hε
  refine ⟨b, ?_, ?_⟩
  · simpa only [Function.comp_def, solutionEncoded_apply, encode_toNNReal] using hlimit
  · let k : ℕ → ℕ := fun n => floorIndex n t - floorIndex n s
    have hk : Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 ((t : ℝ) - (s : ℝ))) :=
      tendsto_lag_div s t hst
    have hseqk := hseq k hk
    filter_upwards [hseqk] with n hn
    have hstep := TransitionTests.condExp_comp_eq_transitionOp (h := Kallenberg.Internal.Markov.hasTransitionKernels_timeChange (hX n) (monotone_floorIndex n)) hst
      (f := fun l : ℕ => g (BranchTests.encode ((l : ℝ) / (n : ℝ))))
      (measurable_of_countable _)
      ⟨‖g‖, fun l => by
        have := g.norm_coe_le_norm (BranchTests.encode ((l : ℝ) / (n : ℝ)))
        simpa [Real.norm_eq_abs] using this⟩
    have hstep' : (P n)[g ∘ (fun ω => popEncoded n (X n) ω t) | Kallenberg.Internal.Markov.timeChange (𝓕 n) (monotone_floorIndex n) s] =ᵐ[P n]
        fun ω => (bienaymeKernel ν ^ k n).transitionOp
          (fun l : ℕ => g (BranchTests.encode ((l : ℝ) / (n : ℝ)))) (X n (floorIndex n s) ω) := by
      have hfun : (fun l : ℕ => g (BranchTests.encode ((l : ℝ) / (n : ℝ)))) ∘
          (fun ω => X n (floorIndex n t) ω) =
          g ∘ (fun ω => popEncoded n (X n) ω t) := by
        funext ω
        simp only [Function.comp_apply]
        rw [popEncoded_apply]
      simpa only [hfun] using hstep
    filter_upwards [hstep'] with ω hω
    rw [hω]
    have hbound := hn (X n (floorIndex n s) ω)
    simpa only [popEncoded_apply] using hbound

/-- The complete floor index at zero is zero. -/
private lemma floorIndex_zero (n : ℕ) : floorIndex n 0 = 0 := by
  simp [floorIndex]

/-- Initial convergence for the encoded processes. -/
private lemma tendstoInDistribution_initial
    {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ν : Measure ℕ} {X : ∀ n, ℕ → Ω n → ℕ} {𝓕 : ∀ n, Filtration ℕ (m n)}
    (hX : ∀ n, HasTransitionKernels (X n) (𝓕 n) (fun i j ↦ bienaymeKernel ν ^ (j - i)) (P n))
    (hX0 : ∀ n, ∀ᵐ ω ∂P n, X n 0 ω = n)
    {Z : Ω' → C(ℝ≥0, Fin 1 → ℝ)} (hZadapted : ∀ t, Measurable fun ω => Z ω t 0)
    (hZ0 : ∀ᵐ ω ∂P', Z ω 0 0 = 1) :
    TendstoInDistribution (fun n (ω : Ω n) => popEncoded n (X n) ω 0) atTop
      (fun ω => solutionEncoded Z ω 0) P P' := by
  let c : unitInterval := BranchTests.encode (1 : ℝ)
  have hae_n : ∀ n, 1 ≤ n → (fun ω => popEncoded n (X n) ω 0) =ᵐ[P n] fun _ => c := by
    intro n hn
    filter_upwards [hX0 n] with ω hω
    rw [popEncoded_apply, floorIndex_zero, hω]
    have hnpos : 0 < n := by omega
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
    change BranchTests.encode ((n : ℝ) / (n : ℝ)) = BranchTests.encode 1
    rw [div_self hnne]
  have hae_Z : (fun ω => solutionEncoded Z ω 0) =ᵐ[P'] fun _ => c := by
    filter_upwards [hZ0] with ω hω
    rw [solutionEncoded_apply, hω]
    simp [c]
  have hmap_n : ∀ n, 1 ≤ n → (P n).map (fun ω => popEncoded n (X n) ω 0) = Measure.dirac c := by
    intro n hn
    rw [Measure.map_congr (hae_n n hn)]
    simp [Measure.map_const]
  have hmap_target : P'.map (fun ω => solutionEncoded Z ω 0) = Measure.dirac c := by
    rw [Measure.map_congr hae_Z]
    simp [Measure.map_const]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (Kallenberg.measurable_cadlagMap_iff.1
      (measurable_popEncoded n (fun k => Kallenberg.Internal.Markov.measurable_of_hasTransitionKernels (hX n) k)) 0).aemeasurable
  · exact (Kallenberg.measurable_cadlagMap_iff.1 (measurable_solutionEncoded hZadapted) 0).aemeasurable
  · have hlim_eventually :
        (fun _ : ℕ => (⟨Measure.dirac c, inferInstance⟩ : ProbabilityMeasure unitInterval)) =ᶠ[atTop]
          fun n => (⟨(P n).map (fun ω => popEncoded n (X n) ω 0), inferInstance⟩ :
            ProbabilityMeasure unitInterval) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      apply Subtype.ext
      exact (hmap_n n hn).symm
    have htarget :
        (⟨P'.map (fun ω => solutionEncoded Z ω 0), inferInstance⟩ : ProbabilityMeasure unitInterval) =
          (⟨Measure.dirac c, inferInstance⟩ : ProbabilityMeasure unitInterval) := by
      apply Subtype.ext
      exact hmap_target
    rw [htarget]
    exact Filter.Tendsto.congr' hlim_eventually tendsto_const_nhds

/-- Finite-dimensional convergence for the encoded processes. -/
private lemma tendstoInFiniteDimDistribution_encoded
    {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ∫ k, (k : ℝ) ∂ν = 1) (hvar : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1)
    {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, ℕ → Ω n → ℕ} {𝓕 : ∀ n, Filtration ℕ (m n)}
    (hX : ∀ n, HasTransitionKernels (X n) (𝓕 n) (fun i j ↦ bienaymeKernel ν ^ (j - i)) (P n))
    (hX0 : ∀ n, ∀ᵐ ω ∂P n, X n 0 ω = n)
    {Z : Ω' → C(ℝ≥0, Fin 1 → ℝ)} {𝓖 : Filtration ℝ≥0 m'}
    {B : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    (hZ : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓖 P' B Z)
    (hZ0 : ∀ᵐ ω ∂P', Z ω 0 0 = 1) :
    TendstoInFiniteDimDistribution
      (fun n t (ω : Ω n) => popEncoded n (X n) ω t)
      atTop (fun t (ω : Ω') => solutionEncoded Z ω t) Set.univ P P' := by
  have hZadapted : Adapted 𝓖 (fun t ω => Z ω t) := hZ.adapted
  have hZadapted_enc : Adapted 𝓖 (fun t ω => solutionEncoded Z ω t) :=
    adapted_solutionEncoded hZadapted
  have hZmeas : ∀ t, Measurable fun ω => Z ω t 0 := BranchTests.measurable_eval_solution hZ
  refine CompactProducts.tendstoInFiniteDimDistribution_of_condExp
    (X := fun n t (ω : Ω n) => popEncoded n (X n) ω t)
    (F := fun n => Kallenberg.Internal.Markov.timeChange (𝓕 n) (monotone_floorIndex n))
    (Z := fun t (ω : Ω') => solutionEncoded Z ω t)
    (G := 𝓖)
    (fun n => adapted_popEncoded (hX n) n)
    hZadapted_enc
    (tendstoInDistribution_initial hX hX0 hZmeas hZ0)
    (conditional_condition hmean hvar hX hZ (hZ0.mono fun ω h => by linarith))

/-- Aldous' increment condition for the encoded branching processes. -/
private lemma aldousCondition_encoded
    {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ∫ k, (k : ℝ) ∂ν = 1) (hvar : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1)
    {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, ℕ → Ω n → ℕ} {𝓕 : ∀ n, Filtration ℕ (m n)}
    (hX : ∀ n, HasTransitionKernels (X n) (𝓕 n) (fun i j ↦ bienaymeKernel ν ^ (j - i)) (P n))
    {Z : Ω' → C(ℝ≥0, Fin 1 → ℝ)} {𝓖 : Filtration ℝ≥0 m'}
    {B : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    (hZ : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓖 P' B Z)
    (hZ0 : ∀ᵐ ω ∂P', Z ω 0 0 = 1) :
    let Xe : ∀ n, Ω n → CadlagMap ℝ≥0 unitInterval := fun n ω => popEncoded n (X n) ω
    let hm : ∀ n, Measurable (Xe n) := fun n =>
      measurable_popEncoded n (fun k => Kallenberg.Internal.Markov.measurable_of_hasTransitionKernels (hX n) k)
    AldousCondition Xe P fun n =>
      {τ | IsStoppingTime (CadlagMap.inducedFiltration (Xe n) (hm n)) (fun ω => (τ ω : WithTop ℝ≥0)) ∧
        (Set.range τ).Finite} := by
  intro Xe hm
  refine StoppedDistances.aldous hm (fun n => adapted_popEncoded (hX n) n) ?_
  intro g ε hε d hd
  have hε3 : 0 < ε / 3 := by positivity
  have hZ0_nonneg : ∀ᵐ ω ∂P', 0 ≤ Z ω 0 0 := hZ0.mono fun ω h => by linarith
  obtain ⟨b, hbt, -, hbseq⟩ :=
    BranchTests.exists_continuous_approx_condExp (ν := ν) hmean hvar hZ hZ0_nonneg (le_refl (0 : ℝ≥0)) g hε3
  have hbg : ∀ x : unitInterval, |b x - g x| ≤ ε / 3 := hbt rfl
  let k₁ : ℕ → ℕ := fun n => floorIndex n (d n)
  let k₂ : ℕ → ℕ := fun n => floorIndex n (d n) + 1
  have hk₁ : Tendsto (fun n => (k₁ n : ℝ) / (n : ℝ)) atTop (𝓝 ((0 : ℝ≥0) - 0 : ℝ)) := by
    simpa [k₁] using tendsto_floorIndex_div_zero d hd
  have hk₂ : Tendsto (fun n => (k₂ n : ℝ) / (n : ℝ)) atTop (𝓝 ((0 : ℝ≥0) - 0 : ℝ)) := by
    simpa [k₂] using tendsto_floorIndex_add_one_div_zero d hd
  have hb₁ := hbseq k₁ hk₁
  have hb₂ := hbseq k₂ hk₂
  filter_upwards [hb₁, hb₂] with n hn₁ hn₂ s
  have hst : s ≤ s + d n := le_add_of_nonneg_right (bot_le : (0 : ℝ≥0) ≤ d n)
  have hstep := TransitionTests.condExp_comp_eq_transitionOp (h := Kallenberg.Internal.Markov.hasTransitionKernels_timeChange (hX n) (monotone_floorIndex n)) hst
    (f := fun l : ℕ => g (BranchTests.encode ((l : ℝ) / (n : ℝ))))
    (measurable_of_countable _)
    ⟨‖g‖, fun l => by
      have := g.norm_coe_le_norm (BranchTests.encode ((l : ℝ) / (n : ℝ)))
      simpa [Real.norm_eq_abs] using this⟩
  have hstep' : (P n)[g ∘ (fun w => popEncoded n (X n) w (s + d n)) |
        Kallenberg.Internal.Markov.timeChange (𝓕 n) (monotone_floorIndex n) s] =ᵐ[P n]
      fun ω => (bienaymeKernel ν ^ (floorIndex n (s + d n) - floorIndex n s)).transitionOp
        (fun l : ℕ => g (BranchTests.encode ((l : ℝ) / (n : ℝ)))) (X n (floorIndex n s) ω) := by
    have hfun : (fun l : ℕ => g (BranchTests.encode ((l : ℝ) / (n : ℝ)))) ∘
        (fun w => X n (floorIndex n (s + d n)) w) =
        g ∘ (fun w => popEncoded n (X n) w (s + d n)) := by
      funext w
      simp only [Function.comp_apply]
      rw [popEncoded_apply]
    simpa only [hfun] using hstep
  filter_upwards [hstep'] with ω hω
  change |(P n)[g ∘ (fun w => popEncoded n (X n) w (s + d n)) |
      Kallenberg.Internal.Markov.timeChange (𝓕 n) (monotone_floorIndex n) s] ω - g (popEncoded n (X n) ω s)| ≤ ε
  rw [hω]
  set j : ℕ := X n (floorIndex n s) ω
  have hkernel : |(bienaymeKernel ν ^ (floorIndex n (s + d n) - floorIndex n s)).transitionOp
      (fun l : ℕ => g (BranchTests.encode ((l : ℝ) / (n : ℝ)))) j -
        b (BranchTests.encode ((j : ℝ) / (n : ℝ)))| ≤ ε / 3 := by
    rcases lag_eq_or n s (d n) with hlag | hlag
    · rw [hlag]
      simpa [k₁] using hn₁ j
    · rw [hlag]
      simpa [k₂] using hn₂ j
  have hbgj : |b (BranchTests.encode ((j : ℝ) / (n : ℝ))) -
      g (BranchTests.encode ((j : ℝ) / (n : ℝ)))| ≤ ε / 3 := hbg _
  have htotal : |(bienaymeKernel ν ^ (floorIndex n (s + d n) - floorIndex n s)).transitionOp
      (fun l : ℕ => g (BranchTests.encode ((l : ℝ) / (n : ℝ)))) j -
        g (BranchTests.encode ((j : ℝ) / (n : ℝ)))| ≤ ε := by
    have hsplit : (bienaymeKernel ν ^ (floorIndex n (s + d n) - floorIndex n s)).transitionOp
        (fun l : ℕ => g (BranchTests.encode ((l : ℝ) / (n : ℝ)))) j -
          g (BranchTests.encode ((j : ℝ) / (n : ℝ))) =
        ((bienaymeKernel ν ^ (floorIndex n (s + d n) - floorIndex n s)).transitionOp
          (fun l : ℕ => g (BranchTests.encode ((l : ℝ) / (n : ℝ)))) j -
            b (BranchTests.encode ((j : ℝ) / (n : ℝ)))) +
        (b (BranchTests.encode ((j : ℝ) / (n : ℝ))) -
          g (BranchTests.encode ((j : ℝ) / (n : ℝ)))) := by ring
    rw [hsplit]
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add hkernel hbgj
      _ ≤ ε := by linarith
  have hj : BranchTests.encode ((j : ℝ) / (n : ℝ)) = popEncoded n (X n) ω s := by
    rw [popEncoded_apply]
  simpa only [hj] using htotal

/-- Convergence in distribution for the encoded branching processes. -/
private lemma tendstoInDistribution_encoded
    {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ∫ k, (k : ℝ) ∂ν = 1) (hvar : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1)
    {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, ℕ → Ω n → ℕ} {𝓕 : ∀ n, Filtration ℕ (m n)}
    (hX : ∀ n, HasTransitionKernels (X n) (𝓕 n) (fun i j ↦ bienaymeKernel ν ^ (j - i)) (P n))
    (hX0 : ∀ n, ∀ᵐ ω ∂P n, X n 0 ω = n)
    {Z : Ω' → C(ℝ≥0, Fin 1 → ℝ)} {𝓖 : Filtration ℝ≥0 m'}
    {B : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    (hZ : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓖 P' B Z)
    (hZ0 : ∀ᵐ ω ∂P', Z ω 0 0 = 1) :
    TendstoInDistribution (fun n (ω : Ω n) => popEncoded n (X n) ω) atTop
      (fun ω => solutionEncoded Z ω) P P' := by
  have hZmeas : ∀ t, Measurable fun ω => Z ω t 0 := BranchTests.measurable_eval_solution hZ
  have hm : ∀ n, Measurable (fun ω => popEncoded n (X n) ω) :=
    fun n => measurable_popEncoded n (fun k => Kallenberg.Internal.Markov.measurable_of_hasTransitionKernels (hX n) k)
  have hz : Measurable (fun ω => solutionEncoded Z ω) :=
    measurable_solutionEncoded hZmeas
  have hf := tendstoInFiniteDimDistribution_encoded hmean hvar hX hX0 hZ hZ0
  have ha := aldousCondition_encoded hmean hvar hX hZ hZ0
  exact StoppedDistances.tendstoInDistribution_of_aldousCondition hm hz hf ha

/-- Convergence in distribution for the scaled branching processes in `ℝ≥0`. -/
private lemma tendstoInDistribution_nn
    {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ∫ k, (k : ℝ) ∂ν = 1) (hvar : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1)
    {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, ℕ → Ω n → ℕ} {𝓕 : ∀ n, Filtration ℕ (m n)}
    (hX : ∀ n, HasTransitionKernels (X n) (𝓕 n) (fun i j ↦ bienaymeKernel ν ^ (j - i)) (P n))
    (hX0 : ∀ n, ∀ᵐ ω ∂P n, X n 0 ω = n)
    {Z : Ω' → C(ℝ≥0, Fin 1 → ℝ)} {𝓖 : Filtration ℝ≥0 m'}
    {B : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    (hZ : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓖 P' B Z)
    (hZ0 : ∀ᵐ ω ∂P', Z ω 0 0 = 1) :
    TendstoInDistribution (fun n (ω : Ω n) => popPath n (X n) ω) atTop
      (fun ω => solutionNN Z ω) P P' := by
  let cadlagMetricNNReal : MetricSpace (CadlagMap ℝ≥0 ℝ≥0) :=
    TopologicalSpace.metrizableSpaceMetric (CadlagMap ℝ≥0 ℝ≥0)
  let cadlagMetricUnitInterval : MetricSpace (CadlagMap ℝ≥0 unitInterval) :=
    TopologicalSpace.metrizableSpaceMetric (CadlagMap ℝ≥0 unitInterval)
  have hZmeas : ∀ t, Measurable fun ω => Z ω t 0 := BranchTests.measurable_eval_solution hZ
  have hm_nn : ∀ n, Measurable (fun ω => popPath n (X n) ω) :=
    fun n => measurable_popPath n (fun k => Kallenberg.Internal.Markov.measurable_of_hasTransitionKernels (hX n) k)
  have hz_nn : Measurable (solutionNN Z) := measurable_solutionNN hZmeas
  let μPath : ℕ → ProbabilityMeasure (CadlagMap ℝ≥0 ℝ≥0) :=
    fun n => ⟨(P n).map (fun ω => popPath n (X n) ω), inferInstance⟩
  let νPath : ProbabilityMeasure (CadlagMap ℝ≥0 ℝ≥0) :=
    ⟨P'.map (solutionNN Z), inferInstance⟩
  have hmap : Tendsto (fun n => (μPath n).map encodeNN) atTop (𝓝 (νPath.map encodeNN)) := by
    have hμ_eq : ∀ n, (μPath n).map encodeNN =
        (⟨(P n).map (fun ω => popEncoded n (X n) ω), inferInstance⟩ :
          ProbabilityMeasure (CadlagMap ℝ≥0 unitInterval)) := by
      intro n
      apply Subtype.ext
      change ((P n).map (fun ω => popPath n (X n) ω)).map encodeNN =
        (P n).map (fun ω => popEncoded n (X n) ω)
      rw [Measure.map_map continuous_encodeNN.measurable (hm_nn n)]
      rfl
    have hν_eq : νPath.map encodeNN =
        (⟨P'.map (fun ω => solutionEncoded Z ω), inferInstance⟩ :
          ProbabilityMeasure (CadlagMap ℝ≥0 unitInterval)) := by
      apply Subtype.ext
      change (P'.map (solutionNN Z)).map encodeNN = P'.map (fun ω => solutionEncoded Z ω)
      rw [Measure.map_map continuous_encodeNN.measurable hz_nn]
      rfl
    have hfun : (fun n => (μPath n).map encodeNN) =
        fun n => (⟨(P n).map (fun ω => popEncoded n (X n) ω), inferInstance⟩ :
          ProbabilityMeasure (CadlagMap ℝ≥0 unitInterval)) := funext hμ_eq
    rw [hfun, hν_eq]
    exact (tendstoInDistribution_encoded hmean hvar hX hX0 hZ hZ0).tendsto
  have hlim : Tendsto μPath atTop (𝓝 νPath) := EmbeddingLimits.tendsto_of_tendsto_map_of_isInducing isInducing_encodeNN hmap
  refine ⟨fun n => (hm_nn n).aemeasurable, hz_nn.aemeasurable, ?_⟩
  simpa only [μPath, νPath] using hlim

/-- Postcomposition with the coercion `ℝ≥0 → ℝ` on càdlàg paths. -/
private noncomputable def realPath :
    CadlagMap ℝ≥0 ℝ≥0 → CadlagMap ℝ≥0 ℝ :=
  CadlagMap.postcomp ⟨NNReal.toReal, NNReal.isEmbedding_coe.continuous⟩

/-- Postcomposition with the coercion `ℝ≥0 → ℝ` on càdlàg paths is continuous. -/
private lemma continuous_realPath : Continuous realPath :=
  Kallenberg.Internal.VagueConvergence.continuous_cadlagMap_postcomp _

/-- Convergence in distribution for the scaled branching processes in `ℝ`. -/
private lemma tendstoInDistribution_real
    {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmean : ∫ k, (k : ℝ) ∂ν = 1) (hvar : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1)
    {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, ℕ → Ω n → ℕ} {𝓕 : ∀ n, Filtration ℕ (m n)}
    (hX : ∀ n, HasTransitionKernels (X n) (𝓕 n) (fun i j ↦ bienaymeKernel ν ^ (j - i)) (P n))
    (hX0 : ∀ n, ∀ᵐ ω ∂P n, X n 0 ω = n)
    {Z : Ω' → C(ℝ≥0, Fin 1 → ℝ)} {𝓖 : Filtration ℝ≥0 m'}
    {B : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    (hZ : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓖 P' B Z)
    (hZ0 : ∀ᵐ ω ∂P', Z ω 0 0 = 1) :
    TendstoInDistribution (fun n (ω : Ω n) => realPath (popPath n (X n) ω)) atTop
      (fun ω => realPath (solutionNN Z ω)) P P' :=
  (tendstoInDistribution_nn hmean hvar hX hX0 hZ hZ0).continuous_comp continuous_realPath

/-- A Markov chain with transition kernels `bienaymeKernel ν ^ (t - s)` makes `ν` a probability
measure. -/
private lemma isProbabilityMeasure_of_hasTransitionKernels {ν : Measure ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℕ}
    {F : Filtration ℕ m} (hX : HasTransitionKernels X F (fun i j ↦ bienaymeKernel ν ^ (j - i)) P) :
    IsProbabilityMeasure ν := by
  have hk : IsMarkovKernel (bienaymeKernel ν) := by
    have h := hX.isMarkovKernel (s := 0) (t := 1) (by decide)
    simpa using h
  have hν : IsProbabilityMeasure (bienaymeKernel ν 1) := hk.isProbabilityMeasure 1
  rwa [Internal.JumpProcess.bienaymeKernel_one_eq] at hν

end BranchingLimit

/-- [kallenberg2021], Theorem 13.20: branching paths converge to the square-root diffusion. -/
theorem tendstoInDistribution_bienayme_div {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Measure ℕ}
    (hmean : ∫ k, (k : ℝ) ∂ν = 1) (hvar : Var[fun k : ℕ ↦ (k : ℝ); ν] = 1) {X : ∀ n, ℕ → Ω n → ℕ} {𝓕 : ∀ n, Filtration ℕ (m n)}
    (hX : ∀ n, HasTransitionKernels (X n) (𝓕 n) (fun i j ↦ bienaymeKernel ν ^ (j - i)) (P n)) (hX0 : ∀ n, ∀ᵐ ω ∂P n, X n 0 ω = n)
    {Y : ∀ n, Ω n → CadlagMap ℝ≥0 ℝ} (hY : ∀ n, ∀ᵐ ω ∂P n, ∀ t, Y n ω t = (X n ⌊n * t⌋₊ ω : ℝ) / n) {𝓖 : Filtration ℝ≥0 m'}
    {B : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} {Z : Ω' → C(ℝ≥0, Fin 1 → ℝ)}
    (hZ : IsSDESolution (scalarDiffusion Real.sqrt) (scalarDrift fun _ ↦ 0) 𝓖 P' B Z) (hZ0 : ∀ᵐ ω ∂P', Z ω 0 0 = 1)
    {Z' : Ω' → CadlagMap ℝ≥0 ℝ} (hZ' : ∀ᵐ ω ∂P', ∀ t, Z' ω t = Z ω t 0) : TendstoInDistribution Y atTop Z' P P' := by
  have hνprob : IsProbabilityMeasure ν :=
    BranchingLimit.isProbabilityMeasure_of_hasTransitionKernels (hX 0)
  have hreal := BranchingLimit.tendstoInDistribution_real hmean hvar hX hX0 hZ hZ0
  have haeY : ∀ n, (fun ω => BranchingLimit.realPath (BranchingLimit.popPath n (X n) ω)) =ᵐ[P n] Y n := by
    intro n
    filter_upwards [hY n] with ω hω
    apply CadlagMap.ext
    intro t
    rw [hω t]
    change (((X n (BranchingLimit.floorIndex n t) ω : ℝ≥0) / (n : ℝ≥0) : ℝ≥0) : ℝ) =
      (X n (BranchingLimit.floorIndex n t) ω : ℝ) / (n : ℝ)
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hZ_nonneg : ∀ᵐ ω ∂P', ∀ t, 0 ≤ Z ω t 0 :=
    ae_forall_nonneg_of_isSDESolution_sqrt hZ
      (hZ0.mono fun ω h => by linarith)
  have haeZ : (fun ω => BranchingLimit.realPath (BranchingLimit.solutionNN Z ω)) =ᵐ[P'] Z' := by
    filter_upwards [hZ_nonneg, hZ'] with ω hnonneg hZeq
    apply CadlagMap.ext
    intro t
    rw [hZeq t]
    change NNReal.toReal (Real.toNNReal (Z ω t 0)) = Z ω t 0
    exact Real.coe_toNNReal (Z ω t 0) (hnonneg t)
  exact TendstoInDistribution.congr haeY haeZ hreal

end Kallenberg.Internal.FunctionalConvergence
