/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.TangentialConstruction
public import Kallenberg.Semimartingales.TangentialMaxima
public import Kallenberg.Internal.Semimartingales.TripleVersions
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.Semimartingales.Reflection
-- `import all` for the private `vec_bang_two_eq_toEuclideanOne`
import all Kallenberg.Internal.Semimartingales.IncreasingTail
public import Kallenberg.Internal.Semimartingales.Representation
public import Kallenberg.Internal.Semimartingales.JumpWindows
public import Kallenberg.Semimartingales.MartingaleParts
public import Kallenberg.Semimartingales.SemimartingaleIntegral
public import Kallenberg.Internal.Semimartingales.ContinuousMartingaleIntegralAgreement
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.BrownianCalculus.MarkedCompensators
public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure
public import Kallenberg.Internal.Semimartingales.JumpPartitionIncrements
public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.SemimartingaleVariation
public import Kallenberg.LevyProcesses.DefinitionChecks
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.VagueConvergence.MeasureVersion
public import Kallenberg.PalmMeasures.CampbellMeasures

/-! # Auxiliary results: Support and monotonicity of companions

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.WeakTangency`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.Semimartingales.ShapeTransfer

open Kallenberg.Internal.LevyProcesses

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄
variable {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
  {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
  {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

private lemma isSemimartingale_sub_initial_real (hf : 𝓕.IsCompleteFor P) {U : ℝ≥0 → Ω → ℝ}
    (hU : IsSemimartingale 𝓕 P U) :
    IsSemimartingale 𝓕 P (fun t ω ↦ U t ω - U 0 ω) := by
  have hU' := hU
  obtain ⟨M, A, hdec⟩ := hU
  have hconst : IsSemimartingale 𝓕 P (fun t ω ↦ U 0 ω) := by
    refine (isSemimartingale_of_isLocalMartingale_and_linear hf).2.1 _ ?_
      (.of_forall fun _ ↦ IsCadlag.const) (.of_forall fun _ ↦ Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone monotone_const)
    intro t
    exact (hdec.adapted 0).mono (𝓕.mono zero_le) le_rfl
  have hlin := (isSemimartingale_of_isLocalMartingale_and_linear hf).2.2
    (fun t ω ↦ U t ω) (fun t ω ↦ U 0 ω) hU' hconst 1 (-1)
  have hfun : (fun t ω ↦ U t ω - U 0 ω) =
      fun t ω ↦ 1 * U t ω + (-1) * (fun t ω ↦ U 0 ω) t ω := by
    funext t ω
    ring
  rw [hfun]
  exact hlin

/-- Subtracting the initial value of a semi-martingale leaves its local characteristics `(ν, C, A)`
unchanged. -/
theorem center (hf : 𝓕.IsCompleteFor P) (hx : IsLocalCharacteristics 𝓕 P X ν C A) :
    IsLocalCharacteristics 𝓕 P (fun t ω ↦ X t ω - X 0 ω) ν C A := by
  obtain ⟨ξ, hξeq, hcomp⟩ := hx.exists_isCompensatorMeasure
  obtain ⟨M, hMpart, hMcov⟩ := hx.exists_isContinuousMartingalePart
  have hsm : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i := fun i ↦ (hMpart i).isSemimartingale
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := (JumpWindows.windows hf hsm).2.1
  have hξeq' : ξ =ᵐ[P] jumpMeasure (fun t ω ↦ X t ω - X 0 ω) := by
    filter_upwards [hξeq, hXcad] with ω hξ hcad
    rw [hξ]
    exact (jumpPointMeasure_sub_initial hcad).symm
  have hsub_semi : ∀ i, IsSemimartingale 𝓕 P (fun t ω ↦ (X t ω - X 0 ω) i) := by
    intro i
    have hcoord : (fun t ω ↦ (X t ω - X 0 ω) i) = fun t ω ↦ X t ω i - X 0 ω i := by
      funext t ω
      simp only [PiLp.sub_apply]
    rw [hcoord]
    exact isSemimartingale_sub_initial_real hf (hMpart i).isSemimartingale
  have hpart : ∀ i, IsContinuousMartingalePart 𝓕 P (fun t ω ↦ (X t ω - X 0 ω) i)
      (fun t ω ↦ M t ω i) := by
    intro i
    refine ⟨hsub_semi i, (hMpart i).isContinuousLocalMartingale, (hMpart i).zero, ?_⟩
    convert (hMpart i).isPurelyDiscontinuous using 1
    funext t ω
    simp [PiLp.sub_apply]
  have hspec : ∀ i, ∃ N : ℝ≥0 → Ω → ℝ,
      IsSpecialSemimartingaleDecomposition 𝓕 P
        (fun t ω ↦ (X t ω - X 0 ω) i - (X 0 ω - X 0 ω) i -
          largeJumpSum (fun t ω ↦ X t ω - X 0 ω) t ω i) N (fun t ω ↦ A t ω i) := by
    intro i
    obtain ⟨N, hN⟩ := hx.exists_isSpecialSemimartingaleDecomposition i
    refine ⟨N, ?_⟩
    have hind : Indistinguishable P
        (fun t ω ↦ X t ω i - X 0 ω i - largeJumpSum X t ω i)
        (fun t ω ↦ (X t ω - X 0 ω) i - (X 0 ω - X 0 ω) i -
          largeJumpSum (fun t ω ↦ X t ω - X 0 ω) t ω i) := by
      filter_upwards [hXcad] with ω hω t
      have hsub : jumpPointMeasure (fun s : ℝ≥0 ↦ X s ω - X 0 ω) =
          jumpPointMeasure (fun s : ℝ≥0 ↦ X s ω) := jumpPointMeasure_sub_initial hω
      have hL : largeJumpSum (fun t ω ↦ X t ω - X 0 ω) t ω = largeJumpSum X t ω := by
        simp only [largeJumpSum, jumpMeasure, hsub]
      rw [hL]
      simp [PiLp.sub_apply]
    exact { IsSemimartingaleDecomposition.congr hf hN.toIsSemimartingaleDecomposition hind with
      isPredictableProcess := hN.isPredictableProcess
      hasLocallyIntegrableVariation := hN.hasLocallyIntegrableVariation }
  exact ⟨⟨ξ, hξeq', hcomp⟩, ⟨M, hpart, hMcov⟩, hspec⟩

private lemma isBoundedlyFinite_map_negJump {μ : Measure (ℝ≥0 × JumpVector 𝐄)}
    (hμ : μ.IsBoundedlyFinite) :
    (μ.map (negJump (d := d))).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hBb
  rw [Measure.map_apply measurable_negJump hB]
  exact hμ.measure_lt_top_of_isBounded (isBounded_preimage_negJump hBb)

private noncomputable def mapNegBF (d : ℕ)
    (m : BoundedlyFiniteMeasure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :
    BoundedlyFiniteMeasure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
  ((m : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))).map (negJump (d := d))).boundedlyFiniteVersion

private lemma mapNegBF_eq_of_isBoundedlyFinite {μ : Measure (ℝ≥0 × JumpVector 𝐄)}
    (hμ : μ.IsBoundedlyFinite) :
    mapNegBF d μ.boundedlyFiniteVersion = (μ.map (negJump (d := d))).boundedlyFiniteVersion := by
  have hμ' : (μ.boundedlyFiniteVersion : Measure (ℝ≥0 × JumpVector 𝐄)) = μ :=
    Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hμ
  simp only [mapNegBF, hμ']

private lemma measurable_mapNegBF (d : ℕ) :
    Measurable (mapNegBF d) := by
  have hval : Measurable fun m : BoundedlyFiniteMeasure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) ↦
      (m : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
  have hmap : Measurable fun μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) ↦
      μ.map (negJump (d := d)) :=
    Measure.measurable_map negJump measurable_negJump
  exact Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp (hmap.comp hval)

variable {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {𝓖 : Filtration ℝ≥0 m'} [𝓖.IsRightContinuous]

/-- A semi-martingale weakly tangential to a locally symmetric semi-martingale is locally
symmetric. -/
theorem symm (hf : 𝓕.IsCompleteFor P) (hg : 𝓖.IsCompleteFor P')
    {Y : ℝ≥0 → Ω' → 𝐄} (hw : IsWeaklyTangential 𝓕 P X 𝓖 P' Y)
    (hs : IsLocallySymmetric 𝓕 P X) :
    IsLocallySymmetric 𝓖 P' Y := by
  classical
  have hw' := hw
  obtain ⟨νX, CX, hLCX, hsymX⟩ := hs
  obtain ⟨_, _, _, νY, CY, AY, _, hLCY, _⟩ := hw
  have hId : IdentDistrib (characteristicTriple νX CX (fun _ _ ↦ 0))
      (characteristicTriple νY CY AY) P P' :=
    (IsLocalCharacteristics_isWeaklyTangential_iff hf hLCX hg hLCY).1 hw'
  obtain ⟨_, _, hcompY⟩ := hLCY.exists_isCompensatorMeasure
  obtain ⟨_, _, hcompX⟩ := hLCX.exists_isCompensatorMeasure
  have hAY_zero_rat : ∀ᵐ ω' ∂P', ∀ q : ℚ≥0, AY (q : ℝ≥0) ω' = 0 := by
    refine hId.ae_snd (p := fun z : Measure (ℝ≥0 × JumpVector 𝐄) ×
        (ℝ≥0 → Fin d → Fin d → ℝ) × (ℝ≥0 → 𝐄) ↦ ∀ q : ℚ≥0, z.2.2 (q : ℝ≥0) = 0) ?_ ?_
    · have hmeas : Measurable fun z : Measure (ℝ≥0 × JumpVector 𝐄) ×
          (ℝ≥0 → Fin d → Fin d → ℝ) × (ℝ≥0 → 𝐄) ↦ z.2.2 :=
        measurable_snd.comp measurable_snd
      have hset : {z : Measure (ℝ≥0 × JumpVector 𝐄) ×
          (ℝ≥0 → Fin d → Fin d → ℝ) × (ℝ≥0 → 𝐄) | ∀ q : ℚ≥0, z.2.2 (q : ℝ≥0) = 0} =
          ⋂ q : ℚ≥0, {z : Measure (ℝ≥0 × JumpVector 𝐄) ×
            (ℝ≥0 → Fin d → Fin d → ℝ) × (ℝ≥0 → 𝐄) | z.2.2 (q : ℝ≥0) = 0} := by
        ext z
        simp
      rw [hset]
      refine MeasurableSet.iInter fun q : ℚ≥0 ↦ ?_
      have hq : Measurable fun z : Measure (ℝ≥0 × JumpVector 𝐄) ×
          (ℝ≥0 → Fin d → Fin d → ℝ) × (ℝ≥0 → 𝐄) ↦ z.2.2 (q : ℝ≥0) :=
        (measurable_pi_apply (q : ℝ≥0)).comp hmeas
      exact hq (measurableSet_singleton (0 : 𝐄))
    · exact Eventually.of_forall fun ω q ↦ rfl
  have hAY_cad : ∀ᵐ ω' ∂P', IsCadlag fun t ↦ AY t ω' := by
    have hcoord : ∀ i : Fin d, ∀ᵐ ω' ∂P', IsCadlag fun t ↦ AY t ω' i := by
      intro i
      obtain ⟨N, hN⟩ := hLCY.exists_isSpecialSemimartingaleDecomposition i
      exact hN.isCadlag_variation
    filter_upwards [ae_all_iff.2 hcoord] with ω' hω'
    exact (isCadlag_pi hω').continuous_comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  have hAY_zero : ∀ᵐ ω' ∂P', ∀ t, AY t ω' = 0 := by
    filter_upwards [hAY_zero_rat, hAY_cad] with ω' hrat hcad
    have hfun : (fun t : ℝ≥0 ↦ AY t ω') = fun _ ↦ (0 : 𝐄) :=
      eq_of_isRightContinuous_of_eq_on_nnrat hcad.isRightContinuous
        continuous_const.isRightContinuous (fun q ↦ hrat q)
    intro t
    exact congrFun hfun t
  have hLCY0 : IsLocalCharacteristics 𝓖 P' Y νY CY (fun _ _ ↦ 0) :=
    IsLocalCharacteristics.congr_drift hg hLCY (by
      filter_upwards [hAY_zero] with ω' hω' t
      exact hω' t)
  have hνY_sym : ∀ᵐ ω' ∂P', (νY ω').map (negJump (d := d)) = νY ω' := by
    let S := ℝ≥0 × JumpVector 𝐄
    let Q : Measure S × (ℝ≥0 → Fin d → Fin d → ℝ) × (ℝ≥0 → 𝐄) → Prop :=
      fun z ↦ mapNegBF d (z.1.boundedlyFiniteVersion) = z.1.boundedlyFiniteVersion
    have hQ_meas : MeasurableSet {z | Q z} := by
      have : StandardBorelSpace (BoundedlyFiniteMeasure S) :=
        Kallenberg.standardBorelSpace_boundedlyFiniteMeasure
      have hval : Measurable fun z : Measure S × (ℝ≥0 → Fin d → Fin d → ℝ) × (ℝ≥0 → 𝐄) ↦
          z.1.boundedlyFiniteVersion :=
        Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp measurable_fst
      exact measurableSet_eq_fun (measurable_mapNegBF d |>.comp hval) hval
    have hQ_Ω : ∀ᵐ ω ∂P, Q (characteristicTriple νX CX (fun _ _ ↦ 0) ω) := by
      filter_upwards [hsymX] with ω hω
      have hbfX : (νX ω).IsBoundedlyFinite := hcompX.isMarkedRandomMeasure.isBoundedlyFinite ω
      have hbfXmap : ((νX ω).map (negJump (d := d))).IsBoundedlyFinite :=
        isBoundedlyFinite_map_negJump hbfX
      have hνX_eq : (νX ω).map (negJump (d := d)) = νX ω :=
        (map_negJump_eq_iff (νX ω)).1 hω
      dsimp [Q, characteristicTriple]
      rw [mapNegBF_eq_of_isBoundedlyFinite hbfX,
        Kallenberg.Internal.VagueConvergence.boundedlyFiniteVersion_eq_mk hbfXmap,
        Kallenberg.Internal.VagueConvergence.boundedlyFiniteVersion_eq_mk hbfX]
      exact Subtype.ext hνX_eq
    have hQ_Ω' : ∀ᵐ ω' ∂P', Q (characteristicTriple νY CY AY ω') := hId.ae_snd hQ_meas hQ_Ω
    filter_upwards [hQ_Ω'] with ω' hω'
    have hbfY : (νY ω').IsBoundedlyFinite := hcompY.isMarkedRandomMeasure.isBoundedlyFinite ω'
    have hbfYmap : ((νY ω').map (negJump (d := d))).IsBoundedlyFinite :=
      isBoundedlyFinite_map_negJump hbfY
    have hEq := hω'
    dsimp [Q, characteristicTriple] at hEq
    rw [mapNegBF_eq_of_isBoundedlyFinite hbfY,
      Kallenberg.Internal.VagueConvergence.boundedlyFiniteVersion_eq_mk hbfYmap,
      Kallenberg.Internal.VagueConvergence.boundedlyFiniteVersion_eq_mk hbfY] at hEq
    exact Subtype.ext_iff.mp hEq
  have hνY_symT : ∀ᵐ ω' ∂P',
      (νY ω').map (fun p : ℝ≥0 × JumpVector 𝐄 ↦ (p.1, -p.2.val)) =
        (νY ω').map (fun p : ℝ≥0 × JumpVector 𝐄 ↦ (p.1, p.2.val)) := by
    filter_upwards [hνY_sym] with ω' hω'
    exact (map_negJump_eq_iff (νY ω')).2 hω'
  exact ⟨νY, CY, hLCY0, hνY_symT⟩

private lemma pathJump_embd_coord {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (τ : ℝ≥0) :
    (pathJump (fun t ↦ (!₂[x t] : (EuclideanSpace ℝ (Fin 1)))) τ) 0 = pathJump x τ := by
  have hfun : (fun t ↦ (!₂[x t] : (EuclideanSpace ℝ (Fin 1)))) =
      fun t ↦ toEuclideanOne (x t) := by
    funext t
    exact IncreasingTail.vec_bang_two_eq_toEuclideanOne (x t)
  rw [hfun, pathJump_toEuclideanOne hx τ, toEuclideanOne_apply]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma tendstoInMeasure_coord0 {ι : Type*} {l : Filter ι}
    {f : ι → Ω → (EuclideanSpace ℝ (Fin 1))} {g : Ω → (EuclideanSpace ℝ (Fin 1))}
    (h : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω ↦ (f i ω) 0) l (fun ω ↦ (g ω) 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ ↦ zero_le) fun i ↦ ?_
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact le_trans hω (PiLp.edist_apply_le (f i ω) (g ω) 0)

private lemma integrableOn_coord0_jumpsAbove_inter_Ioc
    {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))} (hρ : ρ.IsPointMeasure) {r : ℝ} (hr : 0 < r) (u : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ p.2.val 0)
      (jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p | p.1 ∈ Set.Ioc 0 u}) ρ :=
  (integrableOn_jumpsAbove_inter_Ioc hρ hr u).eval_piLp 0

private lemma setIntegral_jumpPointMeasure_coord0_eq_tsum {y : ℝ≥0 → (EuclideanSpace ℝ (Fin 1))}
    (hy : IsCadlag y) {r : ℝ} (hr : 0 < r) {s t : ℝ≥0} :
    (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc s t}, p.2.val 0
      ∂(jumpPointMeasure y)) =
      ∑' τ : {τ : ℝ≥0 // 0 < τ ∧ pathJump y τ ≠ 0},
        if (τ : ℝ≥0) ∈ Set.Ioc s t ∧ r < ‖pathJump y τ‖ then pathJump y τ 0 else 0 := by
  classical
  let A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) := jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p | p.1 ∈ Set.Ioc s t}
  have hA : MeasurableSet A := (measurableSet_jumpsAbove _ r).inter (measurable_fst measurableSet_Ioc)
  have hρ : (jumpPointMeasure y).IsPointMeasure := isPointMeasure_jumpPointMeasure hy
  have hintVec : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ p.2.val) A (jumpPointMeasure y) :=
    (integrableOn_jumpsAbove_inter_Ioc hρ hr t).mono_set fun p hp =>
      ⟨hp.1, lt_of_le_of_lt zero_le hp.2.1, hp.2.2⟩
  have hint : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ p.2.val 0) A (jumpPointMeasure y) :=
    hintVec.eval_piLp 0
  have hIntInd : Integrable (A.indicator (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ p.2.val 0))
      (jumpPointMeasure y) := hint.integrable_indicator hA
  rw [← integral_indicator hA]
  let z : {τ : ℝ≥0 // 0 < τ ∧ pathJump y τ ≠ 0} →
      ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) :=
    fun τ ↦ ((τ : ℝ≥0), (⟨pathJump y τ, τ.2.2⟩ : JumpVector (EuclideanSpace ℝ (Fin 1))))
  have hjump : jumpPointMeasure y =
      Measure.sum (fun τ : {τ : ℝ≥0 // 0 < τ ∧ pathJump y τ ≠ 0} ↦ Measure.dirac (z τ)) := rfl
  rw [hjump] at hIntInd ⊢
  rw [integral_sum_measure hIntInd]
  refine tsum_congr fun τ ↦ ?_
  rw [integral_dirac]
  have hiff : z τ ∈ A ↔ (τ : ℝ≥0) ∈ Set.Ioc s t ∧ r < ‖pathJump y τ‖ := by
    simp [A, jumpsAbove, z, JumpVector.val, and_comm]
  by_cases hmem : z τ ∈ A
  · rw [Set.indicator_of_mem hmem]
    have hcond : (τ : ℝ≥0) ∈ Set.Ioc s t ∧ r < ‖pathJump y τ‖ := hiff.mp hmem
    rw [ite_eq_left hcond]
    rfl
  · rw [Set.indicator_of_notMem hmem]
    have hnot : ¬ ((τ : ℝ≥0) ∈ Set.Ioc s t ∧ r < ‖pathJump y τ‖) := fun h => hmem (hiff.mpr h)
    rw [ite_eq_right hnot]

private lemma setIntegral_jumpPointMeasure_toEuclideanOne_Ioc_le_of_monotone
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hmono : Monotone x) {r : ℝ} (hr : 0 < r)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc s t}, p.2.val 0
      ∂(jumpPointMeasure fun u ↦ toEuclideanOne (x u))) ≤ x t - x s := by
  classical
  let y : ℝ≥0 → (EuclideanSpace ℝ (Fin 1)) := fun u ↦ toEuclideanOne (x u)
  have hy : IsCadlag y := hx.continuous_comp continuous_toEuclideanOne
  rw [setIntegral_jumpPointMeasure_coord0_eq_tsum hy hr]
  let f : {τ : ℝ≥0 // 0 < τ ∧ pathJump y τ ≠ 0} → ℝ := fun τ ↦
    if (τ : ℝ≥0) ∈ Set.Ioc s t ∧ r < ‖pathJump y τ‖ then pathJump y τ 0 else 0
  let Pset : Set ℝ≥0 := {τ | 0 < τ ∧ pathJump x τ ≠ 0}
  let g : ℝ≥0 → ℝ := fun τ ↦ if τ ∈ Set.Ioc s t ∧ r < |pathJump x τ| then pathJump x τ else 0
  let e : Pset ≃ {τ : ℝ≥0 // 0 < τ ∧ pathJump y τ ≠ 0} :=
    Equiv.subtypeEquivRight fun τ ↦ by
      change (0 < τ ∧ pathJump x τ ≠ 0) ↔ (0 < τ ∧ pathJump y τ ≠ 0)
      rw [pathJump_toEuclideanOne hx τ]
      exact and_congr_right fun _ ↦ (not_congr (toEuclideanOne_eq_zero_iff _)).symm
  have htsum_eq1 : (∑' τ : {τ : ℝ≥0 // 0 < τ ∧ pathJump y τ ≠ 0}, f τ) = ∑' τ : Pset, g τ := by
    rw [← e.tsum_eq]
    refine tsum_congr fun τ ↦ ?_
    have h1 : ((e τ : {τ : ℝ≥0 // 0 < τ ∧ pathJump y τ ≠ 0}) : ℝ≥0) = (τ : ℝ≥0) := rfl
    dsimp [f, g, y]
    rw [h1, pathJump_toEuclideanOne hx τ, norm_toEuclideanOne, Real.norm_eq_abs, toEuclideanOne_apply]
  rw [htsum_eq1]
  have hfin : {τ : ℝ≥0 | τ ∈ Set.Ioc s t ∧ r < |pathJump x τ|}.Finite :=
    (finite_setOf_lt_abs_pathJump hx hr).subset fun τ hτ ↦ ⟨hτ.1.2, hτ.2⟩
  let F : Finset ℝ≥0 := hfin.toFinset
  have hindicator : Pset.indicator g = g := by
    funext τ
    by_cases hτ : τ ∈ Pset
    · rw [Set.indicator_of_mem hτ]
    · rw [Set.indicator_of_notMem hτ]
      have hnot : ¬ (τ ∈ Set.Ioc s t ∧ r < |pathJump x τ|) := by
        rintro ⟨h1, h2⟩
        exact hτ ⟨lt_of_le_of_lt zero_le h1.1, abs_pos.mp (lt_trans hr h2)⟩
      have hg0 : g τ = 0 := by
        dsimp [g]
        exact ite_eq_right hnot
      rw [hg0]
  rw [tsum_subtype Pset g, hindicator]
  have hF_zero : ∀ τ : ℝ≥0, τ ∉ F → g τ = 0 := by
    intro τ hτ
    have hnot : ¬ (τ ∈ Set.Ioc s t ∧ r < |pathJump x τ|) :=
      fun hmem ↦ hτ (hfin.mem_toFinset.mpr hmem)
    dsimp [g]
    exact ite_eq_right hnot
  rw [tsum_eq_sum (s := F) hF_zero]
  have hg_eq : ∑ τ ∈ F, g τ = ∑ τ ∈ F, pathJump x τ := by
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hmem : τ ∈ Set.Ioc s t ∧ r < |pathJump x τ| := hfin.mem_toFinset.mp hτ
    dsimp [g]
    exact ite_eq_left hmem
  rw [hg_eq]
  let F' : Finset (Set.Ioc s t) :=
    F.attach.image fun τ : {τ : ℝ≥0 // τ ∈ F} ↦
      ⟨τ.1, (hfin.mem_toFinset.mp τ.2).1⟩
  have hsum_eq : ∑ τ ∈ F, pathJump x τ = ∑ τ ∈ F', pathJump x (τ : ℝ≥0) := by
    symm
    dsimp [F']
    rw [Finset.sum_image]
    · exact Finset.sum_attach F (fun τ ↦ pathJump x τ)
    · intro a _ b _ h
      exact Subtype.ext (congrArg (fun t : Set.Ioc s t ↦ (t : ℝ≥0)) h)
  rw [hsum_eq]
  exact sum_pathJump_Ioc_le_of_monotone hmono hx.isRightContinuous hst F'

private lemma setIntegral_jumpPointMeasure_toEuclideanOne_Ioc_nonneg
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hjump : ∀ τ, 0 ≤ pathJump x τ)
    {r : ℝ} (hr : 0 < r) {s t : ℝ≥0} :
    0 ≤ (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc s t}, p.2.val 0
      ∂(jumpPointMeasure fun u ↦ toEuclideanOne (x u))) := by
  let y : ℝ≥0 → (EuclideanSpace ℝ (Fin 1)) := fun u ↦ toEuclideanOne (x u)
  have hy : IsCadlag y := hx.continuous_comp continuous_toEuclideanOne
  rw [setIntegral_jumpPointMeasure_coord0_eq_tsum hy hr]
  refine tsum_nonneg fun τ ↦ ?_
  dsimp [y]
  split_ifs with h
  · rw [pathJump_toEuclideanOne hx τ, toEuclideanOne_apply]
    exact hjump τ
  · exact le_rfl

private lemma setIntegral_jumpMeasure_Ioc_le_of_monotone
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hmono : Monotone x) {r : ℝ} (hr : 0 < r)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc s t}, p.2.val 0
      ∂jumpMeasure (fun u (_ : Unit) ↦ !₂[x u]) ()) ≤ x t - x s := by
  have hjump : jumpMeasure (fun u (_ : Unit) ↦ (!₂[x u] : (EuclideanSpace ℝ (Fin 1)))) () =
      jumpPointMeasure (fun u ↦ toEuclideanOne (x u)) := by
    unfold jumpMeasure
    congr 1
    funext u
    exact IncreasingTail.vec_bang_two_eq_toEuclideanOne (x u)
  rw [hjump]
  exact setIntegral_jumpPointMeasure_toEuclideanOne_Ioc_le_of_monotone hx hmono hr hst

private lemma setIntegral_jumpMeasure_Ioc_nonneg
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hjump : ∀ τ, 0 ≤ pathJump x τ)
    {r : ℝ} (hr : 0 < r) {s t : ℝ≥0} :
    0 ≤ (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc s t}, p.2.val 0
      ∂jumpMeasure (fun u (_ : Unit) ↦ !₂[x u]) ()) := by
  have hjump' : jumpMeasure (fun u (_ : Unit) ↦ (!₂[x u] : (EuclideanSpace ℝ (Fin 1)))) () =
      jumpPointMeasure (fun u ↦ toEuclideanOne (x u)) := by
    unfold jumpMeasure
    congr 1
    funext u
    exact IncreasingTail.vec_bang_two_eq_toEuclideanOne (x u)
  rw [hjump']
  exact setIntegral_jumpPointMeasure_toEuclideanOne_Ioc_nonneg hx hjump hr

private lemma setIntegral_coord0_Ioc_sub_Ioc {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))}
    (hρ : ρ.IsPointMeasure) {r : ℝ} (hr : 0 < r) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc 0 t}, p.2.val 0 ∂ρ) -
      (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc 0 s}, p.2.val 0 ∂ρ) =
      ∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc s t}, p.2.val 0 ∂ρ := by
  let A (u : ℝ≥0) : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) := jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p | p.1 ∈ Set.Ioc 0 u}
  have hA (u : ℝ≥0) : MeasurableSet (A u) :=
    (measurableSet_jumpsAbove _ r).inter (measurable_fst measurableSet_Ioc)
  have hint (u : ℝ≥0) : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ p.2.val 0) (A u) ρ :=
    integrableOn_coord0_jumpsAbove_inter_Ioc hρ hr u
  have hsub : A s ⊆ A t := fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans hst⟩
  have hdiff : A t \ A s = jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p | p.1 ∈ Set.Ioc s t} := by
    ext p
    simp only [A, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h0, ht⟩, hnot⟩
      have hs : s < p.1 := by
        by_contra hle
        exact hnot ⟨h1, h0, le_of_not_gt hle⟩
      exact ⟨h1, hs, ht⟩
    · rintro ⟨h1, hs, ht⟩
      refine ⟨⟨h1, lt_of_le_of_lt zero_le hs, ht⟩, ?_⟩
      rintro ⟨-, h0, hle⟩
      exact (not_lt_of_ge hle) hs
  have h := setIntegral_sdiff (hA s) (hint t) hsub
  rw [hdiff] at h
  exact h.symm

omit [IsProbabilityMeasure P] in
private lemma compensatedJumpSum_coord0_eq {x : ℝ≥0 → Ω → ℝ}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))}
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ !₂[x t ω])
    (hν : ∀ ω, (ν ω).IsBoundedlyFinite) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (u : ℝ≥0) :
    ∀ᵐ ω ∂P,
      (compensatedJumpSum (jumpMeasure (fun t ω ↦ !₂[x t ω]) ω) (ν ω)
          (jumpsAbove (EuclideanSpace ℝ (Fin 1)) r) u) 0 =
        (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc 0 u}, p.2.val 0
            ∂jumpMeasure (fun t ω ↦ !₂[x t ω]) ω) -
          ∫ p in {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} ∩
            {p | p.1 ∈ Set.Ioc 0 u}, p.2.val 0 ∂(ν ω) := by
  filter_upwards [hcad] with ω hω
  let ρ := jumpMeasure (fun t ω ↦ !₂[x t ω]) ω
  have hρ : ρ.IsPointMeasure := isPointMeasure_jumpPointMeasure hω
  have hEq := congrFun (compensatedJumpSum_eq_setIntegral_sub (ρ := ρ) (μ := ν ω) hρ hr hr1) u
  rw [hEq, PiLp.sub_apply]
  have h1 : (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p | p.1 ∈ Set.Ioc 0 u}, p.2.val ∂ρ) 0 =
      ∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p | p.1 ∈ Set.Ioc 0 u}, p.2.val 0 ∂ρ :=
    MeasureTheory.eval_integral_piLp (μ := ρ.restrict (jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩ {p | p.1 ∈ Set.Ioc 0 u}))
      (f := fun p => p.2.val) (fun i => (integrableOn_jumpsAbove_inter_Ioc hρ hr u).eval_piLp i) 0
  have hset : {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} ∩
      {p | p.1 ∈ Set.Ioc 0 u} = jumpShell (EuclideanSpace ℝ (Fin 1)) r u := by
    ext p
    simp only [jumpShell, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, and_comm]
  have h2 : (∫ p in {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} ∩
        {p | p.1 ∈ Set.Ioc 0 u}, p.2.val ∂(ν ω)) 0 =
      ∫ p in {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} ∩
        {p | p.1 ∈ Set.Ioc 0 u}, p.2.val 0 ∂(ν ω) := by
    have hint : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) => p.2.val)
        ({p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} ∩
          {p | p.1 ∈ Set.Ioc 0 u}) (ν ω) := by
      rw [hset]
      exact integrableOn_jumpShell_of_isBoundedlyFinite (hν ω) hr u
    exact MeasureTheory.eval_integral_piLp
      (μ := (ν ω).restrict ({p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} ∩
        {p | p.1 ∈ Set.Ioc 0 u}))
      (f := fun p => p.2.val) (fun i => hint.eval_piLp i) 0
  rw [h1, h2]

/-- A process tangential to a non-decreasing process is almost surely non-decreasing. -/
theorem mono (hf : 𝓕.IsCompleteFor P) {U V : ℝ≥0 → Ω → ℝ}
    (ht : IsTangential 𝓕 P (fun t ω ↦ !₂[U t ω]) (fun t ω ↦ !₂[V t ω]))
    (hu : ∀ᵐ ω ∂P, Monotone fun t ↦ U t ω) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ V t ω := by
  classical
  obtain ⟨ν, C, A, hXlc, hYlc⟩ := ht
  obtain ⟨MX, hMXpart, hMXcov⟩ := hXlc.exists_isContinuousMartingalePart
  obtain ⟨MY, hMYpart, hMYcov⟩ := hYlc.exists_isContinuousMartingalePart
  obtain ⟨ξX, hξXeq, hcompX⟩ := hXlc.exists_isCompensatorMeasure
  obtain ⟨ξY, hξYeq, hcompY⟩ := hYlc.exists_isCompensatorMeasure
  have hν_bf : ∀ ω, (ν ω).IsBoundedlyFinite := hcompX.isMarkedRandomMeasure.isBoundedlyFinite
  have hsmX : IsVectorSemimartingale 𝓕 P (fun t ω i ↦ (!₂[U t ω]) i) :=
    fun i ↦ (hMXpart i).isSemimartingale
  have hsmY : IsVectorSemimartingale 𝓕 P (fun t ω i ↦ (!₂[V t ω]) i) :=
    fun i ↦ (hMYpart i).isSemimartingale
  have hXwin := JumpWindows.windows hf hsmX
  have hYwin := JumpWindows.windows hf hsmY
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ !₂[U t ω] := hXwin.2.1
  have hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ !₂[V t ω] := hYwin.2.1
  have hUcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ U t ω :=
    hXcad.mono fun ω h ↦ h.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hVcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ V t ω :=
    hYcad.mono fun ω h ↦ h.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hUad : Adapted 𝓕 U := fun t ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp (hXwin.1 t)
  have hUfv : HasLocallyFiniteVariation P U :=
    hu.mono fun ω hω ↦ Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone hω
  have hUpd : IsPurelyDiscontinuousSemimartingale 𝓕 P U :=
    Kallenberg.isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation hUad hUcad hUfv
  have hMU : IsContinuousMartingalePart 𝓕 P U (fun t ω ↦ MX t ω 0) := by
    simpa using hMXpart 0
  have hZeroCLM : IsContinuousLocalMartingale 𝓕 P (fun _ (_ : Ω) ↦ (0 : ℝ)) :=
    ⟨(Kallenberg.isLocalMartingale_examples (P := P) (𝓕 := 𝓕)).2 (fun _ ↦ (0 : ℝ)) measurable_const,
      .of_forall fun _ ↦ continuous_const⟩
  have hZeroPartU : IsContinuousMartingalePart 𝓕 P U (fun _ _ ↦ (0 : ℝ)) :=
    { isSemimartingale := hMU.isSemimartingale
      isContinuousLocalMartingale := hZeroCLM
      zero := .of_forall fun _ ↦ rfl
      isPurelyDiscontinuous := by
        simpa using Kallenberg.Internal.Semimartingales.isPurelyDiscontinuousSemimartingale_sub_initial hf hUpd }
  have hMUzero : Indistinguishable P (fun t ω ↦ MX t ω 0) (fun _ _ ↦ (0 : ℝ)) :=
    (Kallenberg.exists_isContinuousMartingalePart_and_unique hf hMU.isSemimartingale).2.1
      (fun t ω ↦ MX t ω 0) (fun _ _ ↦ (0 : ℝ)) hMU hZeroPartU
  have hC00_zero : ∀ᵐ ω ∂P, ∀ t, C t ω 0 0 = 0 := by
    have hCovX : IsCovariation 𝓕 P (fun t ω ↦ MX t ω 0) (fun t ω ↦ MX t ω 0)
        (fun t ω ↦ C t ω 0 0) := by
      simpa using hMXcov 0 0
    have hZeroCov := Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕)
      (ξ := fun _ : Ω ↦ (0 : ℝ)) measurable_const
    have hCov0 : IsCovariation 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ))
        (fun _ _ ↦ (0 : ℝ)) := hZeroCov.2.1
    have hCovX' : IsCovariation 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ))
        (fun t ω ↦ C t ω 0 0) :=
      Kallenberg.Internal.StochasticCalculus.IsCovariation.congr hf hCovX hMUzero hMUzero
        (Indistinguishable.refl P _)
    have hCeq := Kallenberg.isCovariation_unique hf hZeroCov.1 hZeroCov.1 hCov0 hCovX'
    filter_upwards [hCeq] with ω hω t
    exact (hω t).symm
  have hMV : IsContinuousMartingalePart 𝓕 P V (fun t ω ↦ MY t ω 0) := by
    simpa using hMYpart 0
  have hMV_zero : Indistinguishable P (fun t ω ↦ MY t ω 0) (fun _ _ ↦ (0 : ℝ)) := by
    have hMVcov : IsCovariation 𝓕 P (fun t ω ↦ MY t ω 0) (fun t ω ↦ MY t ω 0)
        (fun t ω ↦ C t ω 0 0) := by
      simpa using hMYcov 0 0
    have hMVcov0 : IsCovariation 𝓕 P (fun t ω ↦ MY t ω 0) (fun t ω ↦ MY t ω 0)
        (fun _ _ ↦ (0 : ℝ)) :=
      Kallenberg.Internal.StochasticCalculus.IsCovariation.congr hf hMVcov
        (Indistinguishable.refl P _) (Indistinguishable.refl P _) hC00_zero
    have hMVopt0 : IsOptionalCovariation 𝓕 P (fun t ω ↦ MY t ω 0) (fun t ω ↦ MY t ω 0)
        (fun _ _ ↦ (0 : ℝ)) :=
      (isOptionalCovariation_iff_isCovariation hf hMV.isContinuousLocalMartingale
        hMV.isContinuousLocalMartingale _).2 hMVcov0
    have hMVcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ MY t ω 0 :=
      hMV.isContinuousLocalMartingale.continuous.mono fun ω h ↦ h.isCadlag
    have hinit := ae_eq_initial_of_isOptionalCovariation_self_zero hf
      hMV.isContinuousLocalMartingale.toIsLocalMartingale hMVcad hMVopt0
    filter_upwards [hinit, hMV.zero] with ω hω h0 t
    rw [hω t, h0]
  have hVpd : IsPurelyDiscontinuousSemimartingale 𝓕 P (fun t ω ↦ V t ω - V 0 ω) :=
    Kallenberg.Internal.Semimartingales.IsPurelyDiscontinuousSemimartingale.congr hf hMV.isPurelyDiscontinuous (by
      filter_upwards [hMV_zero] with ω hω t
      rw [hω t, sub_zero])
  have hZeroPartV : IsContinuousMartingalePart 𝓕 P V (fun _ _ ↦ (0 : ℝ)) :=
    { isSemimartingale := hMV.isSemimartingale
      isContinuousLocalMartingale := hZeroCLM
      zero := .of_forall fun _ ↦ rfl
      isPurelyDiscontinuous := by
        simpa using hVpd }
  have hMpartX_zero : ∀ i : Fin 1,
      IsContinuousMartingalePart 𝓕 P (fun t ω ↦ (!₂[U t ω]) i)
        (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) i) := by
    intro i
    fin_cases i
    simpa using hZeroPartU
  have hMpartY_zero : ∀ i : Fin 1,
      IsContinuousMartingalePart 𝓕 P (fun t ω ↦ (!₂[V t ω]) i)
        (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) i) := by
    intro i
    fin_cases i
    simpa using hZeroPartV
  let FX : ℝ → ℝ≥0 → Ω → ℝ := fun r u ω ↦
    (compensatedJumpSum (jumpMeasure (fun t ω ↦ !₂[U t ω]) ω) (ν ω)
      (jumpsAbove (EuclideanSpace ℝ (Fin 1)) r) u) 0
  let FY : ℝ → ℝ≥0 → Ω → ℝ := fun r u ω ↦
    (compensatedJumpSum (jumpMeasure (fun t ω ↦ !₂[V t ω]) ω) (ν ω)
      (jumpsAbove (EuclideanSpace ℝ (Fin 1)) r) u) 0
  have hforX (u : ℝ≥0) : TendstoInMeasure P (fun r ω ↦ FX r u ω) (𝓝[>] 0)
      (fun ω ↦ U u ω - U 0 ω - A u ω 0) := by
    have h := tendstoInMeasure_coord0 (Representation.forPart hf hXlc hMpartX_zero u)
    refine h.congr_right ?_
    filter_upwards with ω
    dsimp [FX]
    simp
  have hforY (u : ℝ≥0) : TendstoInMeasure P (fun r ω ↦ FY r u ω) (𝓝[>] 0)
      (fun ω ↦ V u ω - V 0 ω - A u ω 0) := by
    have h := tendstoInMeasure_coord0 (Representation.forPart hf hYlc hMpartY_zero u)
    refine h.congr_right ?_
    filter_upwards with ω
    dsimp [FY]
    simp
  let negative : Set (JumpVector (EuclideanSpace ℝ (Fin 1))) :=
    {x | x.val 0 < 0}
  have hneg_meas : MeasurableSet negative := by
    have hcoord : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ x.val 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp JumpVector.measurable_val
    exact measurableSet_lt hcoord measurable_const
  have hneg_prod : MeasurableSet (Set.univ ×ˢ negative :
      Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))) :=
    MeasurableSet.univ.prod hneg_meas
  let W : ℝ≥0 → Ω → JumpVector (EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞ :=
    fun _ _ x ↦ if x.val 0 < 0 then 1 else 0
  have hWmeas : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin 1)) ↦
      (if x.val 0 < 0 then (1 : ℝ≥0∞) else 0) := by
    have hcoord : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ x.val 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp JumpVector.measurable_val
    exact Measurable.ite (measurableSet_lt hcoord measurable_const) measurable_const measurable_const
  have hWpred : IsPredictableOnMarks 𝓕 W := hWmeas.comp measurable_snd
  have hW_int : ∀ (ξ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))) (ω : Ω),
      markedLIntegral W ξ ω = ξ ω (Set.univ ×ˢ negative) := by
    intro ξ ω
    unfold markedLIntegral
    rw [← lintegral_indicator_one hneg_prod]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p.2.val 0 < 0
    · have hmem : p ∈ Set.univ ×ˢ negative := ⟨trivial, hp⟩
      simp [W, Set.indicator, hmem, hp]
    · have hmem : p ∉ Set.univ ×ˢ negative := fun h ↦ hp h.2
      simp [W, Set.indicator, hmem, hp]
  have hX_neg_zero : ∀ᵐ ω ∂P, jumpMeasure (fun t ω ↦ !₂[U t ω]) ω
      (Set.univ ×ˢ negative) = 0 := by
    filter_upwards [hu, hXcad, hUcad] with ω hω hcadω hUcadω
    change jumpPointMeasure (fun t ↦ (!₂[U t ω] : EuclideanSpace ℝ (Fin 1))) _ = 0
    rw [jumpPointMeasure, Measure.sum_apply _ hneg_prod]
    have hzero : ∀ τ : {τ : ℝ≥0 // 0 < τ ∧
        pathJump (fun t ↦ (!₂[U t ω] : EuclideanSpace ℝ (Fin 1))) τ ≠ 0},
        Measure.dirac ((τ : ℝ≥0), (⟨pathJump (fun t ↦ (!₂[U t ω] : EuclideanSpace ℝ (Fin 1))) τ,
          τ.2.2⟩ : JumpVector (EuclideanSpace ℝ (Fin 1)))) (Set.univ ×ˢ negative) = 0 := by
      intro τ
      have hcoord := pathJump_embd_coord (hx := hUcadω) τ
      have hnonneg : 0 ≤ pathJump (fun t ↦ U t ω) τ := pathJump_nonneg_of_monotone hω τ
      have hnot : ((τ : ℝ≥0), (⟨pathJump (fun t ↦ (!₂[U t ω] : EuclideanSpace ℝ (Fin 1))) τ,
          τ.2.2⟩ : JumpVector (EuclideanSpace ℝ (Fin 1)))) ∉ Set.univ ×ˢ negative := by
        rintro ⟨-, hmem⟩
        change (pathJump (fun t ↦ (!₂[U t ω] : EuclideanSpace ℝ (Fin 1))) τ) 0 < 0 at hmem
        rw [hcoord] at hmem
        exact not_lt.mpr hnonneg hmem
      exact (dirac_eq_zero_iff_notMem hneg_prod).2 hnot
    exact (tsum_congr fun τ ↦ hzero τ).trans tsum_zero
  have hν_neg_zero : ∀ᵐ ω ∂P, ν ω (Set.univ ×ˢ negative) = 0 := by
    have heq := Kallenberg.Internal.BrownianCalculus.lintegral_markedLIntegral_eq_of_isCompensatorMeasure hf hcompX hWpred
    have hL : ∫⁻ ω, markedLIntegral W ξX ω ∂P = 0 := by
      have hξ0 : ∀ᵐ ω ∂P, markedLIntegral W ξX ω = 0 := by
        filter_upwards [hξXeq, hX_neg_zero] with ω h1 h2
        rw [hW_int ξX ω, h1, h2]
      rw [lintegral_congr_ae hξ0, lintegral_zero]
    have hR : ∫⁻ ω, markedLIntegral W ν ω ∂P = ∫⁻ ω, ν ω (Set.univ ×ˢ negative) ∂P :=
      lintegral_congr_ae (Eventually.of_forall fun ω ↦ hW_int ν ω)
    have hzero : ∫⁻ ω, ν ω (Set.univ ×ˢ negative) ∂P = 0 := by
      rw [← hR, ← heq, hL]
    have hmeas : Measurable fun ω ↦ ν ω (Set.univ ×ˢ negative) :=
      (Measure.measurable_coe hneg_prod).comp hcompX.isMarkedRandomMeasure.measurable
    exact (lintegral_eq_zero_iff hmeas).1 hzero
  have hY_neg_zero : ∀ᵐ ω ∂P, jumpMeasure (fun t ω ↦ !₂[V t ω]) ω
      (Set.univ ×ˢ negative) = 0 := by
    have heq := Kallenberg.Internal.BrownianCalculus.lintegral_markedLIntegral_eq_of_isCompensatorMeasure hf hcompY hWpred
    have hν_int : ∫⁻ ω, markedLIntegral W ν ω ∂P = 0 := by
      have hR : ∫⁻ ω, markedLIntegral W ν ω ∂P = ∫⁻ ω, ν ω (Set.univ ×ˢ negative) ∂P :=
        lintegral_congr_ae (Eventually.of_forall fun ω ↦ hW_int ν ω)
      rw [hR]
      exact lintegral_eq_zero_of_ae_eq_zero hν_neg_zero
    have hξY_int : ∫⁻ ω, ξY ω (Set.univ ×ˢ negative) ∂P = 0 := by
      have hcongr : ∫⁻ ω, markedLIntegral W ξY ω ∂P = ∫⁻ ω, ξY ω (Set.univ ×ˢ negative) ∂P :=
        lintegral_congr_ae (Eventually.of_forall fun ω ↦ hW_int ξY ω)
      rw [← hcongr, heq, hν_int]
    have hmeas : Measurable fun ω ↦ ξY ω (Set.univ ×ˢ negative) :=
      (Measure.measurable_coe hneg_prod).comp hcompY.source.measurable
    have hξY0 : ∀ᵐ ω ∂P, ξY ω (Set.univ ×ˢ negative) = 0 :=
      (lintegral_eq_zero_iff hmeas).1 hξY_int
    filter_upwards [hξY0, hξYeq] with ω h1 h2
    rw [← h2, h1]
  have hVjump_nonneg : ∀ᵐ ω ∂P, ∀ τ, 0 ≤ pathJump (fun t ↦ V t ω) τ := by
    filter_upwards [hYcad, hVcad, hY_neg_zero] with ω hcad hVcadω hneg τ
    by_contra hlt
    have hlt' : pathJump (fun t ↦ V t ω) τ < 0 := lt_of_not_ge hlt
    have hτpos : 0 < τ := by
      by_contra hτ
      have hτ0 : τ = 0 := le_antisymm (not_lt.1 hτ) zero_le
      rw [hτ0, pathJump_zero_eq] at hlt'
      exact lt_irrefl 0 hlt'
    have hcoord := pathJump_embd_coord (hx := hVcadω) τ
    have hne : pathJump (fun t ↦ (!₂[V t ω] : EuclideanSpace ℝ (Fin 1))) τ ≠ 0 := by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      simp only [PiLp.zero_apply] at this
      rw [hcoord] at this
      exact (ne_of_lt hlt') this
    let v : JumpVector (EuclideanSpace ℝ (Fin 1)) :=
      ⟨pathJump (fun t ↦ (!₂[V t ω] : EuclideanSpace ℝ (Fin 1))) τ, hne⟩
    let p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) := (τ, v)
    have hp_mem : p ∈ (Set.univ ×ˢ negative :
        Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))) := by
      refine ⟨trivial, ?_⟩
      change (pathJump (fun t ↦ (!₂[V t ω] : EuclideanSpace ℝ (Fin 1))) τ) 0 < 0
      rw [hcoord]
      exact hlt'
    have h1 : jumpMeasure (fun t ω ↦ !₂[V t ω]) ω {p} = 1 := by
      change jumpPointMeasure (fun t ↦ (!₂[V t ω] : EuclideanSpace ℝ (Fin 1))) {p} = 1
      rw [jumpPointMeasure_singleton hcad p]
      exact ite_eq_left ⟨hτpos, rfl⟩
    have h2 : jumpMeasure (fun t ω ↦ !₂[V t ω]) ω {p} ≤
        jumpMeasure (fun t ω ↦ !₂[V t ω]) ω (Set.univ ×ˢ negative) :=
      measure_mono (Set.singleton_subset_iff.mpr hp_mem)
    have hle : (1 : ℝ≥0∞) ≤ 0 := by
      rw [h1] at h2
      rwa [hneg] at h2
    exact (not_le_of_gt (by norm_num : (0 : ℝ≥0∞) < 1)) hle
  have hmonoV_rat : ∀ q₁ q₂ : ℚ≥0, q₁ < q₂ → ∀ᵐ ω ∂P, V (q₁ : ℝ≥0) ω ≤ V (q₂ : ℝ≥0) ω := by
    intro q₁ q₂ hq
    let s : ℝ≥0 := (q₁ : ℝ≥0)
    let t : ℝ≥0 := (q₂ : ℝ≥0)
    have hst : s < t := by
      dsimp [s, t]
      exact_mod_cast hq
    have hstle : s ≤ t := le_of_lt hst
    have hDX : TendstoInMeasure P (fun r ω ↦ FX r t ω - FX r s ω) (𝓝[>] 0)
        (fun ω ↦ (U t ω - U s ω) - (A t ω 0 - A s ω 0)) := by
      have h := tendstoInMeasure_sub (hforX t) (hforX s)
      refine h.congr_right ?_
      filter_upwards with ω
      ring
    have hDY : TendstoInMeasure P (fun r ω ↦ FY r t ω - FY r s ω) (𝓝[>] 0)
        (fun ω ↦ (V t ω - V s ω) - (A t ω 0 - A s ω 0)) := by
      have h := tendstoInMeasure_sub (hforY t) (hforY s)
      refine h.congr_right ?_
      filter_upwards with ω
      ring
    have hD : TendstoInMeasure P
        (fun r ω ↦ (FY r t ω - FY r s ω) - (FX r t ω - FX r s ω)) (𝓝[>] 0)
        (fun ω ↦ (V t ω - V s ω) - (U t ω - U s ω)) := by
      have h := tendstoInMeasure_sub hDY hDX
      refine h.congr_right ?_
      filter_upwards with ω
      ring
    obtain ⟨rseq, hrseq, hrconv⟩ := TendstoInMeasure.exists_seq_tendsto_ae' hD
    have hrmem : ∀ᶠ n in atTop, 0 < rseq n ∧ rseq n ≤ 1 := by
      have h1 : ∀ᶠ n in atTop, 0 < rseq n := (tendsto_nhdsWithin_iff.mp hrseq).2
      have h2 : ∀ᶠ n in atTop, rseq n < 1 :=
        (tendsto_nhdsWithin_iff.mp hrseq).1.eventually (Iio_mem_nhds zero_lt_one)
      filter_upwards [h1, h2] with n hn1 hn2 using ⟨hn1, le_of_lt hn2⟩
    let JX0 : ℝ → ℝ≥0 → Ω → ℝ := fun r u ω ↦
      ∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩
          {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc 0 u}, p.2.val 0
        ∂jumpMeasure (fun t ω ↦ !₂[U t ω]) ω
    let JY0 : ℝ → ℝ≥0 → Ω → ℝ := fun r u ω ↦
      ∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) r ∩
          {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc 0 u}, p.2.val 0
        ∂jumpMeasure (fun t ω ↦ !₂[V t ω]) ω
    let K : ℝ → ℝ≥0 → Ω → ℝ := fun r u ω ↦
      ∫ p in {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) |
          r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1} ∩ {p | p.1 ∈ Set.Ioc 0 u}, p.2.val 0 ∂(ν ω)
    have hFX_all : ∀ᵐ ω ∂P, ∀ n, 0 < rseq n → rseq n ≤ 1 →
        FX (rseq n) t ω = JX0 (rseq n) t ω - K (rseq n) t ω ∧
        FX (rseq n) s ω = JX0 (rseq n) s ω - K (rseq n) s ω := by
      rw [ae_all_iff]
      intro n
      by_cases hn : 0 < rseq n ∧ rseq n ≤ 1
      · filter_upwards [compensatedJumpSum_coord0_eq (x := U) hXcad hν_bf hn.1 hn.2 t,
          compensatedJumpSum_coord0_eq (x := U) hXcad hν_bf hn.1 hn.2 s] with ω h1 h2
        intro _ _
        exact ⟨h1, h2⟩
      · exact Eventually.of_forall fun ω h1 h2 ↦ absurd ⟨h1, h2⟩ hn
    have hFY_all : ∀ᵐ ω ∂P, ∀ n, 0 < rseq n → rseq n ≤ 1 →
        FY (rseq n) t ω = JY0 (rseq n) t ω - K (rseq n) t ω ∧
        FY (rseq n) s ω = JY0 (rseq n) s ω - K (rseq n) s ω := by
      rw [ae_all_iff]
      intro n
      by_cases hn : 0 < rseq n ∧ rseq n ≤ 1
      · filter_upwards [compensatedJumpSum_coord0_eq (x := V) hYcad hν_bf hn.1 hn.2 t,
          compensatedJumpSum_coord0_eq (x := V) hYcad hν_bf hn.1 hn.2 s] with ω h1 h2
        intro _ _
        exact ⟨h1, h2⟩
      · exact Eventually.of_forall fun ω h1 h2 ↦ absurd ⟨h1, h2⟩ hn
    have hD_bound : ∀ᵐ ω ∂P, ∀ n, 0 < rseq n → rseq n ≤ 1 →
        -(U t ω - U s ω) ≤
          (FY (rseq n) t ω - FY (rseq n) s ω) - (FX (rseq n) t ω - FX (rseq n) s ω) := by
      filter_upwards [hu, hUcad, hVcad, hXcad, hYcad, hVjump_nonneg, hFX_all, hFY_all]
        with ω huω hUcadω hVcadω hXcadω hYcadω hVjumpω hFXω hFYω
      intro n hrn hrn1
      obtain ⟨hFXt, hFXs⟩ := hFXω n hrn hrn1
      obtain ⟨hFYt, hFYs⟩ := hFYω n hrn hrn1
      have hρX : (jumpMeasure (fun t ω ↦ !₂[U t ω]) ω).IsPointMeasure :=
        isPointMeasure_jumpPointMeasure hXcadω
      have hρY : (jumpMeasure (fun t ω ↦ !₂[V t ω]) ω).IsPointMeasure :=
        isPointMeasure_jumpPointMeasure hYcadω
      have hXsub := setIntegral_coord0_Ioc_sub_Ioc (ρ := jumpMeasure (fun t ω ↦ !₂[U t ω]) ω)
        hρX hrn hstle
      have hYsub := setIntegral_coord0_Ioc_sub_Ioc (ρ := jumpMeasure (fun t ω ↦ !₂[V t ω]) ω)
        hρY hrn hstle
      have hDeq :
          (FY (rseq n) t ω - FY (rseq n) s ω) - (FX (rseq n) t ω - FX (rseq n) s ω) =
            (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) (rseq n) ∩
                {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc s t}, p.2.val 0
              ∂jumpMeasure (fun t ω ↦ !₂[V t ω]) ω) -
            (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) (rseq n) ∩
                {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc s t}, p.2.val 0
              ∂jumpMeasure (fun t ω ↦ !₂[U t ω]) ω) := by
        dsimp [JX0, JY0, K] at hXsub hYsub ⊢
        rw [hFYt, hFYs, hFXt, hFXs]
        linear_combination hYsub - hXsub
      rw [hDeq]
      have hY_nn : 0 ≤ ∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) (rseq n) ∩
          {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc s t}, p.2.val 0
          ∂jumpMeasure (fun t ω ↦ !₂[V t ω]) ω := by
        simpa [jumpMeasure] using
          setIntegral_jumpMeasure_Ioc_nonneg (x := fun u ↦ V u ω) hVcadω hVjumpω hrn
      have hX_le : (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin 1)) (rseq n) ∩
          {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) | p.1 ∈ Set.Ioc s t}, p.2.val 0
          ∂jumpMeasure (fun t ω ↦ !₂[U t ω]) ω) ≤ U t ω - U s ω := by
        simpa [jumpMeasure] using
          setIntegral_jumpMeasure_Ioc_le_of_monotone (x := fun u ↦ U u ω) hUcadω huω hrn hstle
      linarith
    have hconv2 : ∀ᵐ ω ∂P, Tendsto (fun n ↦
        (FY (rseq n) t ω - FY (rseq n) s ω) - (FX (rseq n) t ω - FX (rseq n) s ω))
        atTop (𝓝 ((V t ω - V s ω) - (U t ω - U s ω))) := hrconv
    filter_upwards [hconv2, hD_bound] with ω hlim hb
    -- take the limit of the lower bound
    have hlim_bound : -(U t ω - U s ω) ≤ (V t ω - V s ω) - (U t ω - U s ω) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [hrmem] with n hn using hb n hn.1 hn.2
    linarith
  -- Extend from rationals to all times by right-continuity.
  have hmonoV_all : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → V s ω ≤ V t ω := by
    have hrat : ∀ᵐ ω ∂P, ∀ q₁ q₂ : ℚ≥0, q₁ ≤ q₂ → V (q₁ : ℝ≥0) ω ≤ V (q₂ : ℝ≥0) ω := by
      have h1 : ∀ᵐ ω ∂P, ∀ q : ℚ≥0 × ℚ≥0, q.1 < q.2 → V (q.1 : ℝ≥0) ω ≤ V (q.2 : ℝ≥0) ω := by
        rw [ae_all_iff]
        intro q
        by_cases hq : q.1 < q.2
        · filter_upwards [hmonoV_rat q.1 q.2 hq] with ω hω _
          exact hω
        · exact Eventually.of_forall fun ω h ↦ absurd h hq
      filter_upwards [h1] with ω hω q₁ q₂ hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hω (q₁, q₂) hlt
      · rw [heq]
    filter_upwards [hrat, hVcad] with ω hω hcad
    intro s t hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · obtain ⟨u, -, hu_gt, hu_tend⟩ :=
        denseRange_nnratCast.exists_seq_strictAnti_tendsto NNRat.cast_mono s
      obtain ⟨v, -, hv_gt, hv_tend⟩ :=
        denseRange_nnratCast.exists_seq_strictAnti_tendsto NNRat.cast_mono t
      have hu_within : Tendsto (fun n ↦ ((u n : ℚ≥0) : ℝ≥0)) atTop (𝓝[>] s) :=
        tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Eventually.of_forall hu_gt⟩
      have hv_within : Tendsto (fun n ↦ ((v n : ℚ≥0) : ℝ≥0)) atTop (𝓝[>] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨hv_tend, Eventually.of_forall hv_gt⟩
      have hfs : Tendsto (fun n ↦ V ((u n : ℚ≥0) : ℝ≥0) ω) atTop (𝓝 (V s ω)) :=
        (show Tendsto (fun r : ℝ≥0 ↦ V r ω) (𝓝[>] s) (𝓝 (V s ω)) from hcad.isRightContinuous s).comp hu_within
      have hgt : Tendsto (fun n ↦ V ((v n : ℚ≥0) : ℝ≥0) ω) atTop (𝓝 (V t ω)) :=
        (show Tendsto (fun r : ℝ≥0 ↦ V r ω) (𝓝[>] t) (𝓝 (V t ω)) from hcad.isRightContinuous t).comp hv_within
      have hev : ∀ᶠ n in atTop, ((u n : ℚ≥0) : ℝ≥0) ≤ ((v n : ℚ≥0) : ℝ≥0) := by
        have hltu : ∀ᶠ n in atTop, ((u n : ℚ≥0) : ℝ≥0) < t :=
          hu_tend.eventually (Iio_mem_nhds hlt)
        filter_upwards [hltu, Eventually.of_forall hv_gt] with n hn hvn
        exact le_of_lt (lt_of_lt_of_le hn (le_of_lt hvn))
      exact le_of_tendsto_of_tendsto hfs hgt
        (hev.mono fun n hn ↦ hω (u n) (v n) (by exact_mod_cast hn))
  filter_upwards [hmonoV_all] with ω hω
  exact hω

end Kallenberg.Internal.Semimartingales.ShapeTransfer

