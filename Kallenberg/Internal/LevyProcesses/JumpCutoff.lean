/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.LevyItoConstruction
public import Kallenberg.Internal.Semimartingales.MartingaleJumpSquares
public import Kallenberg.Feller.Characteristics
public import Kallenberg.Internal.LevyProcesses.EuclideanLine

/-! # The cut-off jumps of a real process

* `largeJumpCutoff`: a continuous function `g` on the line with `g x = 0` for `|x| ≤ 1` and
  `g x = x` for `|x| ≥ 2`.
* `jumpSumProcess`: the sum of the `g (ΔX_s)`, `s ≤ t`; it is adapted, càdlàg and of locally finite
  variation (`jumpSumProcess_properties`).
* `exists_isLevyItoRepresentation_real`: the Lévy–Itô representation of a real Lévy process.
* `integral_jumpPointMeasure_toEuclideanOne`: the sum of the `g (Δx_s)` is an integral with respect
  to the point measure of the jumps. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-! ### Elementary facts on `toEuclideanOne` -/

private lemma toEuclideanOne_enorm (x : ℝ) : ‖toEuclideanOne x‖ₑ = ‖x‖ₑ := by
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
  refine congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (NNReal.coe_injective ?_)
  simpa using norm_toEuclideanOne x

/-! ### The cutoff function and the large-jump process -/

/-- The continuous cutoff `x ↦ x max 0 (min 1 (|x| - 1))`, which vanishes for `|x| ≤ 1` and equals
`x` for `|x| ≥ 2`. -/
noncomputable def largeJumpCutoff (x : ℝ) : ℝ := x * max 0 (min 1 (|x| - 1))

/-- The function `largeJumpCutoff` is continuous. -/
lemma continuous_largeJumpCutoff : Continuous largeJumpCutoff := by
  unfold largeJumpCutoff
  fun_prop

/-- The function `largeJumpCutoff` vanishes on `[-1, 1]`. -/
lemma largeJumpCutoff_eq_zero_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : largeJumpCutoff x = 0 := by
  have h : min (1 : ℝ) (|x| - 1) ≤ 0 := by
    apply min_le_of_right_le
    linarith
  have hmax : max (0 : ℝ) (min 1 (|x| - 1)) = 0 := max_eq_left h
  simp [largeJumpCutoff, hmax]

/-- The function `largeJumpCutoff` is the identity on `{|x| ≥ 2}`. -/
lemma largeJumpCutoff_eq_self_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) : largeJumpCutoff x = x := by
  have h : min (1 : ℝ) (|x| - 1) = 1 := by
    apply min_eq_left
    linarith
  have hmax : max (0 : ℝ) (min 1 (|x| - 1)) = 1 := by rw [h]; norm_num
  simp [largeJumpCutoff, hmax]

/-- The function `largeJumpCutoff` satisfies `|largeJumpCutoff x| ≤ |x|`. -/
lemma abs_largeJumpCutoff_le (x : ℝ) : |largeJumpCutoff x| ≤ |x| := by
  have h0 : (0 : ℝ) ≤ max 0 (min 1 (|x| - 1)) := le_max_left _ _
  have h1 : max (0 : ℝ) (min 1 (|x| - 1)) ≤ 1 := by
    apply max_le (by norm_num) (min_le_left _ _)
  unfold largeJumpCutoff
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg x) h1

private lemma jumpCutoff_eventually_zero : ∀ᶠ x in 𝓝 (0 : ℝ), largeJumpCutoff x = 0 := by
  have h : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
  filter_upwards [h] with x hx
  apply largeJumpCutoff_eq_zero_of_abs_le_one
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  exact hx.le

/-- The sum `L_t = ∑_{s ≤ t} g(ΔX_s)` of the cut-off jumps of `X`, with `g = largeJumpCutoff`. -/
noncomputable def jumpSumProcess {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => ∑' s : Set.Iic t, largeJumpCutoff (pathJump (fun r ↦ X r ω) (s : ℝ≥0))

/-- The process `X - L`, where `L` is the sum of the cut-off jumps of `X`. -/
noncomputable def subJumpSumProcess {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => X t ω - jumpSumProcess X t ω

/-- For an adapted process `X` with almost surely càdlàg paths, the sum `L` of the cut-off jumps is
adapted, almost surely càdlàg and of locally finite variation, and its jumps are `g(ΔX)`, with
`g = largeJumpCutoff`. -/
lemma jumpSumProcess_properties {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    Adapted 𝓕 (jumpSumProcess X) ∧
      (∀ᵐ ω ∂P, IsCadlag fun t ↦ jumpSumProcess X t ω) ∧
      HasLocallyFiniteVariation P (jumpSumProcess X) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, pathJump (fun r ↦ jumpSumProcess X r ω) t =
        largeJumpCutoff (pathJump (fun r ↦ X r ω) t)) := by
  have hrc (m' : MeasurableSpace Ω) (hm' : m' ≤ m) : (Filtration.const ℝ≥0 m' hm').IsRightContinuous := by
    refine ⟨fun t ↦ ?_⟩
    rw [Filtration.rightCont_eq]
    exact iInf₂_le (t + 1) (lt_add_one t)
  refine ⟨fun T ↦ ?_, ?_⟩
  · -- the path stopped at `T` is adapted to the constant filtration `𝓕 T` and has the same jumps up to `T`
    have := hrc (𝓕 T) (𝓕.le T)
    have h := (Kallenberg.Internal.Semimartingales.adapted_tsum_comp_pathJump (P := P) (g := largeJumpCutoff)
      (𝓕 := Filtration.const ℝ≥0 (𝓕 T) (𝓕.le T))
      (X := fun s ω ↦ X (min (s : WithTop ℝ≥0) (T : WithTop ℝ≥0)).untopA ω)
      ⟨h𝓕.isComplete, fun _ ↦ h𝓕.measurableSet_of_null T⟩
      (fun s ↦ (hX _).mono (𝓕.mono (by
        rw [Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
        exact min_le_right s T)) le_rfl)
      (hcad.mono fun ω hω ↦ Kallenberg.Internal.Semimartingales.isCadlag_stoppedPath hω)
      continuous_largeJumpCutoff jumpCutoff_eventually_zero).1 T
    refine Kallenberg.Internal.Semimartingales.measurable_of_ae_eq_of_measurable h𝓕 h ?_
    filter_upwards [hcad] with ω hω
    refine tsum_congr fun s ↦ ?_
    rw [Kallenberg.Internal.Semimartingales.pathJump_stoppedPath (x := fun r ↦ X r ω) (ω := ω) hω (fun _ ↦ (T : WithTop ℝ≥0)),
      ite_eq_left (show ((s : ℝ≥0) : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) from WithTop.coe_le_coe.2 s.2)]
  · have := hrc m le_rfl
    exact (Kallenberg.Internal.Semimartingales.adapted_tsum_comp_pathJump (g := largeJumpCutoff)
      (𝓕 := Filtration.const ℝ≥0 m le_rfl) ⟨h𝓕.isComplete, fun t A hA ↦ 𝓕.le t _ (h𝓕.measurableSet_of_null t A hA)⟩
      (fun t ↦ (hX t).mono (𝓕.le t) le_rfl) hcad continuous_largeJumpCutoff jumpCutoff_eventually_zero).2

/-! ### Lévy–Itô representation of a real Lévy process -/

/-- A real Lévy process with càdlàg paths has a Lévy–Itô representation on an extension of the
probability space, in `EuclideanSpace ℝ (Fin 1)` via `toEuclideanOne`. -/
lemma exists_isLevyItoRepresentation_real {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsLevyProcess X P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (b : EuclideanSpace ℝ (Fin 1)) (σ : Matrix (Fin 1) (Fin 1) ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin 1)))
      (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1))
      (η : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsLevyItoRepresentation (fun t ω ↦ toEuclideanOne (X t (π ω))) b σ ν B η P' := by
  classical
  have hXm : ∀ t, AEMeasurable (X t) P :=
    (Kallenberg.IsLevyProcess.isProbabilityMeasure_and_aemeasurable hX).2
  have hYm : ∀ t, AEMeasurable (fun ω ↦ toEuclideanOne (X t ω)) P := fun t =>
    measurable_toEuclideanOne.comp_aemeasurable (hXm t)
  have hcont : IsContinuousInProbability (fun t ω ↦ toEuclideanOne (X t ω)) P := by
    intro t
    rw [tendstoInMeasure_iff_enorm]
    intro ε hε hεtop
    have hXcont := (tendstoInMeasure_iff_enorm.mp (hX.tendstoInMeasure t)) ε hε hεtop
    have hEq : ∀ s : ℝ≥0,
        P {ω | ε ≤ ‖toEuclideanOne (X s ω) - toEuclideanOne (X t ω)‖ₑ} =
          P {ω | ε ≤ ‖X s ω - X t ω‖ₑ} := by
      intro s
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [toEuclideanOne_sub, toEuclideanOne_enorm]
    simp_rw [hEq]
    exact hXcont
  have hzero : ∀ᵐ ω ∂P, toEuclideanOne (X 0 ω) = 0 := by
    filter_upwards [hX.zero] with ω h
    simp [h, toEuclideanOne_zero]
  have hstat : HasStationaryIncrements (fun t ω ↦ toEuclideanOne (X t ω)) P := by
    intro s t h
    have hcomp := (hX.hasStationaryIncrements s t h).comp measurable_toEuclideanOne
    simp only [Function.comp_def] at hcomp
    have hfun1 : (fun ω ↦ toEuclideanOne (X (s + h) ω - X s ω)) =
        fun ω ↦ toEuclideanOne (X (s + h) ω) - toEuclideanOne (X s ω) := by
      funext ω
      exact (toEuclideanOne_sub _ _).symm
    have hfun2 : (fun ω ↦ toEuclideanOne (X (t + h) ω - X t ω)) =
        fun ω ↦ toEuclideanOne (X (t + h) ω) - toEuclideanOne (X t ω) := by
      funext ω
      exact (toEuclideanOne_sub _ _).symm
    rw [hfun1, hfun2] at hcomp
    exact hcomp
  have hind : HasIndepIncrements (fun t ω ↦ toEuclideanOne (X t ω)) P := by
    intro n t ht
    have h1 : iIndepFun (fun (i : Fin n) (ω : Ω) ↦
        toEuclideanOne (X (t i.succ) ω - X (t i.castSucc) ω)) P :=
      (hX.hasIndepIncrements n t ht).comp (fun _ => toEuclideanOne) (fun _ => measurable_toEuclideanOne)
    refine (iIndepFun_congr (f := fun (i : Fin n) (ω : Ω) ↦
        toEuclideanOne (X (t i.succ) ω - X (t i.castSucc) ω))
      (g := fun (i : Fin n) (ω : Ω) ↦
        toEuclideanOne (X (t i.succ) ω) - toEuclideanOne (X (t i.castSucc) ω))
      (fun i => Eventually.of_forall fun ω => ?_)).1 h1
    exact (toEuclideanOne_sub _ _).symm
  obtain ⟨Y, hYver, hYcad, Ω', m', P', π, b, σ, ν, B, η, hP', hπ, hπsurj, hrep⟩ :=
    (Kallenberg.Internal.LevyProcesses.hasStationaryIndepIncrements_iff_exists_isLevyItoRepresentation
      (X := fun t ω ↦ toEuclideanOne (X t ω)) hYm hcont hzero).1
      ⟨hstat, hind⟩
  have hYX : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = toEuclideanOne (X t ω) := by
    have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, Y (q : ℝ≥0) ω = toEuclideanOne (X (q : ℝ≥0) ω) :=
      ae_all_iff.2 fun q => (hYver (q : ℝ≥0)).symm
    filter_upwards [hrat, hYcad, hcad] with ω hq hYc hXc
    have hXc' : IsCadlag fun t : ℝ≥0 ↦ toEuclideanOne (X t ω) :=
      hXc.continuous_comp continuous_toEuclideanOne
    have hfun : (fun t : ℝ≥0 ↦ Y t ω) = fun t ↦ toEuclideanOne (X t ω) :=
      eq_of_isRightContinuous_of_eq_on_nnrat hYc.isRightContinuous hXc'.isRightContinuous hq
    intro t
    exact congrFun hfun t
  have hrepX : IsLevyItoRepresentation (fun t ω ↦ toEuclideanOne (X t (π ω))) b σ ν B η P' := by
    obtain ⟨Z, hZint, hZeq⟩ := hrep.ae_eq
    refine { isLevyMeasure := hrep.isLevyMeasure, isBrownianVec := hrep.isBrownianVec
             isPoissonProcess := hrep.isPoissonProcess, indepFun := hrep.indepFun
             ae_eq := ⟨Z, hZint, ?_⟩ }
    filter_upwards [hZeq, hπ.quasiMeasurePreserving.ae hYX] with ω hZω hXω t
    rw [← hXω t]
    exact hZω t
  exact ⟨Ω', m', P', π, b, σ, ν, B, η, hP', hπ, hπsurj, hrepX⟩

/-! ### The integral of the cutoff against the jump point measure -/

/-- The jumps of `toEuclideanOne ∘ x` are the images under `toEuclideanOne` of the jumps of `x`. -/
lemma pathJump_toEuclideanOne {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    pathJump (fun r ↦ toEuclideanOne (x r)) t = toEuclideanOne (pathJump x t) := by
  by_cases ht : t = 0
  · subst t
    rw [pathJump_zero_eq, pathJump_zero_eq, toEuclideanOne_zero]
  · have hpos : (0 : ℝ≥0) < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    have hleft : Function.leftLim (fun r ↦ toEuclideanOne (x r)) t =
        toEuclideanOne (Function.leftLim x t) := by
      apply leftLim_eq_of_tendsto (h := hne)
      exact (continuous_toEuclideanOne.tendsto _).comp (hx.tendsto_nhdsLT_leftLim t)
    rw [pathJump, hleft, pathJump]
    exact toEuclideanOne_sub _ _

/-- For a càdlàg real path, the integral of the cutoff against the jump point measure is the sum of
the cutoffs of the jumps up to time `t`. -/
lemma integral_jumpPointMeasure_toEuclideanOne {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    ∫ p in (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin 1))))),
        largeJumpCutoff (p.2.val 0) ∂jumpPointMeasure (fun r ↦ toEuclideanOne (x r)) =
      ∑' s : Set.Iic t, largeJumpCutoff (pathJump x s) := by
  classical
  let E := EuclideanSpace ℝ (Fin 1)
  let xE : ℝ≥0 → E := fun r ↦ toEuclideanOne (x r)
  let A : Set (ℝ≥0 × JumpVector E) := Set.Ioc 0 t ×ˢ Set.univ
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  let F : ℝ≥0 × JumpVector E → ℝ := fun p => A.indicator (fun p => largeJumpCutoff (p.2.val 0)) p
  have hcoord : Measurable (fun v : E => v 0) := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hinner : Measurable (fun p : ℝ≥0 × JumpVector E => largeJumpCutoff (p.2.val 0)) :=
    continuous_largeJumpCutoff.measurable.comp
      (hcoord.comp (JumpVector.measurable_val.comp measurable_snd))
  have hFmeas : Measurable F := hinner.indicator hA
  have hEqInt : ∫ p in A, largeJumpCutoff (p.2.val 0) ∂jumpPointMeasure xE =
      ∫ p, F p ∂jumpPointMeasure xE := by
    rw [integral_indicator hA]
  rw [hEqInt]
  let z : {τ : ℝ≥0 // 0 < τ ∧ pathJump xE τ ≠ 0} → ℝ≥0 × JumpVector E :=
    fun τ => ((τ : ℝ≥0), (⟨pathJump xE τ, τ.2.2⟩ : JumpVector E))
  have hxEeq : ∀ (τ : ℝ≥0), pathJump xE τ = toEuclideanOne (pathJump x τ) := fun τ =>
    pathJump_toEuclideanOne hx τ
  have hsum : ∫⁻ p, ‖F p‖ₑ ∂jumpPointMeasure xE =
      ∑' τ : {τ : ℝ≥0 // 0 < τ ∧ pathJump xE τ ≠ 0}, ‖F (z τ)‖ₑ := by
    rw [jumpPointMeasure, lintegral_sum_measure]
    exact tsum_congr fun τ => lintegral_dirac _ _
  have hint : Integrable F (jumpPointMeasure xE) := by
    refine ⟨hFmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    change ∫⁻ p, ‖F p‖ₑ ∂jumpPointMeasure xE < ∞
    rw [hsum]
    let S : Set ℝ≥0 := {s : ℝ≥0 | s ≤ t ∧ (1 : ℝ) ≤ ‖pathJump x s‖}
    have hSfin : S.Finite := finite_setOf_le_norm_pathJump hx t (by norm_num)
    let T : Set {τ : ℝ≥0 // 0 < τ ∧ pathJump xE τ ≠ 0} :=
      {τ | (τ : ℝ≥0) ∈ S}
    have hTfin : T.Finite :=
      hSfin.preimage_embedding ⟨Subtype.val, Subtype.val_injective⟩
    have hzero : ∀ τ ∉ hTfin.toFinset, ‖F (z τ)‖ₑ = 0 := by
      intro τ hτ
      have hnot : ((τ : ℝ≥0) ∉ S) := fun hmem =>
        hτ (hTfin.mem_toFinset.mpr hmem)
      have hFn : F (z τ) = 0 := by
        by_cases hle : (τ : ℝ≥0) ≤ t
        · have hlt : ‖pathJump x (τ : ℝ≥0)‖ < 1 := by
            have hnot' : ¬ ((1 : ℝ) ≤ ‖pathJump x (τ : ℝ≥0)‖) := by
              intro hge
              exact hnot ⟨hle, hge⟩
            exact lt_of_not_ge hnot'
          have habs : |pathJump x (τ : ℝ≥0)| < 1 := by
            simpa [Real.norm_eq_abs] using hlt
          have hzc : (z τ).2.val 0 = pathJump x (τ : ℝ≥0) := by
            change (pathJump xE (τ : ℝ≥0)) 0 = pathJump x (τ : ℝ≥0)
            rw [hxEeq, toEuclideanOne_apply]
          have hmemA : z τ ∈ A := ⟨⟨τ.2.1, hle⟩, trivial⟩
          change A.indicator (fun p => largeJumpCutoff (p.2.val 0)) (z τ) = 0
          rw [Set.indicator_of_mem hmemA, hzc]
          exact largeJumpCutoff_eq_zero_of_abs_le_one habs.le
        · have hnotA : z τ ∉ A := fun hmem => hle hmem.1.2
          simp [F, Set.indicator, hnotA]
      rw [hFn, enorm_zero]
    rw [tsum_eq_sum (s := hTfin.toFinset) (fun τ hτ => hzero τ hτ)]
    exact ENNReal.sum_lt_top.mpr fun τ _ => enorm_lt_top
  have hintInt : ∫ p, F p ∂jumpPointMeasure xE =
      ∑' τ : {τ : ℝ≥0 // 0 < τ ∧ pathJump xE τ ≠ 0}, F (z τ) := by
    rw [jumpPointMeasure, integral_sum_measure hint]
    exact tsum_congr fun τ => integral_dirac F (z τ)
  rw [hintInt]
  let Ψ : ℝ≥0 → ℝ := fun s => if s ≤ t then largeJumpCutoff (pathJump x s) else 0
  have hFz : ∀ τ : {τ : ℝ≥0 // 0 < τ ∧ pathJump xE τ ≠ 0}, F (z τ) = Ψ (τ : ℝ≥0) := by
    intro τ
    by_cases hle : (τ : ℝ≥0) ≤ t
    · have hmemA : z τ ∈ A := ⟨⟨τ.2.1, hle⟩, trivial⟩
      have hzc : (z τ).2.val 0 = pathJump x (τ : ℝ≥0) := by
        change (pathJump xE (τ : ℝ≥0)) 0 = pathJump x (τ : ℝ≥0)
        rw [hxEeq, toEuclideanOne_apply]
      change A.indicator (fun p => largeJumpCutoff (p.2.val 0)) (z τ) = Ψ (τ : ℝ≥0)
      rw [Set.indicator_of_mem hmemA, hzc]
      simp [Ψ, hle]
    · have hnotA : z τ ∉ A := fun hmem => hle hmem.1.2
      change A.indicator (fun p => largeJumpCutoff (p.2.val 0)) (z τ) = Ψ (τ : ℝ≥0)
      simp [Ψ, Set.indicator, hnotA, hle]
  simp_rw [hFz]
  -- identify the subtype with the jumps of `x` and compare with the tsum over `Iic t`
  let B : Set ℝ≥0 := {s : ℝ≥0 | 0 < s ∧ pathJump x s ≠ 0}
  have hBsum : ∑' τ : {τ : ℝ≥0 // 0 < τ ∧ pathJump xE τ ≠ 0}, Ψ (τ : ℝ≥0) =
      ∑' s : B, Ψ (s : ℝ≥0) := by
    let eAB : {τ : ℝ≥0 // 0 < τ ∧ pathJump xE τ ≠ 0} ≃ B :=
      { toFun := fun τ => ⟨τ.1, τ.2.1, fun h => τ.2.2 (by rw [hxEeq, h, toEuclideanOne_zero])⟩
        invFun := fun s => ⟨s.1, s.2.1, fun h => s.2.2 (by
          have h' : (pathJump xE (s : ℝ≥0)) 0 = 0 := congrArg (fun v : E => v 0) h
          rw [hxEeq, toEuclideanOne_apply] at h'
          exact h')⟩
        left_inv := fun τ => by rfl
        right_inv := fun s => by rfl }
    exact eAB.tsum_eq (fun s : B => Ψ (s : ℝ≥0))
  rw [hBsum]
  rw [tsum_subtype (Set.Iic t) (fun s => largeJumpCutoff (pathJump x s))]
  rw [tsum_subtype B Ψ]
  have hind : ∀ s : ℝ≥0, B.indicator Ψ s = (Set.Iic t).indicator (fun s => largeJumpCutoff (pathJump x s)) s := by
    intro s
    by_cases hsB : s ∈ B
    · by_cases hst : s ≤ t <;> simp [Ψ, Set.indicator, hsB, hst]
    · have hnotB : s ∉ B := hsB
      have hzero : (Set.Iic t).indicator (fun s => largeJumpCutoff (pathJump x s)) s = 0 := by
        by_cases hst : s ≤ t
        · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hst)]
          have hcase : s = 0 ∨ pathJump x s = 0 := by
            by_contra h
            push Not at h
            exact hnotB ⟨pos_iff_ne_zero.mpr h.1, h.2⟩
          rcases hcase with rfl | hΔ
          · rw [Kallenberg.Internal.Compensator.pathJump_zero]
            exact largeJumpCutoff_eq_zero_of_abs_le_one (by norm_num)
          · rw [hΔ]
            exact largeJumpCutoff_eq_zero_of_abs_le_one (by norm_num)
        · simp [Set.indicator, hst]
      rw [hzero]
      simp [Set.indicator, hnotB]
  exact tsum_congr fun s => hind s

end Kallenberg.Internal.LevyProcesses
