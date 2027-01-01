/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
public import Kallenberg.Internal.FunctionalConvergence.ExitControl
public import Kallenberg.Internal.FunctionalConvergence.WalkVersions
public import Kallenberg.Internal.FunctionalConvergence.WalkFinite
public import Kallenberg.Internal.FunctionalConvergence.GridPhase
public import Kallenberg.Internal.FunctionalConvergence.WeakPaths
public import Kallenberg.Internal.FunctionalConvergence.WeakTests
public import Kallenberg.Internal.FunctionalConvergence.WalkBlocks
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Measure.Map

/-! # Auxiliary results: Equivalence of marginal and path convergence

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

namespace WalkConvergence

/-- If random variables `X n` converge in distribution to the constant zero law, then for
every positive threshold `ε`, the probability that their distance to zero is at least `ε` tends
to zero. -/
lemma tendsto_measure_edist_zero_of_tendstoInDistribution_zero
    {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] [Zero E]
    {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {m' : MeasurableSpace Ω'} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, Ω n → E}
    (h : TendstoInDistribution X atTop (fun _ => (0 : E)) P P')
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ε ≤ edist (0 : E) (X n ω)}) atTop (𝓝 0) := by
  let μ : ℕ → ProbabilityMeasure E := fun n => ⟨(P n).map (X n), inferInstance⟩
  let ν : ProbabilityMeasure E := ⟨P'.map (fun _ : Ω' => (0 : E)), inferInstance⟩
  have hμν : Tendsto μ atTop (𝓝 ν) := h.tendsto
  let F : Set E := {x | ε ≤ edist (0 : E) x}
  have hFclosed : IsClosed F := by
    have hcont : Continuous (fun x : E => edist (0 : E) x) :=
      continuous_edist.comp (continuous_const.prodMk continuous_id)
    exact isClosed_le continuous_const hcont
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμν hFclosed
  have hmap : ∀ n, (μ n : Measure E) F =
      P n {ω | ε ≤ edist (0 : E) (X n ω)} := by
    intro n
    change ((P n).map (X n)) F = _
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hFclosed.measurableSet]
    rfl
  have hνF : (ν : Measure E) F = 0 := by
    change (P'.map (fun _ : Ω' => (0 : E))) F = 0
    rw [Measure.map_apply_of_aemeasurable measurable_const.aemeasurable hFclosed.measurableSet]
    have hpre : (fun _ : Ω' => (0 : E)) ⁻¹' F = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      change ¬ (ε ≤ edist (0 : E) (0 : E))
      rw [edist_self]
      exact not_le.mpr hε
    rw [hpre, measure_empty]
  have hlimsup_le : (atTop.limsup fun n => P n
      {ω | ε ≤ edist (0 : E) (X n ω)}) ≤ 0 := by
    rw [hνF] at hlim
    simpa only [F, hmap] using hlim
  rw [ENNReal.tendsto_nhds_zero]
  intro a ha
  have hlt : (atTop.limsup fun n => P n
      {ω | ε ≤ edist (0 : E) (X n ω)}) < a := hlimsup_le.trans_lt ha
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  exact hn.le

end WalkConvergence

section RandomWalks

variable {d : ℕ} {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'} {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ∀ n, ℕ → Ω n → EuclideanSpace ℝ (Fin d)}
  {r : ℕ → ℝ≥0} {X : ∀ n, Ω n → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))} {Z : Ω' → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))}

/-- For [kallenberg2021], Theorem 23.14 (Skorohod), let `Y n` be random walks in `ℝᵈ` started at `0`
and let `r n → ∞`. For each `n`, suppose the càdlàg process `X n` satisfies `X n t = Y n ⌊r n t⌋`
almost surely for all `t` together. Let `Z` be a Lévy process in `ℝᵈ` with càdlàg paths. Then
`X n 1 → Z 1` in distribution if and only if `X n → Z` in distribution for the Skorohod topology.
The numbers `r n` correspond to `m_n` in the book. It is not needed that they be integers. The
random walks and the limit may be defined on different probability spaces. The start at `0` is
needed, see
`Kallenberg.exists_isRandomWalkFrom_tendstoInDistribution_eval_one_not_tendstoInDistribution`. -/
theorem tendstoInDistribution_eval_one_iff_of_isRandomWalk (hY : ∀ n, IsRandomWalk (Y n) (P n)) (hr : Tendsto r atTop atTop)
    (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = Y n ⌊r n * t⌋₊ ω) (hZ : IsLevyProcess (fun t ω ↦ Z ω t) P') :
    TendstoInDistribution (fun n ω ↦ X n ω 1) atTop (fun ω ↦ Z ω 1) P P' ↔ TendstoInDistribution X atTop Z P P' := by
  constructor
  · intro heval
    let E := EuclideanSpace ℝ (Fin d)
    have hYfloor : TendstoInDistribution (fun n ω => Y n ⌊r n⌋₊ ω) atTop (fun ω => Z ω 1) P P' := by
      refine TendstoInDistribution.congr (Y := fun n ω => Y n ⌊r n⌋₊ ω) ?_ ?_ heval
      · intro n
        filter_upwards [hX n] with ω hω
        simpa using hω 1
      · exact Eventually.of_forall fun _ => rfl
    choose W V hWprops using fun n => WalkVersions.exists_measurable_version (hY n) (r n)
    have hWwalk : ∀ n, IsRandomWalk (W n) (P n) := fun n => (hWprops n).1
    have hWmeas : ∀ n k, Measurable (W n k) := fun n => (hWprops n).2.1
    have hWae : ∀ n, ∀ᵐ ω ∂P n, ∀ k, W n k ω = Y n k ω := fun n => (hWprops n).2.2.1
    have hVmeas : ∀ n, Measurable (V n) := fun n => (hWprops n).2.2.2.1
    have hVeq : ∀ n ω t, V n ω t = W n ⌊r n * t⌋₊ ω := fun n => (hWprops n).2.2.2.2
    have hXV : ∀ n, X n =ᵐ[P n] V n := by
      intro n
      filter_upwards [hX n, hWae n] with ω hXω hWω
      ext t
      rw [hXω t, hVeq n ω t, hWω ⌊r n * t⌋₊]
    have hWfloor : TendstoInDistribution (fun n ω => W n ⌊r n⌋₊ ω) atTop (fun ω => Z ω 1) P P' := by
      refine TendstoInDistribution.congr (Y := fun n ω => W n ⌊r n⌋₊ ω) ?_ ?_ hYfloor
      · intro n
        filter_upwards [hWae n] with ω hω
        exact (hω ⌊r n⌋₊).symm
      · exact Eventually.of_forall fun _ => rfl
    have hfdY : TendstoInFiniteDimDistribution (fun n t => Y n ⌊r n * t⌋₊) atTop
        (fun t ω => Z ω t) Set.univ P P' :=
      WalkFinite.tendstoInFiniteDimDistribution_grid hY hZ hr hYfloor
    have hfdV : TendstoInFiniteDimDistribution (fun n t ω => V n ω t) atTop
        (fun t ω => Z ω t) Set.univ P P' := by
      intro k times _
      refine TendstoInDistribution.congr ?_ ?_ (hfdY k times (fun j => Set.mem_univ (times j)))
      · intro n
        filter_upwards [hWae n] with ω hω
        funext j
        rw [hVeq n ω (times j), hω ⌊r n * times j⌋₊]
      · exact Eventually.of_forall fun _ => rfl
    have haldous : AldousCondition V P fun n =>
        {τ | IsStoppingTime (CadlagMap.inducedFiltration (V n) (hVmeas n))
            (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite} := by
      intro τ hτ _hbdd h hh0 hhT ε hε
      have hrR : Tendsto (fun n => (r n : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr hr
      have hinv : Tendsto (fun n => (1 : ℝ) / (r n : ℝ)) atTop (𝓝 0) := by
        simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hrR)
      have hratio1 : Tendsto (fun n => (⌊r n * h n⌋₊ : ℝ) / (r n : ℝ)) atTop (𝓝 0) := by
        simpa using WalkBlocks.tendsto_floor_mul_div (r := r) (u := h) hr hhT
      have hratio2 : Tendsto (fun n => ((⌊r n * h n⌋₊ + 1 : ℕ) : ℝ) / (r n : ℝ))
          atTop (𝓝 0) := by
        have hsum := hratio1.add hinv
        rw [add_zero] at hsum
        have heq : ∀ n, (⌊r n * h n⌋₊ : ℝ) / (r n : ℝ) + 1 / (r n : ℝ) =
            ((⌊r n * h n⌋₊ + 1 : ℕ) : ℝ) / (r n : ℝ) := by
          intro n
          push_cast
          rw [add_div]
        exact Tendsto.congr' (Eventually.of_forall heq) hsum
      have hk1 : TendstoInDistribution (fun n ω => W n ⌊r n * h n⌋₊ ω) atTop
          (fun ω => Z ω 0) P P' :=
        WalkBlocks.tendstoInDistribution_of_block_ratio (Y := W) hWwalk hZ hr hWfloor (fun n => ⌊r n * h n⌋₊) 0 hratio1
      have hk2 : TendstoInDistribution (fun n ω => W n (⌊r n * h n⌋₊ + 1) ω) atTop
          (fun ω => Z ω 0) P P' :=
        WalkBlocks.tendstoInDistribution_of_block_ratio (Y := W) hWwalk hZ hr hWfloor (fun n => ⌊r n * h n⌋₊ + 1) 0 hratio2
      have hk1zero : TendstoInDistribution (fun n ω => W n ⌊r n * h n⌋₊ ω) atTop
          (fun _ => (0 : E)) P P' :=
        TendstoInDistribution.congr (fun _ => Eventually.of_forall fun _ => rfl) hZ.zero hk1
      have hk2zero : TendstoInDistribution (fun n ω => W n (⌊r n * h n⌋₊ + 1) ω) atTop
          (fun _ => (0 : E)) P P' :=
        TendstoInDistribution.congr (fun _ => Eventually.of_forall fun _ => rfl) hZ.zero hk2
      have hterm1 : Tendsto (fun n => P n
          {ω | ε ≤ edist (0 : E) (W n ⌊r n * h n⌋₊ ω)}) atTop (𝓝 0) :=
        WalkConvergence.tendsto_measure_edist_zero_of_tendstoInDistribution_zero hk1zero hε
      have hterm2 : Tendsto (fun n => P n
          {ω | ε ≤ edist (0 : E) (W n (⌊r n * h n⌋₊ + 1) ω)}) atTop (𝓝 0) :=
        WalkConvergence.tendsto_measure_edist_zero_of_tendstoInDistribution_zero hk2zero hε
      have hsum : Tendsto (fun n => P n {ω | ε ≤ edist (0 : E) (W n ⌊r n * h n⌋₊ ω)} +
          P n {ω | ε ≤ edist (0 : E) (W n (⌊r n * h n⌋₊ + 1) ω)}) atTop (𝓝 (0 + 0)) :=
        hterm1.add hterm2
      rw [zero_add] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum ?_ ?_
      · intro n
        exact bot_le
      · intro n
        exact GridPhase.measure_edist_le_add_of_isStoppingTime (hWwalk n) (hVmeas n)
          (fun ω t => hVeq n ω t)
          (hτ n).1 (hτ n).2 (h n) ε
    have hmod : ∀ t : ℝ≥0, 0 < t → Tendsto (fun h =>
        limsup (fun n => ∫⁻ ω, min (modifiedModulus (V n ω) t h) 1 ∂P n) atTop)
        (𝓝[>] 0) (𝓝 0) := by
      intro t ht
      exact tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition (X := V) (P := P)
        hVmeas haldous ht
    have hlevy := WalkVersions.aemeasurable_and_ae_continuousAt_of_isLevyProcess hZ
    have hVlimit : TendstoInDistribution V atTop Z P P' := by
      refine (tendstoInDistribution_cadlagMap_iff (S := E) (Z := Z) (P := P) (P' := P')
        (X := V) (A := Set.univ) dense_univ ?_ ?_ hlevy.1).mpr ⟨hfdV, hmod⟩
      · intro t _
        exact hlevy.2 t
      · intro n
        exact (hVmeas n).aemeasurable
    exact TendstoInDistribution.congr (fun n => (hXV n).symm) (Eventually.of_forall fun _ => rfl) hVlimit
  · intro h
    have hlevy := WalkVersions.aemeasurable_and_ae_continuousAt_of_isLevyProcess hZ
    have hc : ∀ᵐ ω ∂P', ContinuousAt
        (fun x : CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d)) => x 1) (Z ω) := by
      filter_upwards [hlevy.2 1] with ω hω
      exact ContinuousLimits.eval hω
    have hmeas : Measurable (fun x : CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d)) => x 1) :=
      measurable_cadlagMap_eval 1
    simpa [Function.comp_def] using WeakTests.push h hmeas hc

/-- [kallenberg2021], Theorem 23.14, last assertion: if moreover the Lévy process `Z` is almost
surely continuous, then `X n 1 → Z 1` in distribution iff `X n → Z` in distribution for the locally
uniform topology. -/
theorem tendstoInDistribution_eval_one_iff_tendstoLocallyUniformlyInDistribution_of_isRandomWalk (hY : ∀ n, IsRandomWalk (Y n) (P n))
    (hr : Tendsto r atTop atTop) (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = Y n ⌊r n * t⌋₊ ω) (hZ : IsLevyProcess (fun t ω ↦ Z ω t) P')
    (hZc : ∀ᵐ ω ∂P', Continuous (Z ω)) :
    TendstoInDistribution (fun n ω ↦ X n ω 1) atTop (fun ω ↦ Z ω 1) P P' ↔ TendstoLocallyUniformlyInDistribution X atTop Z P P' := by
  exact (tendstoInDistribution_eval_one_iff_of_isRandomWalk hY hr hX hZ).trans
    (tendstoInDistribution_cadlagMap_iff_tendstoLocallyUniformlyInDistribution (X := X) (Z := Z) hZc)

end RandomWalks

end Kallenberg.Internal.FunctionalConvergence
