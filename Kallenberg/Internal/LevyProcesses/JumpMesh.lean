/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.Definitions
public import Kallenberg.Compensator.Definitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.FunctionalConvergence.VectorWalkBrownianApproximation
-- `import all` for the private `isRightContinuous_natFloor_mul`
import all Kallenberg.Internal.FunctionalConvergence.VectorWalkBrownianApproximation
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.PathBounds
public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # Auxiliary results: Short intervals, largest jump and sampled walks

The oscillation of a path on short intervals and its largest jump, the approximation of processes
with small jumps by their values on a fine grid, and the random walk of the values of a Lévy process
on a grid.

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ProcessCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses.JumpMesh

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Near each time, a right-continuous path with left limits is close to its left limit before that
time and to its value from that time on. -/
private lemma exists_isOpen_dist_lt {d : ℕ} {x : ℝ≥0 → (EuclideanSpace ℝ (Fin d))} (hc : IsCadlag x)
    (a : ℝ≥0) {η : ℝ} (hη : 0 < η) : ∃ V : Set ℝ≥0, IsOpen V ∧ a ∈ V ∧ ∀ s ∈ V,
      (s < a → dist (x s) (Function.leftLim x a) < η) ∧ (a ≤ s → dist (x s) (x a) < η) := by
  have h1 : ∀ᶠ s in 𝓝 a, s < a → dist (x s) (Function.leftLim x a) < η :=
    eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 (hc.tendsto_nhdsLT_leftLim a) η hη)
  have h2 : ∀ᶠ s in 𝓝 a, a ≤ s → dist (x s) (x a) < η :=
    eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 (tendsto_nhdsGE_of_isCadlag hc a) η hη)
  obtain ⟨V, hV, hVo, haV⟩ := eventually_nhds_iff.1 (h1.and h2)
  exact ⟨V, hVo, haV, hV⟩

/-- The jumps of a path up to time `t` are at most `b` if and only if, for every `ε > b`, the
oscillation of the path on short intervals of `[0, t]` is less than `ε`. -/
theorem osc {d : ℕ} {x : ℝ≥0 → (EuclideanSpace ℝ (Fin d))} (hc : IsCadlag x) {t : ℝ≥0} {b : ℝ} :
    (∀ s ≤ t, ‖pathJump x s‖ ≤ b) ↔
      ∀ ε > b, ∃ δ > 0, ∀ s ≤ t, ∀ u ≤ t, dist s u < δ → ‖x s - x u‖ < ε := by
  constructor
  · intro h ε hε
    have hb : 0 ≤ b := (norm_nonneg _).trans (h 0 zero_le)
    have hη : 0 < (ε - b) / 3 := by linarith
    choose V hVo haV hV using fun a ↦ exists_isOpen_dist_lt hc a hη
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := Set.Icc 0 t)
      (c := fun a : Set.Icc 0 t ↦ V a) isCompact_Icc (fun a ↦ hVo a)
      (fun a ha ↦ Set.mem_iUnion.2 ⟨⟨a, ha⟩, haV a⟩)
    refine ⟨δ, hδ, fun s hs u hu hsu ↦ ?_⟩
    obtain ⟨⟨a, ha⟩, hsub⟩ := hball s ⟨zero_le, hs⟩
    have hs' := hV a s (hsub (Metric.mem_ball_self hδ))
    have hu' := hV a u (hsub (Metric.mem_ball'.2 hsu))
    have hj : dist (x a) (Function.leftLim x a) ≤ b := by
      rw [dist_eq_norm]
      exact h a ha.2
    rw [← dist_eq_norm]
    rcases lt_or_ge s a with hsa | hsa <;> rcases lt_or_ge u a with hua | hua
    · linarith [dist_triangle_right (x s) (x u) (Function.leftLim x a), hs'.1 hsa, hu'.1 hua]
    · linarith [dist_triangle_right (x s) (x u) (x a), dist_triangle_right (x s) (x a) (Function.leftLim x a),
        hs'.1 hsa, hu'.2 hua]
    · linarith [dist_triangle_right (x s) (x u) (x a), dist_triangle_right (x u) (x a) (Function.leftLim x a),
        hs'.2 hsa, hu'.1 hua]
    · linarith [dist_triangle_right (x s) (x u) (x a), hs'.2 hsa, hu'.2 hua]
  · intro h s hs
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hosc⟩ := h ε hε
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [pathJump_zero_eq, norm_zero]
      have h0 := hosc 0 zero_le 0 zero_le (by rwa [dist_self])
      rw [sub_self, norm_zero] at h0
      exact h0.le
    · have := nhdsLT_neBot_of_pos (pos_iff_ne_zero.2 hs0)
      refine le_of_tendsto (tendsto_const_nhds.sub (hc.tendsto_nhdsLT_leftLim s)).norm ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ)] with u hu hus
      exact (hosc s hs u ((le_of_lt hu).trans hs) (Metric.mem_ball'.1 hus)).le

/-- The grid time just before `s` is at most `s`, at distance at most the mesh. -/
private lemma floor_div_le_and_dist_le {k : ℕ} (hk : 0 < k) (s : ℝ≥0) :
    (⌊k * s⌋₊ : ℝ≥0) / (k : ℝ≥0) ≤ s ∧ dist s ((⌊k * s⌋₊ : ℝ≥0) / (k : ℝ≥0)) ≤ 1 / (k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ((⌊k * s⌋₊ : ℕ) : ℝ) ≤ k * s := by exact_mod_cast Nat.floor_le (zero_le (a := k * s))
  have h2 : (k * s : ℝ) < (⌊k * s⌋₊ : ℕ) + 1 := by exact_mod_cast Nat.lt_floor_add_one (k * s)
  have h3 : (((⌊k * s⌋₊ : ℝ≥0) / (k : ℝ≥0) : ℝ≥0) : ℝ) = (⌊k * s⌋₊ : ℕ) / (k : ℝ) := by simp
  have h4 : ((⌊k * s⌋₊ : ℕ) : ℝ) / (k : ℝ) ≤ s := by
    rw [div_le_iff₀ hk']
    linarith
  refine ⟨by rw [← NNReal.coe_le_coe, h3]; exact h4, ?_⟩
  rw [NNReal.dist_eq, h3, abs_of_nonneg (by linarith), sub_le_iff_le_add, ← add_div, le_div_iff₀ hk']
  linarith

/-- If the jumps of a path are at most `b`, then on a fine grid the uniform error on `[0, t]` of the
sampled path is less than any level above `b`. -/
private lemma eventually_iSup_lt {d : ℕ} {x : ℝ≥0 → (EuclideanSpace ℝ (Fin d))} (hc : IsCadlag x) {b : ℝ}
    (hb : ∀ s, ‖pathJump x s‖ ≤ b) (t : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, ⨆ s ≤ t, ‖x s - x ((⌊k * s⌋₊ : ℝ≥0) / (k : ℝ≥0))‖ₑ < ENNReal.ofReal (b + a) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  obtain ⟨δ, hδ, hosc⟩ := (osc hc (t := t)).1 (fun s _ ↦ hb s) (b + a / 2) (by linarith)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const hδ,
    eventually_gt_atTop 0] with k hkδ hk
  refine lt_of_le_of_lt (iSup₂_le fun s hs ↦ ?_)
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (show b + a / 2 < b + a by linarith))
  obtain ⟨h1, h2⟩ := floor_div_le_and_dist_le hk s
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hosc s hs _ (h1.trans hs) (h2.trans_lt hkδ)).le

/-- One process with jumps at most `b`: on a fine grid, the uniform error on `[0, t]` of the sampled
process exceeds `b + a` with small probability. -/
private lemma exists_measure_le {d : ℕ} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d))}
    (hm : ∀ t, Measurable (X t)) {b : ℝ}
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ X t ω) ∧ ∀ t, ‖pathJump (fun s ↦ X s ω) t‖ ≤ b)
    (t : ℝ≥0) {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∃ k > N, P {ω | ENNReal.ofReal (b + a) ≤
      runningSup (fun s ω ↦ X s ω - X ((⌊k * s⌋₊ : ℝ≥0) / (k : ℝ≥0)) ω) t ω} ≤ ENNReal.ofReal a := by
  let R (k : ℕ) : Ω → ℝ≥0∞ := runningSup (fun s ω ↦ X s ω - X ((⌊k * s⌋₊ : ℝ≥0) / (k : ℝ≥0)) ω) t
  have hR (k : ℕ) : AEMeasurable (R k) P := by
    refine PathBounds.sup (fun s ↦ (hm s).sub (hm _)) ?_ t
    filter_upwards [hc] with ω hω s
    exact (hω.1.isRightContinuous s).sub
      (Kallenberg.Internal.FunctionalConvergence.isRightContinuous_natFloor_mul k
        (fun j : ℕ ↦ X ((j : ℝ≥0) / (k : ℝ≥0)) ω) s)
  have hlim : Tendsto (fun k ↦ P {ω | ENNReal.ofReal (b + a) ≤ (hR k).mk (R k) ω}) atTop (𝓝 (P ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun k ↦ measurableSet_le measurable_const (hR k).measurable_mk) ?_
    filter_upwards [hc, ae_all_iff.2 fun k ↦ (hR k).ae_eq_mk] with ω hω hmk
    filter_upwards [eventually_iSup_lt hω.1 hω.2 t ha] with k hk
    refine iff_of_false (fun h ↦ ?_) (Set.notMem_empty ω)
    have h' : ENNReal.ofReal (b + a) ≤ (hR k).mk (R k) ω := h
    rw [← hmk k] at h'
    exact absurd h' (not_le.2 hk)
  rw [measure_empty] at hlim
  obtain ⟨k, hk, hkN⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim (ENNReal.ofReal a) (ENNReal.ofReal_pos.2 ha)).and
    (eventually_gt_atTop N)).exists
  refine ⟨k, hkN, le_trans (le_of_eq (measure_congr ?_)) hk⟩
  filter_upwards [(hR k).ae_eq_mk] with ω hω
  exact congrArg (fun y ↦ ENNReal.ofReal (b + a) ≤ y) hω

/-- Processes whose jumps are uniformly small are uniformly close in probability to their values on
suitable fine grids. -/
theorem mesh {d : ℕ} [IsProbabilityMeasure P] {U : ℕ → ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d))}
    (hm : ∀ n t, Measurable (U n t)) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hc : ∀ n, ∀ᵐ ω ∂P, IsCadlag (fun t ↦ U n t ω) ∧ ∀ t, ‖pathJump (fun s ↦ U n s ω) t‖ ≤ r n) :
    ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧ Tendsto m atTop atTop ∧
      PathBounds.Near P U (fun n t ↦ U n ((⌊m n * t⌋₊ : ℝ≥0) / (m n : ℝ≥0))) := by
  choose m hmn hP using fun n : ℕ ↦
    exists_measure_le (hm n) (hc n) (n : ℝ≥0) (Nat.one_div_pos_of_nat (α := ℝ) (n := n)) n
  refine ⟨m, fun n ↦ (Nat.zero_le n).trans_lt (hmn n),
    tendsto_atTop_mono (fun n ↦ (hmn n).le) tendsto_id, fun t ↦ ?_⟩
  rw [Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff]
  intro ε hε
  have ha : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ha
  have hra : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (r n + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hr.add ha)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha' (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hra ε hε,
    (tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop t] with n hn ht
  refine (measure_mono fun ω hω ↦ ?_).trans (hP n)
  exact hn.trans (le_trans hω (biSup_mono fun s hs ↦ hs.trans ht))

/-- The values of a Lévy process at the multiples of `1 / m` form a random walk. -/
theorem walk {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] {X : ℝ≥0 → Ω → F}
    (h : IsLevyProcess X P) (m : ℕ) : IsRandomWalk (fun k ↦ X ((k : ℝ≥0) / m)) P where
  zero_ae := by simpa using h.zero
  iIndepFun_step := h.hasIndepIncrements.nat (t := fun k : ℕ ↦ (k : ℝ≥0) / m)
    fun i j hij ↦ by dsimp only; gcongr
  identDistrib_step n := by
    simpa [add_div] using h.hasStationaryIncrements ((n : ℝ≥0) / m) 0 (1 / m)

end Kallenberg.Internal.LevyProcesses.JumpMesh
