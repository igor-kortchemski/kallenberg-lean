/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Assembly
public import Kallenberg.Internal.InfinitelyDivisible.Remainder
-- `import all` for the private `integrableOn_norm_gt_of_continuous`, `measure_norm_gt_lt_top`, `tendsto_setIntegral_annulus`
import all Kallenberg.Internal.InfinitelyDivisible.Assembly
-- `import all` for the private `exists_uniform_tail_bound`
import all Kallenberg.Internal.InfinitelyDivisible.Remainder
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Kallenberg.Compensator.Definitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! # Auxiliary results: Weak limits outside continuity spheres

The restriction of a Lévy measure to the outside of a closed ball, as a finite measure, and its weak
convergence at radii whose sphere is not charged by the limit. Lemmas for the proofs of the
statements of `Kallenberg.LevyProcesses.ProcessCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace Kallenberg.Internal.LevyProcesses.TailLimits

variable {d : ℕ}

private lemma levy_norm_gt_lt_top (T : LevyTriple d) {r : ℝ} (hr : 0 < r) :
    T.levy {x | r < ‖x‖} < ∞ :=
  Internal.InfinitelyDivisible.measure_norm_gt_lt_top hr T.isLevyMeasure.lintegral_lt_top

/-- The restriction of the Lévy measure of `T` to `{x | r < ‖x‖}`, as a finite measure. -/
noncomputable def tail (T : LevyTriple d) (r : ℝ) (hr : 0 < r) :
    FiniteMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨T.levy.restrict {x | r < ‖x‖},
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact levy_norm_gt_lt_top T hr⟩⟩

/-- The measure underlying `tail T r hr` is the restriction of the Lévy measure. -/
theorem coe_tail (T : LevyTriple d) (r : ℝ) (hr : 0 < r) :
    (tail T r hr : Measure (EuclideanSpace ℝ (Fin d))) = T.levy.restrict {x | r < ‖x‖} :=
  rfl

/-- Every nonempty open interval of radii contains the radius of a sphere that the Lévy measure
does not charge. -/
theorem radius (T : LevyTriple d) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, T.levy {x | ‖x‖ = r} = 0 := by
  have : SigmaFinite T.levy := Internal.InfinitelyDivisible.isLevyMeasure_sigmaFinite T.isLevyMeasure
  have hcount : Set.Countable {r : ℝ | 0 < T.levy {x | ‖x‖ = r}} :=
    Measure.countable_meas_level_set_pos (μ := T.levy)
      (g := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) continuous_norm.measurable
  by_contra! hno
  have hIoo : (Set.Ioo a b).Countable := hcount.mono fun r hr ↦ pos_iff_ne_zero.mpr (hno r hr)
  rw [Cardinal.Real.Ioo_countable_iff] at hIoo
  exact absurd hab (not_lt.mpr hIoo)

/-- The integral of a bounded continuous function over `{r < ‖x‖}` differs from its integral over
the annulus `{r < ‖x‖ ≤ b}` by at most the bound times the mass of `{b < ‖x‖}`. -/
private lemma abs_setIntegral_sub_annulus_le (T : LevyTriple d) {r b : ℝ} (hr : 0 < r)
    (hrb : r ≤ b) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    |(∫ x in {x | r < ‖x‖}, g x ∂T.levy) - ∫ x in {x | r < ‖x‖ ∧ ‖x‖ ≤ b}, g x ∂T.levy| ≤
      ‖g‖ * T.levy.real {x | b < ‖x‖} := by
  have hunion : {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖} =
      {x | r < ‖x‖ ∧ ‖x‖ ≤ b} ∪ {x | b < ‖x‖} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hx
      rcases le_or_gt ‖x‖ b with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact h.1
      · exact hrb.trans_lt h
  have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖ ∧ ‖x‖ ≤ b} {x | b < ‖x‖} :=
    Set.disjoint_left.mpr fun x hx hx' ↦ not_lt.mpr hx.2 hx'
  have hint : IntegrableOn g {x | r < ‖x‖} T.levy :=
    Internal.InfinitelyDivisible.integrableOn_norm_gt_of_continuous hr T.isLevyMeasure.lintegral_lt_top
      g.continuous (M := ‖g‖) fun x _ ↦ g.norm_coe_le_norm x
  have hsplit : ∫ x in {x | r < ‖x‖}, g x ∂T.levy =
      (∫ x in {x | r < ‖x‖ ∧ ‖x‖ ≤ b}, g x ∂T.levy) + ∫ x in {x | b < ‖x‖}, g x ∂T.levy := by
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj ((measurableSet_lt measurable_const measurable_norm))
      (hint.mono_set fun x hx ↦ hx.1) (hint.mono_set fun x hx ↦ hrb.trans_lt hx)
  rw [hsplit, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (levy_norm_gt_lt_top T (hr.trans_le hrb))
    fun x _ ↦ g.norm_coe_le_norm x

/-- If the truncated covariances at radius `r` converge and the Lévy measures converge away from the
origin, then the restrictions of the Lévy measures to `{x | r < ‖x‖}` converge weakly, provided that
the limit does not charge the sphere of radius `r`. -/
theorem tail_tendsto {S : ℕ → LevyTriple d} {T : LevyTriple d} {r : ℝ} (hr : 0 < r)
    (hs : T.levy {x | ‖x‖ = r} = 0)
    (hc : Tendsto (fun n ↦ (S n).truncCov r) atTop (𝓝 (T.truncCov r)))
    (hp : TendstoPunctured (fun n ↦ (S n).levy) atTop T.levy) :
    Tendsto (fun n ↦ tail (S n) r hr) atTop (𝓝 (tail T r hr)) := by
  obtain ⟨C, hC⟩ := Internal.InfinitelyDivisible.exists_lintegral_min_le_of_tendsto T.isLevyMeasure hr hc hp
  refine FiniteMeasure.tendsto_of_forall_integral_tendsto fun g ↦ ?_
  simp only [coe_tail]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hg : 0 ≤ ‖g‖ := norm_nonneg g
  set δ : ℝ := ε / (4 * (‖g‖ + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  have hgδ : ‖g‖ * δ ≤ ε / 4 := by
    have h : (‖g‖ + 1) * δ = ε / 4 := by
      rw [hδ_def]
      field_simp
    nlinarith
  obtain ⟨R, hR, hRT, hRS⟩ := Internal.InfinitelyDivisible.exists_uniform_tail_bound
    (fun n ↦ (S n).isLevyMeasure) T.isLevyMeasure hp hδ
  obtain ⟨b, hb, hsb⟩ := radius T (lt_add_one (max R r))
  have hRb : R < b := (le_max_left R r).trans_lt hb.1
  have hrb : r < b := (le_max_right R r).trans_lt hb.1
  have herr : ∀ U : LevyTriple d, U.levy.real {x | R < ‖x‖} ≤ δ →
      |(∫ x in {x | r < ‖x‖}, g x ∂U.levy) - ∫ x in {x | r < ‖x‖ ∧ ‖x‖ ≤ b}, g x ∂U.levy| ≤
        ε / 4 := by
    intro U hU
    have hmono : U.levy.real {x | b < ‖x‖} ≤ U.levy.real {x | R < ‖x‖} :=
      measureReal_mono (fun x hx ↦ hRb.trans hx) (levy_norm_gt_lt_top U hR).ne
    exact (abs_setIntegral_sub_annulus_le U hr hrb.le g).trans
      ((mul_le_mul_of_nonneg_left (hmono.trans hU) hg).trans hgδ)
  have hann := Internal.InfinitelyDivisible.tendsto_setIntegral_annulus T.isLevyMeasure hC hp hr hs hsb
    g.continuous (M := ‖g‖) fun x _ ↦ g.norm_coe_le_norm x
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hann (ε / 4) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := abs_le.mp (herr (S n) (hRS n))
  have h2 := abs_le.mp (herr T hRT)
  have h3 := hN n hn
  rw [Real.dist_eq, abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Kallenberg.Internal.LevyProcesses.TailLimits
