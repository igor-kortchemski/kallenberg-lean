/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DirectingPairs
public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
-- `import all` for the private `bddAbove_abs_range_cadlagMap`
import all Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
public import Kallenberg.Internal.StochasticIntegrators.ExchangeableSemimartingales
-- `import all` for the private `measure_lt_abs_le_of_tendsto_ae`
import all Kallenberg.Internal.StochasticIntegrators.ExchangeableSemimartingales
import Kallenberg.Exchangeability.GaussianDrivers
import Kallenberg.Internal.Exchangeability.BridgeDyadic
import Kallenberg.Internal.Exchangeability.BridgePaths
import Kallenberg.Internal.Exchangeability.BridgeJumpCharacteristics
import Kallenberg.Internal.Exchangeability.BridgeJumpCoefficients
import Kallenberg.Internal.Exchangeability.DyadicIncrementTightness
import Kallenberg.LimitTheorems.Convergence
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Auxiliary results: Tight directing pairs from path convergence

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ExchangeableLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability.PairTightness

/-! ### Continuity of the endpoint and of the uniform norm for the Skorohod topology -/

/-- Evaluation at `1` is continuous for the Skorohod topology on the càdlàg paths on `[0, 1]`. -/
private theorem continuous_eval_one_skorohod :
    Continuous fun x : CadlagMap I ℝ => x 1 := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt]
  obtain ⟨φ, hφ, hx⟩ :=
    (tendsto_cadlagMap_iff_exists_orderIso (x := id) (l := 𝓝 y) (y := y)).1 tendsto_id
  have hx' : TendstoUniformly (fun (x : CadlagMap I ℝ) (t : I) => x (φ x t)) y (𝓝 y) :=
    (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace).1 hx
  have hlim : Tendsto (fun x : CadlagMap I ℝ => x (φ x 1)) (𝓝 y) (𝓝 (y 1)) :=
    hx'.tendsto_at 1
  have h1 : ∀ x : CadlagMap I ℝ, φ x 1 = 1 := fun x => OrderIso.map_top (φ x)
  refine hlim.congr fun x => ?_
  rw [h1 x]

/-- The uniform norm `x ↦ sup_t |x t|` is continuous for the Skorohod topology on the càdlàg paths
on `[0, 1]`. -/
private theorem continuous_iSup_abs_skorohod :
    Continuous fun x : CadlagMap I ℝ => ⨆ t : I, |x t| := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt]
  obtain ⟨φ, hφ, hx⟩ :=
    (tendsto_cadlagMap_iff_exists_orderIso (x := id) (l := 𝓝 y) (y := y)).1 tendsto_id
  have hx' : TendstoUniformly (fun (x : CadlagMap I ℝ) (t : I) => x (φ x t)) y (𝓝 y) :=
    (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace).1 hx
  have hbdd_e : ∀ (x : CadlagMap I ℝ), BddAbove (Set.range fun t : I => |x (φ x t)|) := by
    intro x
    have hcomp : (fun t : I => |x (φ x t)|) = (fun u : I => |x u|) ∘ (φ x) := rfl
    have hEq : Set.range (fun t : I => |x (φ x t)|) = Set.range fun t : I => |x t| := by
      rw [hcomp, Set.range_comp, (φ x).surjective.range_eq, Set.image_univ]
    rw [hEq]
    exact Kallenberg.Internal.FunctionalConvergence.bddAbove_abs_range_cadlagMap x
  have hEq : ∀ x : CadlagMap I ℝ, (⨆ t : I, |x t|) = ⨆ t : I, |x (φ x t)| := by
    intro x
    apply le_antisymm
    · refine ciSup_le fun t => ?_
      have hle := le_ciSup (hbdd_e x) ((φ x).symm t)
      simpa using hle
    · refine ciSup_le fun t => ?_
      exact le_ciSup (Kallenberg.Internal.FunctionalConvergence.bddAbove_abs_range_cadlagMap x) (φ x t)
  have hlim : Tendsto (fun x : CadlagMap I ℝ => ⨆ t : I, |x (φ x t)|) (𝓝 y) (𝓝 (⨆ t : I, |y t|)) := by
    rw [Metric.tendstoUniformly_iff] at hx'
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hx' (ε / 2) (half_pos hε)] with x hxε
    have hbdd_x : BddAbove (Set.range fun t : I => |x (φ x t)|) := hbdd_e x
    have hbdd_y : BddAbove (Set.range fun t : I => |y t|) := Kallenberg.Internal.FunctionalConvergence.bddAbove_abs_range_cadlagMap y
    have hle1 : (⨆ t : I, |x (φ x t)|) ≤ (⨆ t : I, |y t|) + ε / 2 := by
      refine ciSup_le fun t => ?_
      have h1 : |x (φ x t)| ≤ |y t| + ε / 2 := by
        have hdist : |x (φ x t) - y t| < ε / 2 := by
          rw [abs_sub_comm]
          simpa [Real.dist_eq] using hxε t
        calc |x (φ x t)| = |(x (φ x t) - y t) + y t| := by rw [sub_add_cancel]
          _ ≤ |x (φ x t) - y t| + |y t| := abs_add_le _ _
          _ ≤ ε / 2 + |y t| := by linarith
          _ = |y t| + ε / 2 := by ring
      calc |x (φ x t)| ≤ |y t| + ε / 2 := h1
        _ ≤ (⨆ t : I, |y t|) + ε / 2 := by linarith [le_ciSup hbdd_y t]
    have hle2 : (⨆ t : I, |y t|) ≤ (⨆ t : I, |x (φ x t)|) + ε / 2 := by
      refine ciSup_le fun t => ?_
      have h1 : |y t| ≤ |x (φ x t)| + ε / 2 := by
        have hdist : |y t - x (φ x t)| < ε / 2 := by
          simpa [Real.dist_eq] using hxε t
        calc |y t| = |(y t - x (φ x t)) + x (φ x t)| := by rw [sub_add_cancel]
          _ ≤ |y t - x (φ x t)| + |x (φ x t)| := abs_add_le _ _
          _ ≤ ε / 2 + |x (φ x t)| := by linarith
          _ = |x (φ x t)| + ε / 2 := by ring
      calc |y t| ≤ |x (φ x t)| + ε / 2 := h1
        _ ≤ (⨆ t : I, |x (φ x t)|) + ε / 2 := by linarith [le_ciSup hbdd_x t]
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  exact hlim.congr fun x => (hEq x).symm

/-! ### The mass tail bound on a single probability space -/

/-- Identification of the total mass of `bridgeJumpMeasure σ β` with `σ² + ∑ β_j²` when `β` is
square summable. -/
private lemma toReal_bridgeJumpMeasure_univ_eq {σ : ℝ} {β : ℕ → ℝ} (hb : Summable fun j => β j ^ 2) :
    (bridgeJumpMeasure σ β Set.univ).toReal = σ ^ 2 + ∑' j, β j ^ 2 := by
  rw [(Kallenberg.bridgeJumpMeasure_singleton_and_univ σ β).2.2,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hb,
    ← ENNReal.ofReal_add (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (add_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _))]

/-- The total mass of `bridgeJumpMeasure σ β` is finite when `β` is square summable. -/
private lemma bridgeJumpMeasure_univ_ne_top {σ : ℝ} {β : ℕ → ℝ} (hb : Summable fun j => β j ^ 2) :
    bridgeJumpMeasure σ β Set.univ ≠ ⊤ := by
  rw [(Kallenberg.bridgeJumpMeasure_singleton_and_univ σ β).2.2,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hb]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

/-- The squared dyadic increments of a measurable version `Z₀` of a represented process converge
almost surely to `σ² + ∑ β_j²`. -/
private lemma ae_tendsto_sum_sq_dyadicIncrement_of_eq_mk
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z Z₀ : I → Ω → ℝ} {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {τ : ℕ → Ω → I}
    (hrep : IsBridgeJumpRepresentation Z α σ β B τ P) (hZ₀_eq : ∀ t, Z₀ t =ᵐ[P] Z t) :
    ∀ᵐ ω ∂P, Tendsto (fun N => ∑ j ∈ Finset.range (2 ^ N), dyadicIncrement (fun t => Z₀ t ω) N j ^ 2)
      atTop (𝓝 (σ ω ^ 2 + ∑' j, β j ω ^ 2)) := by
  have hdy : ∀ᵐ ω ∂P, ∀ N j : ℕ, Z₀ (dyadicTime N j) ω = Z (dyadicTime N j) ω :=
    ae_all_iff.2 fun N => ae_all_iff.2 fun j => hZ₀_eq (dyadicTime N j)
  filter_upwards [ae_tendsto_sum_sq_dyadicIncrement hrep, hdy] with ω hlim hdy
  refine hlim.congr fun N => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dyadicIncrement, hdy N (j + 1), hdy N j]

/-- On the event that the dyadic increments sum above `3 r`, the two endpoint tests of the dyadic
increment bound are bounded by `16 (sup |X|)²` when `X` is a version of `Z`. -/
private lemma rhs_event_subset_sup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → CadlagMap I ℝ} {Z : I → Ω → ℝ}
    (hver : IsVersion P (fun t ω => X ω t) Z) {r : ℝ} :
    {ω | r < ‖(2 : ℝ) • Z (dyadicTime 1 1) ω - Z 1 ω - Z 0 ω‖ ^ 2} ≤ᵐ[P]
      {ω | r < 16 * (⨆ t : I, |X ω t|) ^ 2} ∧
    {ω | r < ‖Z 1 ω - Z 0 ω‖ ^ 2} ≤ᵐ[P] {ω | r < 16 * (⨆ t : I, |X ω t|) ^ 2} := by
  have hver_pts : ∀ᵐ ω ∂P, Z (dyadicTime 1 1) ω = X ω (dyadicTime 1 1) ∧
      Z 1 ω = X ω 1 ∧ Z 0 ω = X ω 0 := by
    filter_upwards [hver (dyadicTime 1 1), hver 1, hver 0] with ω h1 h2 h3
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  constructor
  · filter_upwards [hver_pts] with ω hpts hω
    have hM_nonneg : 0 ≤ ⨆ t : I, |X ω t| := Real.iSup_nonneg fun t => abs_nonneg _
    have hbdd := Kallenberg.Internal.FunctionalConvergence.bddAbove_abs_range_cadlagMap (X ω)
    have hu := le_ciSup hbdd (dyadicTime 1 1)
    have h1 := le_ciSup hbdd (1 : I)
    have h0 := le_ciSup hbdd (0 : I)
    have hbound : |2 * Z (dyadicTime 1 1) ω - Z 1 ω - Z 0 ω| ≤ 4 * (⨆ t : I, |X ω t|) := by
      rw [hpts.1, hpts.2.1, hpts.2.2]
      have htri : |2 * X ω (dyadicTime 1 1) - X ω 1 - X ω 0| ≤
          |2 * X ω (dyadicTime 1 1)| + |X ω 1| + |X ω 0| := by
        calc |2 * X ω (dyadicTime 1 1) - X ω 1 - X ω 0|
            = |(2 * X ω (dyadicTime 1 1) - X ω 1) + (-X ω 0)| := by ring_nf
          _ ≤ |2 * X ω (dyadicTime 1 1) - X ω 1| + |-X ω 0| := abs_add_le _ _
          _ ≤ |2 * X ω (dyadicTime 1 1)| + |X ω 1| + |X ω 0| := by
            refine add_le_add (abs_sub _ _) ?_
            exact le_of_eq (abs_neg _)

      have h2u : |2 * X ω (dyadicTime 1 1)| ≤ 2 * (⨆ t : I, |X ω t|) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    have hω' : r < |2 * Z (dyadicTime 1 1) ω - Z 1 ω - Z 0 ω| ^ 2 := by
      simpa [Real.norm_eq_abs, two_smul] using hω
    have hsq : |2 * Z (dyadicTime 1 1) ω - Z 1 ω - Z 0 ω| ^ 2 ≤ (4 * (⨆ t : I, |X ω t|)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hbound 2
    have h16 : (4 * (⨆ t : I, |X ω t|)) ^ 2 = 16 * (⨆ t : I, |X ω t|) ^ 2 := by ring
    rw [h16] at hsq
    exact lt_of_lt_of_le hω' hsq
  · filter_upwards [hver_pts] with ω hpts hω
    have hM_nonneg : 0 ≤ ⨆ t : I, |X ω t| := Real.iSup_nonneg fun t => abs_nonneg _
    have hbdd := Kallenberg.Internal.FunctionalConvergence.bddAbove_abs_range_cadlagMap (X ω)
    have h1 := le_ciSup hbdd (1 : I)
    have h0 := le_ciSup hbdd (0 : I)
    have hbound : |Z 1 ω - Z 0 ω| ≤ 2 * (⨆ t : I, |X ω t|) := by
      rw [hpts.2.1, hpts.2.2]
      calc |X ω 1 - X ω 0| ≤ |X ω 1| + |X ω 0| := abs_sub _ _
        _ ≤ 2 * (⨆ t : I, |X ω t|) := by linarith
    have hω' : r < |Z 1 ω - Z 0 ω| ^ 2 := by
      simpa [Real.norm_eq_abs] using hω
    have hsq : |Z 1 ω - Z 0 ω| ^ 2 ≤ (2 * (⨆ t : I, |X ω t|)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hbound 2
    have h2M : (2 * (⨆ t : I, |X ω t|)) ^ 2 = 4 * (⨆ t : I, |X ω t|) ^ 2 := by ring
    rw [h2M] at hsq
    have h4 : 4 * (⨆ t : I, |X ω t|) ^ 2 ≤ 16 * (⨆ t : I, |X ω t|) ^ 2 := by
      nlinarith [sq_nonneg (⨆ t : I, |X ω t|)]
    exact lt_of_lt_of_le hω' (hsq.trans h4)

/-- Tail bound for the sum of the squared dyadic increments of a measurable version `Z₀` of a
represented process, uniform in the scale. -/
private lemma dyadic_sum_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → CadlagMap I ℝ} {Z Z₀ : I → Ω → ℝ} {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {τ : ℕ → Ω → I}
    (hrep : IsBridgeJumpRepresentation Z α σ β B τ P)
    (hver : IsVersion P (fun t ω => X ω t) Z)
    (hZ₀_eq : ∀ t, Z₀ t =ᵐ[P] Z t) {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    P {ω | 3 * r < |∑ j ∈ Finset.range (2 ^ N), dyadicIncrement (fun t => Z₀ t ω) N j ^ 2|} ≤
      22 * P {ω | r < 16 * (⨆ t : I, |X ω t|) ^ 2} := by
  have hExch : HasExchangeableIncrements Z P :=
    (isExchangeableProcess_of_isBridgeJumpRepresentation hrep).hasExchangeableIncrements
  have hmain := measure_sum_norm_sq_dyadic_increments_gt_le (X := Z) (P := P) hExch
    (n := N) (t := dyadicTime N) (fun j hj => coe_dyadicTime_of_le hj)
    (u := dyadicTime 1 1) (by rw [coe_dyadicTime_of_le (by norm_num)]; norm_num) (r := r) hr
  have hdy : ∀ᵐ ω ∂P, ∀ N j : ℕ, Z₀ (dyadicTime N j) ω = Z (dyadicTime N j) ω :=
    ae_all_iff.2 fun N => ae_all_iff.2 fun j => hZ₀_eq (dyadicTime N j)
  have hnonneg (ω : Ω) :
      0 ≤ ∑ j ∈ Finset.range (2 ^ N), dyadicIncrement (fun t => Z₀ t ω) N j ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hset_eq : {ω : Ω | 3 * r < |∑ j ∈ Finset.range (2 ^ N), dyadicIncrement (fun t => Z₀ t ω) N j ^ 2|} =ᵐ[P]
      {ω | 3 * r < ∑ j : Fin (2 ^ N), ‖Z (dyadicTime N (j + 1)) ω - Z (dyadicTime N j) ω‖ ^ 2} := by
    filter_upwards [hdy] with ω hdy
    have hsum_eq : ∑ j ∈ Finset.range (2 ^ N), dyadicIncrement (fun t => Z₀ t ω) N j ^ 2 =
        ∑ j : Fin (2 ^ N), ‖Z (dyadicTime N (j + 1)) ω - Z (dyadicTime N j) ω‖ ^ 2 := by
      rw [show ∑ j ∈ Finset.range (2 ^ N), dyadicIncrement (fun t => Z₀ t ω) N j ^ 2 =
          ∑ j ∈ Finset.range (2 ^ N), (Z (dyadicTime N (j + 1)) ω - Z (dyadicTime N j) ω) ^ 2 from ?_]
      · rw [Fin.sum_univ_eq_sum_range (fun j =>
          ‖Z (dyadicTime N (j + 1)) ω - Z (dyadicTime N j) ω‖ ^ 2)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [dyadicIncrement, hdy N (j + 1), hdy N j]
    rw [hsum_eq, abs_of_nonneg (hsum_eq ▸ hnonneg ω)]
  have hle1 : P {ω | 3 * r < |∑ j ∈ Finset.range (2 ^ N), dyadicIncrement (fun t => Z₀ t ω) N j ^ 2|} ≤
      21 * P {ω | r < ‖(2 : ℝ) • Z (dyadicTime 1 1) ω - Z 1 ω - Z 0 ω‖ ^ 2} +
        P {ω | r < ‖Z 1 ω - Z 0 ω‖ ^ 2} := by
    rw [measure_congr hset_eq]
    exact hmain
  have ⟨hE1, hE2⟩ := rhs_event_subset_sup (X := X) (Z := Z) (P := P) hver (r := r)
  calc
    P {ω | 3 * r < |∑ j ∈ Finset.range (2 ^ N), dyadicIncrement (fun t => Z₀ t ω) N j ^ 2|}
        ≤ 21 * P {ω | r < ‖(2 : ℝ) • Z (dyadicTime 1 1) ω - Z 1 ω - Z 0 ω‖ ^ 2} +
            P {ω | r < ‖Z 1 ω - Z 0 ω‖ ^ 2} := hle1
    _ ≤ 21 * P {ω | r < 16 * (⨆ t : I, |X ω t|) ^ 2} +
          P {ω | r < 16 * (⨆ t : I, |X ω t|) ^ 2} := by
        exact add_le_add (mul_le_mul_right (measure_mono_ae hE1) 21) (measure_mono_ae hE2)
    _ = 22 * P {ω | r < 16 * (⨆ t : I, |X ω t|) ^ 2} := by ring

/-- A generic form of the argument that bounds the measure of a set by a uniform tail bound along a
sequence converging almost surely. -/
private lemma measure_le_of_tendsto_ae_and_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} {Ylim : Ω → ℝ} (hY_meas : ∀ N, Measurable (Y N))
    (hYlim_meas : Measurable Ylim)
    (hY_ae : ∀ᵐ ω ∂P, Tendsto (fun N => Y N ω) atTop (𝓝 (Ylim ω)))
    {B : ℝ≥0∞} {r : ℝ} (hbound : ∀ N, P {ω | 3 * r < |Y N ω|} ≤ B)
    {S : Set Ω} (hset : {ω | 3 * r < |Ylim ω|} =ᵐ[P] S) :
    P S ≤ B := by
  have hmain := Kallenberg.Internal.StochasticIntegrators.measure_lt_abs_le_of_tendsto_ae (P := P)
    hY_meas hYlim_meas hY_ae (B := B) (threshold := 3 * r) (Eventually.of_forall hbound)
  rwa [measure_congr hset] at hmain

/-- The squared dyadic increments of a measurable version `Z₀` of a represented process converge
almost surely to the total mass of `bridgeJumpMeasure σ β`. -/
private lemma ae_tendsto_sum_sq_dyadicIncrement_toReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z Z₀ : I → Ω → ℝ} {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {τ : ℕ → Ω → I}
    (hrep : IsBridgeJumpRepresentation Z α σ β B τ P) (hZ₀_eq : ∀ t, Z₀ t =ᵐ[P] Z t) :
    ∀ᵐ ω ∂P, Tendsto (fun N => ∑ j ∈ Finset.range (2 ^ N), dyadicIncrement (fun t => Z₀ t ω) N j ^ 2)
      atTop (𝓝 ((bridgeJumpMeasure (σ ω) (fun j => β j ω) Set.univ).toReal)) := by
  filter_upwards [hrep.ae_summable, ae_tendsto_sum_sq_dyadicIncrement_of_eq_mk hrep hZ₀_eq] with ω hsum hlim
  rw [toReal_bridgeJumpMeasure_univ_eq hsum]
  exact hlim

/-- Measurability of the sum of the squared dyadic increments of a measurable path family. -/
private lemma measurable_sum_dyadicIncrement {Ω : Type*} [MeasurableSpace Ω] {Z₀ : I → Ω → ℝ}
    (hZ₀ : ∀ t, Measurable (Z₀ t)) (N : ℕ) :
    Measurable fun ω => ∑ j ∈ Finset.range (2 ^ N), dyadicIncrement (fun t => Z₀ t ω) N j ^ 2 := by
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((hZ₀ (dyadicTime N (j + 1))).sub (hZ₀ (dyadicTime N j))).pow_const 2

/-- Measurability of the total mass of `bridgeJumpMeasure σ β`. -/
private lemma measurable_toReal_bridgeJumpMeasure {Ω : Type*} [MeasurableSpace Ω]
    {σ : Ω → ℝ} {β : ℕ → Ω → ℝ} (hσ : Measurable σ) (hβ : ∀ j, Measurable (β j)) :
    Measurable fun ω => (bridgeJumpMeasure (σ ω) (fun j => β j ω) Set.univ).toReal := by
  have hEq : (fun ω => (bridgeJumpMeasure (σ ω) (fun j => β j ω) Set.univ).toReal) =
      fun ω => ENNReal.toReal (ENNReal.ofReal (σ ω ^ 2) + ∑' j, ENNReal.ofReal (β j ω ^ 2)) := by
    funext ω
    rw [(Kallenberg.bridgeJumpMeasure_singleton_and_univ (σ ω) (fun j => β j ω)).2.2]
  rw [hEq]
  have hmeas : Measurable fun ω => ENNReal.ofReal (σ ω ^ 2) + ∑' j, ENNReal.ofReal (β j ω ^ 2) :=
    (hσ.pow_const 2).ennreal_ofReal.add (Measurable.tsum fun j => (hβ j).pow_const 2 |>.ennreal_ofReal)
  exact hmeas.ennreal_toReal

/-- Step for [kallenberg2021], Theorem 27.12, on the space of a bridge-jump representation: the
total mass bound by the uniform norm. -/
private lemma mass_tail_le_of_representation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → CadlagMap I ℝ} {Z : I → Ω → ℝ} {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {τ : ℕ → Ω → I}
    (hrep : IsBridgeJumpRepresentation Z α σ β B τ P)
    (hver : IsVersion P (fun t ω => X ω t) Z) (u : ℝ≥0) :
    P {ω | (u : ℝ≥0∞) < bridgeJumpMeasure (σ ω) (fun j => β j ω) Set.univ} ≤
      22 * P {ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X ω t|) ^ 2} := by
  set Z₀ : I → Ω → ℝ := fun t => (aemeasurable_of_isBridgeJumpRepresentation hrep t).mk (Z t) with hZ₀_def
  have hZ₀_meas : ∀ t, Measurable (Z₀ t) := by
    intro t
    rw [hZ₀_def]
    exact (aemeasurable_of_isBridgeJumpRepresentation hrep t).measurable_mk
  have hZ₀_eq : ∀ t, Z₀ t =ᵐ[P] Z t := by
    intro t
    rw [hZ₀_def]
    exact (aemeasurable_of_isBridgeJumpRepresentation hrep t).ae_eq_mk.symm
  set Y : ℕ → Ω → ℝ := fun N ω =>
    ∑ j ∈ Finset.range (2 ^ N), dyadicIncrement (fun t => Z₀ t ω) N j ^ 2 with hY_def
  set Ylim : Ω → ℝ := fun ω => (bridgeJumpMeasure (σ ω) (fun j => β j ω) Set.univ).toReal with hYlim_def
  have hY_meas : ∀ N, Measurable (Y N) := by
    intro N
    rw [hY_def]
    exact measurable_sum_dyadicIncrement hZ₀_meas N
  have hYlim_meas : Measurable Ylim := by
    rw [hYlim_def]
    exact measurable_toReal_bridgeJumpMeasure hrep.measurable_diffusion hrep.measurable_jump
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun N => Y N ω) atTop (𝓝 (Ylim ω)) := by
    filter_upwards [ae_tendsto_sum_sq_dyadicIncrement_toReal hrep hZ₀_eq] with ω hω
    simpa only [hY_def, hYlim_def] using hω
  set r : ℝ := (u : ℝ) / 3 with hr_def
  have hr : 0 ≤ r := by
    rw [hr_def]
    positivity
  set S : Set Ω := {ω | r < 16 * (⨆ t : I, |X ω t|) ^ 2} with hS_def
  have hbound : ∀ N, P {ω | 3 * r < |Y N ω|} ≤ 22 * P S := by
    intro N
    rw [hS_def]
    exact dyadic_sum_tail_le hrep hver hZ₀_eq hr N
  have hmass_fin : ∀ᵐ ω ∂P, bridgeJumpMeasure (σ ω) (fun j => β j ω) Set.univ ≠ ⊤ := by
    filter_upwards [hrep.ae_summable] with ω hsum
    exact bridgeJumpMeasure_univ_ne_top hsum
  have hset : {ω : Ω | 3 * r < |Ylim ω|} =ᵐ[P]
      {ω | (u : ℝ≥0∞) < bridgeJumpMeasure (σ ω) (fun j => β j ω) Set.univ} := by
    filter_upwards [hmass_fin] with ω hfin
    have h1 : |Ylim ω| = Ylim ω := abs_of_nonneg ENNReal.toReal_nonneg
    rw [h1]
    have h3r : 3 * r = (u : ℝ) := by
      rw [hr_def]
      ring
    rw [h3r]
    have hto : (u : ℝ≥0∞).toReal = (u : ℝ) := by simp
    rw [hYlim_def, ← hto]
    exact propext (ENNReal.toReal_lt_toReal (a := (u : ℝ≥0∞)) ENNReal.coe_ne_top hfin)
  have hmain := measure_le_of_tendsto_ae_and_bound hY_meas hYlim_meas hY_ae
    (B := 22 * P S) (r := r) hbound hset
  have hS_eq : S = {ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X ω t|) ^ 2} := by
    rw [hS_def, hr_def]
  rwa [hS_eq] at hmain

/-! ### Changing representatives and the endpoint of a directed process -/

/-- An exchangeable process keeps its directing pair when the process and the pair are changed on
null sets. -/
private lemma isExchangeableProcessDirectedBy_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X X' : I → Ω → ℝ} {α α' : Ω → ℝ} {ν ν' : Ω → Measure ℝ}
    (h : IsExchangeableProcessDirectedBy X α ν P)
    (hX : ∀ t, X t =ᵐ[P] X' t) (hα : α =ᵐ[P] α') (hν : ν =ᵐ[P] ν') :
    IsExchangeableProcessDirectedBy X' α' ν' P := by
  obtain ⟨Ω', m', P', π, Z, α₁, σ, β, B, τ, hπ, hsurj, hrep, hver, hae⟩ :=
    h.exists_isBridgeJumpRepresentation
  refine ⟨fun t => (h.aemeasurable t).congr (hX t), h.aemeasurable_drift.congr hα,
    h.aemeasurable_measure.congr hν, Ω', m', P', π, Z, α₁, σ, β, B, τ, hπ, hsurj, hrep, ?_, ?_⟩
  · intro t
    filter_upwards [hver t, hπ.quasiMeasurePreserving.ae_eq_comp (hX t)] with ω h1 h2
    exact h2.symm.trans h1
  · filter_upwards [hae, hπ.quasiMeasurePreserving.ae_eq_comp hα,
      hπ.quasiMeasurePreserving.ae_eq_comp hν] with ω h1 h2 h3
    exact ⟨h2.symm.trans h1.1, h3.symm.trans h1.2⟩

/-- The value at time `1` of an exchangeable process directed by `(α, ν)` is almost surely its drift
`α`. -/
private lemma ae_eval_one_eq_drift_of_isExchangeableProcessDirectedBy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : I → Ω → ℝ} {α : Ω → ℝ} {ν : Ω → Measure ℝ}
    (h : IsExchangeableProcessDirectedBy X α ν P) :
    ∀ᵐ ω ∂P, X 1 ω = α ω := by
  obtain ⟨Ω', m', P', π, Z, α₁, σ, β, B, τ, hπ, _hsurj, hrep, hver, hpair⟩ :=
    h.exists_isBridgeJumpRepresentation
  let X₁ : Ω → ℝ := (h.aemeasurable 1).mk (X 1)
  let α₀ : Ω → ℝ := h.aemeasurable_drift.mk α
  have hX₁_eq : X 1 =ᵐ[P] X₁ := (h.aemeasurable 1).ae_eq_mk
  have hα_eq : α =ᵐ[P] α₀ := h.aemeasurable_drift.ae_eq_mk
  have hX₁_meas : Measurable X₁ := (h.aemeasurable 1).measurable_mk
  have hα_meas : Measurable α₀ := h.aemeasurable_drift.measurable_mk
  have hup : ∀ᵐ ω ∂P', X₁ (π ω) = α₀ (π ω) := by
    filter_upwards [hver 1, ae_eval_one_eq_of_isBridgeJumpRepresentation hrep, hpair,
      hπ.quasiMeasurePreserving.ae_eq_comp hX₁_eq,
      hπ.quasiMeasurePreserving.ae_eq_comp hα_eq] with
      ω hver1 heval hpairω hXπ hαπ
    simp only [Function.comp_apply] at hXπ hαπ
    rw [← hXπ, ← hαπ, hver1, heval, hpairω.1]
  have hP' : P' {ω : Ω' | X₁ (π ω) ≠ α₀ (π ω)} = 0 := by
    rw [ae_iff] at hup
    simpa using hup
  have hdown : P {ω : Ω | X₁ ω ≠ α₀ ω} = 0 := by
    have hmeas_set : MeasurableSet {ω : Ω | X₁ ω ≠ α₀ ω} :=
      (measurableSet_eq_fun hX₁_meas hα_meas).compl
    rw [← hπ.map_eq, Measure.map_apply hπ.measurable hmeas_set]
    exact hP'
  have hX₁α : X₁ =ᵐ[P] α₀ := by
    change ∀ᵐ ω ∂P, X₁ ω = α₀ ω
    rw [ae_iff]
    simpa using hdown
  filter_upwards [hX₁_eq, hX₁α, hα_eq] with ω h1 h2 h3
  rw [h1, h2, h3]

/-- Step for [kallenberg2021], Theorem 27.12: the total mass of the directing measure of an
exchangeable process exceeds `u` only with probability at most `22` times the probability that
`16 (sup |X|)²` exceeds `u / 3`. -/
private lemma mass_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → CadlagMap I ℝ} {α : Ω → ℝ} {ν : Ω → Measure ℝ}
    (hXm : Measurable X) (hνm : Measurable ν)
    (hX : IsExchangeableProcessDirectedBy (fun t ω ↦ X ω t) α ν P) (u : ℝ≥0) :
    P {ω | (u : ℝ≥0∞) < ν ω Set.univ} ≤
      22 * P {ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X ω t|) ^ 2} := by
  obtain ⟨Ω', m', P', π, Z, α', σ, β, B, τ, hπ, _hsurj, hrep, hver, hpair⟩ :=
    hX.exists_isBridgeJumpRepresentation
  have hP' : IsProbabilityMeasure P' := by
    constructor
    rw [← measure_univ (μ := P), ← hπ.map_eq, Measure.map_apply hπ.measurable MeasurableSet.univ]
    simp
  have hup := mass_tail_le_of_representation (P := P') hrep hver u
  have hsup_meas : Measurable fun x : CadlagMap I ℝ => ⨆ t : I, |x t| :=
    (Kallenberg.Internal.FunctionalConvergence.measurable_and_continuous_eval_one_and_iSup_abs).2.1
  have hset2 : {ω : Ω' | (u : ℝ≥0∞) < bridgeJumpMeasure (σ ω) (fun j => β j ω) Set.univ} =ᵐ[P']
      {ω | (u : ℝ≥0∞) < ν (π ω) Set.univ} := by
    filter_upwards [hpair] with ω hpairω
    rw [hpairω.2]
  have hP_push : P' {ω | (u : ℝ≥0∞) < ν (π ω) Set.univ} = P {ω | (u : ℝ≥0∞) < ν ω Set.univ} := by
    have hB : MeasurableSet {ω : Ω | (u : ℝ≥0∞) < ν ω Set.univ} :=
      measurableSet_lt measurable_const ((Measure.measurable_coe MeasurableSet.univ).comp hνm)
    conv_rhs => rw [← hπ.map_eq]
    rw [Measure.map_apply hπ.measurable hB]
    rfl
  have hP_push_S : P' {ω : Ω' | (u : ℝ) / 3 < 16 * (⨆ t : I, |X (π ω) t|) ^ 2} =
      P {ω : Ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X ω t|) ^ 2} := by
    have hB : MeasurableSet {ω : Ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X ω t|) ^ 2} :=
      measurableSet_lt measurable_const (measurable_const.mul ((hsup_meas.comp hXm).pow_const 2))
    conv_rhs => rw [← hπ.map_eq]
    rw [Measure.map_apply hπ.measurable hB]
    rfl
  calc
    P {ω | (u : ℝ≥0∞) < ν ω Set.univ}
        = P' {ω | (u : ℝ≥0∞) < ν (π ω) Set.univ} := hP_push.symm
    _ = P' {ω | (u : ℝ≥0∞) < bridgeJumpMeasure (σ ω) (fun j => β j ω) Set.univ} :=
      (measure_congr hset2).symm
    _ ≤ 22 * P' {ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X (π ω) t|) ^ 2} := hup
    _ = 22 * P {ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X ω t|) ^ 2} := by rw [hP_push_S]

/-! ### Tightness of the directing pairs -/

/-- Step for [kallenberg2021], Theorem 27.12: if the exchangeable processes `X n` on `[0, 1]`,
directed by the pairs `(α n, ν n)`, converge in distribution for the Skorohod topology to some
process `Z`, then the laws of the pairs `(α n, ν n)` are tight in `ℝ × 𝓜_ℝ`, where the space of
finite measures carries the weak topology. -/
theorem tight {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → CadlagMap I ℝ} {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → CadlagMap I ℝ} {α : ∀ n, Ω n → ℝ} {ν : ∀ n, Ω n → Measure ℝ}
    (hX : ∀ n, IsExchangeableProcessDirectedBy (fun t ω ↦ X n ω t) (α n) (ν n) (P n))
    (h : TendstoInDistribution X atTop Z P P') :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (fun w ↦ (α n w, (ν n w).finiteVersion))) := by
  let X₀ : ∀ n, Ω n → CadlagMap I ℝ := fun n => (h.forall_aemeasurable n).mk (X n)
  have hX₀_meas : ∀ n, Measurable (X₀ n) := fun n => (h.forall_aemeasurable n).measurable_mk
  have hX₀_eq : ∀ n, X n =ᵐ[P n] X₀ n := fun n => (h.forall_aemeasurable n).ae_eq_mk
  have hX₀_t : ∀ n (t : I), (fun ω => X n ω t) =ᵐ[P n] (fun ω => X₀ n ω t) := by
    intro n t
    filter_upwards [hX₀_eq n] with ω hω
    exact congrArg (fun x : CadlagMap I ℝ => x t) hω
  have hX₀ : ∀ n, IsExchangeableProcessDirectedBy (fun t ω => X₀ n ω t)
      ((hX n).aemeasurable_drift.mk (α n)) ((hX n).aemeasurable_measure.mk (ν n)) (P n) := by
    intro n
    exact isExchangeableProcessDirectedBy_congr (hX n) (hX₀_t n)
      (hX n).aemeasurable_drift.ae_eq_mk (hX n).aemeasurable_measure.ae_eq_mk
  have hmass_le : ∀ n (u : ℝ≥0),
      P n {ω | (u : ℝ≥0∞) < ν n ω Set.univ} ≤
        22 * P n {ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X₀ n ω t|) ^ 2} := by
    intro n u
    have hν_eq : P n {ω | (u : ℝ≥0∞) < ν n ω Set.univ} =
        P n {ω | (u : ℝ≥0∞) < ((hX n).aemeasurable_measure.mk (ν n)) ω Set.univ} := by
      refine measure_congr ?_
      filter_upwards [(hX n).aemeasurable_measure.ae_eq_mk] with ω hω
      simp only [hω]
    rw [hν_eq]
    exact mass_tail_le (hX₀_meas n) (hX n).aemeasurable_measure.measurable_mk (hX₀ n) u
  have h₀ : TendstoInDistribution X₀ atTop Z P P' := by
    exact h.congr hX₀_eq (Filter.EventuallyEq.rfl)
  let g : CadlagMap I ℝ → ℝ := fun x => 16 * (⨆ t : I, |x t|) ^ 2
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_iSup_abs_skorohod.pow 2)
  have hY_tendsto : TendstoInDistribution (fun n => g ∘ X₀ n) atTop (g ∘ Z) P P' :=
    h₀.continuous_comp hg_cont
  have hY_tight : IsTightMeasureSet (Set.range fun n => (P n).map (g ∘ X₀ n)) :=
    MeasureTheory.isTightMeasureSet_range_map_of_tendstoInDistribution hY_tendsto
  have hY_gt : Tendsto (fun R : ℝ => ⨆ n, P n {ω | R < 16 * (⨆ t : I, |X₀ n ω t|) ^ 2}) atTop (𝓝 0) := by
    have hnorm := tendsto_measure_norm_gt_of_isTightMeasureSet hY_tight
    refine hnorm.congr fun R => ?_
    simp only [iSup_range]
    refine iSup_congr fun n => ?_
    rw [Measure.map_apply (hg_cont.measurable.comp (hX₀_meas n))
      (measurableSet_lt measurable_const measurable_norm)]
    congr 1
    ext ω
    simp [Function.comp_apply, g, Real.norm_eq_abs]
  have hdiv : Tendsto (fun u : ℝ≥0 => (u : ℝ) / 3) atTop atTop := by
    have hcoe : Tendsto (fun u : ℝ≥0 => (u : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.2 tendsto_id
    exact hcoe.atTop_div_const (by norm_num)
  have hY_div : Tendsto (fun u : ℝ≥0 =>
      ⨆ n, P n {ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X₀ n ω t|) ^ 2}) atTop (𝓝 0) :=
    hY_gt.comp hdiv
  have h_uniform : Tendsto (fun u : ℝ≥0 => ⨆ n,
      P n {ω | (u : ℝ≥0∞) < ν n ω Set.univ}) atTop (𝓝 0) := by
    have hzero : Tendsto (fun u : ℝ≥0 =>
        22 * ⨆ n, P n {ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X₀ n ω t|) ^ 2}) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := 22) hY_div (Or.inr (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun u => zero_le) fun u => ?_
    refine iSup_le fun n => ?_
    calc P n {ω | (u : ℝ≥0∞) < ν n ω Set.univ}
        ≤ 22 * P n {ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X₀ n ω t|) ^ 2} := hmass_le n u
      _ ≤ 22 * ⨆ n, P n {ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X₀ n ω t|) ^ 2} :=
          mul_le_mul_right (le_iSup (fun n => P n {ω | (u : ℝ) / 3 < 16 * (⨆ t : I, |X₀ n ω t|) ^ 2}) n) 22
  have hweak : IsWeaklyTight ν P := by
    rw [Kallenberg.Internal.Exchangeability.isWeaklyTight_iff_tendsto_measure_univ_of_eq_bridgeJumpMeasure
      (hν := fun n => (hX n).aemeasurable_measure)
      (h := fun n =>
        (Kallenberg.ae_exists_eq_bridgeJumpMeasure_of_isExchangeableProcessDirectedBy (hX n)).mono
          fun ω h => h.2)]
    exact h_uniform
  have hα_tight : IsTightMeasureSet (Set.range fun n => (P n).map (α n)) := by
    have h_eval : TendstoInDistribution (fun n ω => X n ω 1) atTop (fun ω => Z ω 1) P P' :=
      h.continuous_comp continuous_eval_one_skorohod
    have htight := MeasureTheory.isTightMeasureSet_range_map_of_tendstoInDistribution h_eval
    have hmap : (fun n => (P n).map fun ω => X n ω 1) = fun n => (P n).map (α n) := by
      funext n
      exact Measure.map_congr (ae_eval_one_eq_drift_of_isExchangeableProcessDirectedBy (hX n))
    rwa [hmap] at htight
  have h_fst_tight : IsTightMeasureSet (Measure.fst ''
      Set.range (fun n => (P n).map fun w ↦ (α n w, (ν n w).finiteVersion))) := by
    have hEq : Measure.fst '' Set.range (fun n => (P n).map fun w ↦ (α n w, (ν n w).finiteVersion)) =
        Set.range fun n => (P n).map (α n) := by
      rw [← Set.range_comp]
      congr 1
      funext n
      exact Measure.fst_map_prodMk₀ (hX n).aemeasurable_drift
        (Kallenberg.Internal.VagueConvergence.measurable_finiteVersion.comp_aemeasurable (hX n).aemeasurable_measure)
    rw [hEq]
    exact hα_tight
  have h_snd_tight : IsTightMeasureSet (Measure.snd ''
      Set.range (fun n => (P n).map fun w ↦ (α n w, (ν n w).finiteVersion))) := by
    have hEq : Measure.snd '' Set.range (fun n => (P n).map fun w ↦ (α n w, (ν n w).finiteVersion)) =
        Set.range fun n => (P n).map fun w => (ν n w).finiteVersion := by
      rw [← Set.range_comp]
      congr 1
      funext n
      exact Measure.snd_map_prodMk₀ (hX n).aemeasurable_drift
        (Kallenberg.Internal.VagueConvergence.measurable_finiteVersion.comp_aemeasurable (hX n).aemeasurable_measure)
    rw [hEq]
    exact hweak
  exact MeasureTheory.IsTightMeasureSet.prodMk h_fst_tight h_snd_tight

end Kallenberg.Internal.Exchangeability.PairTightness
