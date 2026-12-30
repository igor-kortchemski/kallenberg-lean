/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Measure.AsymptoticInvariance
public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Internal.ParticleSystems.SymmetricIncrement
public import Kallenberg.ParticleSystems.MotionLaws
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ConditionalProbability

/-! # Auxiliary results: Translation subgroup of smoothed powers

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.InvariantScattering`.

Fix a finite measure `ρ`, absolutely continuous with respect to Lebesgue measure. The shifts `x`
that asymptotically do not change the smoothed powers `μ^{*n} * ρ`, in total variation, form a
closed subgroup. It contains the differences of the points of the support of `μ`: conditioning one
increment on a small ball about a support point `x` changes `μ^{*(n+1)} * ρ` little, and the
conditioned increment acts on `ρ` almost as the shift by `x`. So the subgroup is the whole space if
`μ` is non-lattice. Conversely, if a coset of a proper closed subgroup carries `μ`, the powers
smoothed by the uniform law on a small ball and their shifts by a vector far from the subgroup are
carried by disjoint sets. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

open Kallenberg.Internal.Measure

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)

/-! ### The shifts that asymptotically preserve the smoothed powers -/

/-- The shifts `x` for which the total variation distance between `μ^{*n} * ρ` and its shift by `x`
tends to zero. They form an additive subgroup. -/
def WeakPowers.shiftSubgroup (μ ρ : Measure D) [IsProbabilityMeasure μ] [IsFiniteMeasure ρ] : AddSubgroup D where
  carrier := {x | Tendsto (fun n : ℕ ↦ etvDist (μ.convPower n ∗ ρ) ((μ.convPower n ∗ ρ) ∗ Measure.dirac x)) atTop (𝓝 0)}
  add_mem' ha hb := by
    have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ
    exact tendsto_etvDist_conv_dirac_add (fun n : ℕ ↦ μ.convPower n ∗ ρ) (fun _ ↦ inferInstance) ha hb
  zero_mem' := by
    have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ
    simp [Measure.conv_dirac]
  neg_mem' ha := by
    have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ
    exact tendsto_etvDist_conv_dirac_neg (fun n : ℕ ↦ μ.convPower n ∗ ρ) (fun _ ↦ inferInstance) ha

/-- Membership in the subgroup of the shifts that asymptotically preserve the smoothed powers. -/
theorem WeakPowers.mem_shiftSubgroup_iff {μ ρ : Measure D} [IsProbabilityMeasure μ] [IsFiniteMeasure ρ] {x : D} :
    x ∈ WeakPowers.shiftSubgroup μ ρ ↔
      Tendsto (fun n : ℕ ↦ etvDist (μ.convPower n ∗ ρ) ((μ.convPower n ∗ ρ) ∗ Measure.dirac x)) atTop (𝓝 0) :=
  Iff.rfl

/-- If `ρ` is absolutely continuous, the subgroup of the shifts that asymptotically preserve the
smoothed powers is closed. -/
theorem WeakPowers.isClosed_shiftSubgroup (μ ρ : Measure D) [IsProbabilityMeasure μ] [IsFiniteMeasure ρ]
    (hρ : ρ ≪ volume) : IsClosed (WeakPowers.shiftSubgroup μ ρ : Set D) := by
  have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  refine WeakPowers.mem_shiftSubgroup_iff.2 (tendsto_zero_of_forall_le_add fun δ hδ ↦ ?_)
  have hδ8 : 0 < δ / 8 := ENNReal.div_pos hδ.ne' (by norm_num)
  have hnear : ∀ᶠ y in 𝓝 x, etvDist ρ (ρ ∗ Measure.dirac (x - y)) ≤ δ / 8 := by
    have h : Tendsto (fun y : D ↦ x - y) (𝓝 x) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := x)).sub (tendsto_id (α := D) (x := 𝓝 x))
    exact h.eventually ((ENNReal.tendsto_nhds_zero.1 (tendsto_etvDist_conv_dirac_nhds_zero ρ volume hρ)) _ hδ8)
  obtain ⟨y, hy, hyH⟩ := (mem_closure_iff_frequently.1 hx).and_eventually hnear |>.exists
  refine ⟨_, WeakPowers.mem_shiftSubgroup_iff.1 hy, Eventually.of_forall fun n ↦ ?_⟩
  calc etvDist (μ.convPower n ∗ ρ) ((μ.convPower n ∗ ρ) ∗ Measure.dirac x)
      = etvDist (μ.convPower n ∗ ρ) ((μ.convPower n ∗ ρ) ∗ Measure.dirac (y + (x - y))) := by
        rw [add_sub_cancel]
    _ ≤ etvDist (μ.convPower n ∗ ρ) ((μ.convPower n ∗ ρ) ∗ Measure.dirac y) +
          2 * etvDist (μ.convPower n ∗ ρ) ((μ.convPower n ∗ ρ) ∗ Measure.dirac (x - y)) :=
        etvDist_conv_dirac_add_le _ _ _
    _ ≤ etvDist (μ.convPower n ∗ ρ) ((μ.convPower n ∗ ρ) ∗ Measure.dirac y) +
          2 * (2 * (1 * (2 * (δ / 8)))) := by
        gcongr
        refine (etvDist_conv_conv_dirac_le _ _ _).trans ?_
        rw [measure_univ]
        gcongr
    _ = etvDist (μ.convPower n ∗ ρ) ((μ.convPower n ∗ ρ) ∗ Measure.dirac y) + δ := by
        congr 1
        rw [one_mul, ← mul_assoc, ← mul_assoc, show (2 * 2 * 2 : ℝ≥0∞) = 8 by norm_num]
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-! ### The support points -/

/-- Convolution with a law carried by points `y` at which the shifts of `ρ` by `y` and by `x` are
close is close to the shift by `x`. -/
private theorem etvDist_conv_conv_dirac_le_of_ae (ρ α : Measure D) [IsFiniteMeasure ρ] [IsProbabilityMeasure α] (x : D)
    {c : ℝ≥0∞} (h : ∀ᵐ y ∂α, etvDist (ρ ∗ Measure.dirac x) (ρ ∗ Measure.dirac y) ≤ c) :
    etvDist (ρ ∗ Measure.dirac x) (ρ ∗ α) ≤ 2 * c := by
  refine etvDist_le_two_mul_of_forall_le (fun s hs ↦ ?_) fun s hs ↦ ?_
  · rw [conv_apply_eq_lintegral_conv_dirac ρ α hs]
    calc (ρ ∗ Measure.dirac x) s = ∫⁻ _, (ρ ∗ Measure.dirac x) s ∂α := by simp
      _ ≤ ∫⁻ y, ((ρ ∗ Measure.dirac y) s + c) ∂α := lintegral_mono_ae <| h.mono fun y hy ↦
          (apply_le_add_etvDist hs).trans (by gcongr)
      _ = ∫⁻ y, (ρ ∗ Measure.dirac y) s ∂α + c := by
          rw [lintegral_add_right _ measurable_const]
          simp
  · rw [conv_apply_eq_lintegral_conv_dirac ρ α hs]
    calc ∫⁻ y, (ρ ∗ Measure.dirac y) s ∂α ≤ ∫⁻ _, ((ρ ∗ Measure.dirac x) s + c) ∂α :=
          lintegral_mono_ae <| h.mono fun y hy ↦
            (apply_le_add_etvDist hs).trans (by rw [etvDist_comm]; gcongr)
      _ = (ρ ∗ Measure.dirac x) s + c := by simp

/-- If `x` is a point of the support of `μ`, the shift by `x` of the smoothed power `μ^{*n} * ρ` is
asymptotically the next smoothed power, in total variation. -/
theorem WeakPowers.tendsto_etvDist_conv_dirac_succ (μ ρ : Measure D) [IsProbabilityMeasure μ] [IsFiniteMeasure ρ]
    (hρ : ρ ≪ volume) {x : D} (hx : x ∈ μ.support) :
    Tendsto (fun n : ℕ ↦ etvDist ((μ.convPower n ∗ ρ) ∗ Measure.dirac x) (μ.convPower (n + 1) ∗ ρ)) atTop (𝓝 0) := by
  have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ
  refine tendsto_zero_of_forall_le_add fun δ hδ ↦ ?_
  have hδ16 : 0 < δ / 16 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((ENNReal.tendsto_nhds_zero.1 (tendsto_etvDist_conv_dirac_nhds_zero ρ volume hρ)) _ hδ16)
  have hpos : μ (Metric.ball x r) ≠ 0 :=
    ((Measure.mem_support_iff_forall x).1 hx _ (Metric.ball_mem_nhds x hr)).ne'
  have hcond : IsProbabilityMeasure (ProbabilityTheory.cond μ (Metric.ball x r)) := cond_isProbabilityMeasure hpos
  have hclose : etvDist (ρ ∗ Measure.dirac x) (ρ ∗ ProbabilityTheory.cond μ (Metric.ball x r)) ≤
      2 * (2 * (δ / 16)) := by
    refine etvDist_conv_conv_dirac_le_of_ae ρ _ x ?_
    filter_upwards [ae_cond_mem (μ := μ) (Metric.isOpen_ball (x := x) (ε := r)).measurableSet] with y hy
    refine (etvDist_conv_dirac_conv_dirac_sub_le ρ x y).trans ?_
    gcongr
    refine hball _ ?_
    rwa [mem_ball_zero_iff, ← dist_eq_norm]
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (ρ Set.univ * (2 * etvDist
      (μ.convPower n ∗ ProbabilityTheory.cond μ (Metric.ball x r)) (μ.convPower (n + 1))))) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := ρ Set.univ)
      (ENNReal.Tendsto.const_mul (a := 2)
        (SymmetricIncrement.conditioned μ (Metric.isOpen_ball (x := x) (ε := r)).measurableSet hpos)
        (Or.inr ENNReal.ofNat_ne_top)) (Or.inr (measure_ne_top ρ _))) (Or.inr ENNReal.ofNat_ne_top)
    simpa only [mul_zero] using h
  refine ⟨_, hlim, Eventually.of_forall fun n ↦ ?_⟩
  have hfirst : etvDist ((μ.convPower n ∗ ρ) ∗ Measure.dirac x)
      (μ.convPower n ∗ (ρ ∗ ProbabilityTheory.cond μ (Metric.ball x r))) ≤ δ := by
    rw [Measure.conv_assoc]
    refine (etvDist_conv_conv_le _ _ _).trans ?_
    calc 2 * (μ.convPower n Set.univ * (2 * etvDist (ρ ∗ Measure.dirac x)
          (ρ ∗ ProbabilityTheory.cond μ (Metric.ball x r))))
        ≤ 2 * (1 * (2 * (2 * (2 * (δ / 16))))) := by
          rw [measure_univ]
          gcongr
      _ = δ := by
          rw [one_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, show (2 * 2 * 2 * 2 : ℝ≥0∞) = 16 by norm_num]
          exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hsecond : etvDist (μ.convPower n ∗ (ρ ∗ ProbabilityTheory.cond μ (Metric.ball x r)))
      (μ.convPower (n + 1) ∗ ρ) ≤ 2 * (ρ Set.univ * (2 * etvDist
        (μ.convPower n ∗ ProbabilityTheory.cond μ (Metric.ball x r)) (μ.convPower (n + 1)))) := by
    rw [Measure.conv_comm ρ, ← Measure.conv_assoc, Measure.conv_comm _ ρ, Measure.conv_comm _ ρ]
    exact etvDist_conv_conv_le _ _ _
  exact (etvDist_triangle _ _ _).trans ((add_le_add hfirst hsecond).trans_eq (add_comm _ _))

/-- The differences of the points of the support of `μ` are shifts that asymptotically preserve the
smoothed powers. -/
theorem WeakPowers.sub_mem_shiftSubgroup (μ ρ : Measure D) [IsProbabilityMeasure μ] [IsFiniteMeasure ρ]
    (hρ : ρ ≪ volume) {x y : D} (hx : x ∈ μ.support) (hy : y ∈ μ.support) :
    x - y ∈ WeakPowers.shiftSubgroup μ ρ := by
  have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ
  have hlim := ENNReal.Tendsto.const_mul (a := 2) ((WeakPowers.tendsto_etvDist_conv_dirac_succ μ ρ hρ hy).add
    (WeakPowers.tendsto_etvDist_conv_dirac_succ μ ρ hρ hx)) (Or.inr ENNReal.ofNat_ne_top)
  rw [add_zero, mul_zero] at hlim
  refine WeakPowers.mem_shiftSubgroup_iff.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) fun n ↦ ?_)
  dsimp only
  have h0 : ((μ.convPower n ∗ ρ) ∗ Measure.dirac y) ∗ Measure.dirac (-y) = μ.convPower n ∗ ρ := by
    rw [← conv_dirac_add, neg_add_cancel, Measure.conv_dirac_zero]
  have h1 : (μ.convPower n ∗ ρ) ∗ Measure.dirac (x - y) =
      ((μ.convPower n ∗ ρ) ∗ Measure.dirac x) ∗ Measure.dirac (-y) := by
    rw [← conv_dirac_add, neg_add_eq_sub]
  rw [h1]
  nth_rw 1 [← h0]
  refine (etvDist_conv_dirac_conv_dirac_le _ _ _).trans ?_
  gcongr
  refine (etvDist_triangle _ (μ.convPower (n + 1) ∗ ρ) _).trans ?_
  rw [etvDist_comm (μ.convPower (n + 1) ∗ ρ)]

/-- If `μ` is non-lattice and `ρ` is absolutely continuous, every shift asymptotically preserves the
smoothed powers. -/
theorem WeakPowers.shiftSubgroup_eq_top {μ : Measure D} [IsProbabilityMeasure μ] (hμ : IsNonLattice μ) (ρ : Measure D)
    [IsFiniteMeasure ρ] (hρ : ρ ≪ volume) : WeakPowers.shiftSubgroup μ ρ = ⊤ := by
  by_contra hne
  obtain ⟨a, ha⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hH := WeakPowers.isClosed_shiftSubgroup μ ρ hρ
  refine (hμ _ hH hne a).ne ((mem_ae_iff_prob_eq_one
    (hH.preimage (continuous_id.sub continuous_const)).measurableSet).1 ?_)
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  exact WeakPowers.sub_mem_shiftSubgroup μ ρ hρ hx ha

/-! ### Laws carried by a coset of a closed subgroup -/

/-- A sum of two independent vectors with almost sure properties. -/
private theorem ae_conv_of_ae {μ ν : Measure D} [SFinite μ] [SFinite ν] {p q r : D → Prop} (hp : ∀ᵐ x ∂μ, p x)
    (hq : ∀ᵐ y ∂ν, q y) (hr : MeasurableSet {z | r z}) (h : ∀ x y, p x → q y → r (x + y)) : ∀ᵐ z ∂(μ ∗ ν), r z := by
  rw [Measure.conv, ae_map_iff measurable_add.aemeasurable hr]
  refine (Measure.ae_prod_iff_ae_ae (p := fun z : D × D ↦ r (z.1 + z.2)) (measurable_add hr)).2 ?_
  filter_upwards [hp] with x hx
  filter_upwards [hq] with y hy
  exact h x y hx hy

/-- If the coset `a + H` of a closed subgroup carries `μ`, the coset `n • a + H` carries `μ^{*n}`.
-/
theorem WeakPowers.ae_convPower_sub_nsmul_mem {μ : Measure D} [IsProbabilityMeasure μ] {H : AddSubgroup D}
    (hH : IsClosed (H : Set D)) {a : D} (h : ∀ᵐ x ∂μ, x - a ∈ H) (n : ℕ) : ∀ᵐ x ∂(μ.convPower n), x - n • a ∈ H := by
  have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ
  have hm : ∀ b : D, MeasurableSet {x : D | x - b ∈ H} := fun b ↦
    (hH.preimage (continuous_id.sub continuous_const)).measurableSet
  induction n with
  | zero =>
    rw [Measure.convPower, ae_dirac_iff (hm _)]
    simp
  | succ n ih =>
    rw [Measure.convPower]
    refine ae_conv_of_ae ih h (hm _) fun x y hx hy ↦ ?_
    have := H.add_mem hx hy
    rwa [show x + y - (n + 1) • a = x - n • a + (y - a) by rw [succ_nsmul]; abel]

/-- If a coset of a proper closed subgroup carries `μ`, some smoothed powers are not asymptotically
invariant. -/
private theorem not_isWeaklyAsymptoticallyInvariant_of_ae {μ : Measure D} [IsProbabilityMeasure μ] {H : AddSubgroup D}
    (hH : IsClosed (H : Set D)) (hne : H ≠ ⊤) {a : D} (h : ∀ᵐ x ∂μ, x - a ∈ H) :
    ¬ Measure.IsWeaklyAsymptoticallyInvariant volume (fun n : ℕ ↦ μ.convPower n) atTop := by
  intro hinv
  have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ
  obtain ⟨z, hz⟩ : ∃ z, z ∉ H := by
    by_contra hall
    push Not at hall
    exact hne ((AddSubgroup.eq_top_iff' H).2 hall)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hH.isOpen_compl z hz
  have hr : 0 < ε / 3 := by positivity
  have hvol : volume (Metric.ball (0 : D) (ε / 3)) ≠ 0 := (Metric.measure_ball_pos volume _ hr).ne'
  have hcond : IsProbabilityMeasure (ProbabilityTheory.cond volume (Metric.ball (0 : D) (ε / 3))) :=
    cond_isProbabilityMeasure_of_finite hvol measure_ball_lt_top.ne
  have hlim := (hinv.2 (ProbabilityTheory.cond volume (Metric.ball (0 : D) (ε / 3))) inferInstance
    cond_absolutelyContinuous).2 z
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (zero_lt_one (α := ℝ≥0∞)))).exists
  set A := μ.convPower n ∗ ProbabilityTheory.cond volume (Metric.ball (0 : D) (ε / 3)) with hA
  set U := Metric.thickening (ε / 3) {x : D | x - n • a ∈ H} with hU
  have hUm : MeasurableSet U := Metric.isOpen_thickening.measurableSet
  have hcarry : ∀ᵐ w ∂A, w ∈ U := by
    refine ae_conv_of_ae (WeakPowers.ae_convPower_sub_nsmul_mem hH h n)
      (ae_cond_mem (Metric.isOpen_ball (x := (0 : D)) (ε := ε / 3)).measurableSet) hUm fun x y hx hy ↦ ?_
    exact Metric.mem_thickening_iff.2 ⟨x, hx, by simpa [dist_eq_norm] using hy⟩
  have hmiss : ∀ᵐ w ∂A, w + z ∉ U := by
    filter_upwards [hcarry] with w hw hw'
    obtain ⟨u, hu, hwu⟩ := Metric.mem_thickening_iff.1 hw
    obtain ⟨v, hv, hwv⟩ := Metric.mem_thickening_iff.1 hw'
    have hmem : v - u ∈ H := by
      have := H.sub_mem hv hu
      rwa [sub_sub_sub_cancel_right] at this
    refine hball (Metric.mem_ball.2 ?_) hmem
    rw [dist_eq_norm] at hwu hwv ⊢
    calc ‖v - u - z‖ = ‖(w - u) - (w + z - v)‖ := by congr 1; abel
      _ ≤ ‖w - u‖ + ‖w + z - v‖ := norm_sub_le _ _
      _ < ε / 3 + ε / 3 := add_lt_add hwu hwv
      _ < ε := by linarith
  have hzero : (A ∗ Measure.dirac z) U = 0 := by
    rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const z) hUm]
    exact measure_eq_zero_iff_ae_notMem.2 hmiss
  have hle := apply_le_add_etvDist (μ := A) (ν := A ∗ Measure.dirac z) hUm
  rw [(mem_ae_iff_prob_eq_one hUm).1 hcarry, hzero, zero_add] at hle
  exact absurd hn (not_lt.2 hle)

/-! ### The criterion -/

variable (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]

/-- [kallenberg2021], Theorem 30.14 (i) (Maruyama): the convolution powers of a probability measure
`μ` on `ℝ^d` are weakly asymptotically invariant iff `μ` is non-lattice, that is, iff no translate
of a proper **closed** subgroup has full measure. -/
theorem isWeaklyAsymptoticallyInvariant_convPower_iff_isNonLattice :
    Measure.IsWeaklyAsymptoticallyInvariant volume (fun n : ℕ ↦ μ.convPower n) atTop ↔ IsNonLattice μ := by
  have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower μ
  constructor
  · intro hinv H hH hne a
    refine lt_of_le_of_ne prob_le_one fun h ↦ ?_
    exact not_isWeaklyAsymptoticallyInvariant_of_ae hH hne ((mem_ae_iff_prob_eq_one
      (hH.preimage (continuous_id.sub continuous_const)).measurableSet).2 h) hinv
  · intro hμ
    refine ⟨⟨1, ENNReal.one_lt_top, fun n ↦ prob_le_one⟩, fun ρ hfin hρ ↦
      ⟨⟨ρ Set.univ, measure_lt_top ρ _, fun n ↦ ?_⟩, fun x ↦ ?_⟩⟩
    · rw [conv_univ_eq_mul, measure_univ, one_mul]
    · refine WeakPowers.mem_shiftSubgroup_iff.1 ?_
      rw [WeakPowers.shiftSubgroup_eq_top hμ ρ hρ]
      exact AddSubgroup.mem_top x

end Kallenberg.Internal.ParticleSystems
