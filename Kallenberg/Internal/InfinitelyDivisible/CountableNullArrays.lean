/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.InfinitelyDivisible.CountableDefinitions
public import Kallenberg.Internal.InfinitelyDivisible.CountableRows
public import Kallenberg.Internal.InfinitelyDivisible.Summable
public import Kallenberg.Internal.InfinitelyDivisible.NullArrays
public import Mathlib.Probability.Moments.Covariance

/-! # Countable rows: Theorem 7.14 -/

@[expose] public section

set_option linter.style.haveILetI false

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Kallenberg.Internal.InfinitelyDivisible.Countable

variable {d : ℕ}

/-! ### Approximating countable sums by finite sums -/

/-- The two standard subtype presentations of the complement of a finset have the same sum. -/
private lemma tsum_compl_eq_set {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑' i : {i // i ∉ s}, f i) = ∑' i : ↥((s : Set ι)ᶜ), f i := by
  let e : {i // i ∉ s} ≃ ↥((s : Set ι)ᶜ) :=
    Equiv.subtypeEquivRight (fun i => by simp)
  exact e.tsum_eq (fun i => f i)

/-- A complement sum decreases when the finite set is enlarged. -/
private lemma tsum_compl_le_of_subset {ι : Type*} {f : ι → ℝ≥0∞} {s t : Finset ι}
    (hst : s ⊆ t) :
    ∑' i : {i // i ∉ t}, f i ≤ ∑' i : {i // i ∉ s}, f i := by
  rw [tsum_compl_eq_set t f, tsum_compl_eq_set s f,
    tsum_subtype ((t : Set ι)ᶜ) f, tsum_subtype ((s : Set ι)ᶜ) f]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hs : i ∈ s
  · have ht : i ∈ t := hst hs
    simp [hs, ht]
  · by_cases ht : i ∈ t
    · simp [hs, ht]
    · simp [hs, ht]

/-- If a sum of nonnegative extended reals is finite, a finite initial set can be enlarged so that
the remaining sum is arbitrarily small. -/
private lemma exists_finset_tsum_compl_le {ι : Type*} [Countable ι] (f : ι → ℝ≥0∞)
    (hfin : ∑' i, f i ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ s : Finset ι, ∑' i : {i // i ∉ s}, f i ≤ ε := by
  have h := ENNReal.tendsto_tsum_compl_atTop_zero hfin
  have he := ENNReal.tendsto_nhds_zero.mp h ε hε
  rw [Filter.eventually_atTop] at he
  obtain ⟨s, hs⟩ := he
  exact ⟨s, hs s subset_rfl⟩

/-- A finite set approximates a countable nonnegative sum, either in the finite case by a small
complement (for every larger finite set), or in the infinite case from below. The given finite set
is contained in the approximating set. -/
private lemma exists_finset_approx_tsum {ι : Type*} [Countable ι] (f : ι → ℝ≥0∞)
    (base : Finset ι) {ε N : ℝ≥0∞} (hε : 0 < ε) (hN : N ≠ ∞) :
    ∃ s : Finset ι, base ⊆ s ∧
      (∑' i, f i ≠ ∞ → ∀ u : Finset ι, s ⊆ u →
        ∑' i : {i // i ∉ u}, f i ≤ ε) ∧
      (∑' i, f i = ∞ → N ≤ ∑ i ∈ s, f i) := by
  classical
  by_cases hfin : ∑' i, f i = ∞
  · have hlt : N < ⨆ s : Finset ι, ∑ i ∈ s, f i := by
      rw [← ENNReal.tsum_eq_iSup_sum, hfin]
      exact lt_top_iff_ne_top.mpr hN
    obtain ⟨u, hu⟩ := lt_iSup_iff.mp hlt
    refine ⟨base ∪ u, Finset.subset_union_left, ?_, ?_⟩
    · intro hne
      exact (hne hfin).elim
    · intro _
      exact hu.le.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        fun _ _ _ => zero_le)
  · have h := ENNReal.tendsto_tsum_compl_atTop_zero hfin
    have he := ENNReal.tendsto_nhds_zero.mp h ε hε
    rw [Filter.eventually_atTop] at he
    obtain ⟨u, hu⟩ := he
    refine ⟨base ∪ u, Finset.subset_union_left, ?_, ?_⟩
    · intro _ v hv
      exact hu v (Finset.subset_union_right.trans hv)
    · intro hsum
      exact (hfin hsum).elim

/-- If a finite family of monotone finite-set properties holds separately for every member, it
holds simultaneously for a finite set containing a prescribed base. -/
private lemma exists_finset_all_of_monotone {α ι : Type*} [DecidableEq α]
    (T : Finset α) (base : Finset ι) (P : α → Finset ι → Prop)
    (hmono : ∀ a s t, s ⊆ t → P a s → P a t)
    (hex : ∀ a s₀, ∃ s, s₀ ⊆ s ∧ P a s) :
    ∃ s, base ⊆ s ∧ ∀ a ∈ T, P a s := by
  induction T using Finset.induction_on generalizing base with
  | empty => exact ⟨base, subset_rfl, by simp⟩
  | @insert a T ha ih =>
      obtain ⟨s₁, hb₁, hP₁⟩ := hex a base
      obtain ⟨s₂, h₁₂, hT₂⟩ := ih s₁
      refine ⟨s₂, hb₁.trans h₁₂, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with hb_eq | hbT
      · subst b
        exact hmono a s₁ s₂ h₁₂ hP₁
      · exact hT₂ b hbT

/-- A finite subset can approximate, uniformly over all supersets, the tail of a summable
real series. -/
private lemma exists_finset_forall_superset_abs_tsum_sub_le {ι : Type*} [Countable ι]
    {f : ι → ℝ} (hf : Summable f) (base : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, base ⊆ s ∧
      ∀ u : Finset ι, s ⊆ u → |(∑' j, f j) - ∑ j ∈ u, f j| ≤ ε := by
  classical
  have h : Tendsto (fun s : Finset ι => ∑ j ∈ s, f j) atTop (𝓝 (∑' j, f j)) := hf.hasSum
  have hev := Metric.tendsto_nhds.mp h ε hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨t, ht⟩ := hev
  refine ⟨base ∪ t, Finset.subset_union_left, ?_⟩
  intro u hu
  have htu : t ⊆ u := Finset.subset_union_right.trans hu
  have hdist := ht u htu
  rw [Real.dist_eq] at hdist
  simpa [abs_sub_comm] using hdist.le

/-- A squeeze principle for `ℝ≥0∞`: if `u ≤ v ≤ u + w`, `v → L` and `w → 0`, then `u → L`. -/
private lemma tendsto_of_tendsto_of_le_add {α : Type*} {l : Filter α}
    {u v w : α → ℝ≥0∞} {L : ℝ≥0∞}
    (huv : ∀ᶠ n in l, u n ≤ v n) (hvw : ∀ᶠ n in l, v n ≤ u n + w n)
    (hv : Tendsto v l (𝓝 L)) (hw : Tendsto w l (𝓝 0)) :
    Tendsto u l (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro a haL
    obtain ⟨b, hab, hbL⟩ := exists_between haL
    have hbv : ∀ᶠ n in l, b < v n := (tendsto_order.mp hv).1 b hbL
    have hwsmall : ∀ᶠ n in l, w n ≤ b - a :=
      ENNReal.tendsto_nhds_zero.mp hw (b - a) (tsub_pos_of_lt hab)
    filter_upwards [hbv, hvw, hwsmall] with n hbn hvn hwn
    by_contra hnot
    have hua : u n ≤ a := le_of_not_gt hnot
    have hle : v n ≤ b := by
      calc
        v n ≤ u n + w n := hvn
        _ ≤ a + (b - a) := add_le_add hua hwn
        _ = b := add_tsub_cancel_of_le hab.le
    exact (not_lt_of_ge hle hbn).elim
  · intro a haL
    have hva : ∀ᶠ n in l, v n < a := (tendsto_order.mp hv).2 a haL
    filter_upwards [huv, hva] with n hnv hvn
    exact lt_of_le_of_lt hnv hvn

/-! ### Continuous cutoffs away from the origin -/

/-- The continuous cutoff in `[0, 1]`, zero in the ball of radius `1/(m+2)` and one outside the
ball of radius `1/(m+1)`. -/
private noncomputable def nodeCutoff (d : ℕ) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min 1 (max 0 ((‖x‖ - (1 : ℝ) / (m + 2)) /
    ((1 : ℝ) / (m + 1) - (1 : ℝ) / (m + 2))))

/-- The denominator in the definition of `nodeCutoff` is positive. -/
private lemma nodeCutoff_den_pos (m : ℕ) :
    0 < (1 : ℝ) / (m + 1) - (1 : ℝ) / (m + 2) := by
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : (m : ℝ) + 1 < (m : ℝ) + 2 := by norm_num
  have h := one_div_lt_one_div_of_lt h1 h2
  linarith

/-- The cutoff `nodeCutoff` is continuous. -/
private lemma continuous_nodeCutoff (d m : ℕ) : Continuous (nodeCutoff d m) := by
  unfold nodeCutoff
  fun_prop

/-- The cutoff `nodeCutoff` is nonnegative. -/
private lemma nodeCutoff_nonneg (d m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ nodeCutoff d m x := by
  unfold nodeCutoff
  exact le_min zero_le_one (le_max_left _ _)

/-- The cutoff `nodeCutoff` is bounded above by one. -/
private lemma nodeCutoff_le_one (d m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    nodeCutoff d m x ≤ 1 := by
  unfold nodeCutoff
  exact min_le_left _ _

/-- The cutoff `nodeCutoff` vanishes in the ball of radius `1/(m+2)`. -/
private lemma nodeCutoff_eq_zero_of_norm_le {d m : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ (1 : ℝ) / (m + 2)) : nodeCutoff d m x = 0 := by
  unfold nodeCutoff
  have hden : 0 ≤ (1 : ℝ) / (m + 1) - (1 : ℝ) / (m + 2) := (nodeCutoff_den_pos m).le
  have hnum : ‖x‖ - (1 : ℝ) / (m + 2) ≤ 0 := sub_nonpos.mpr hx
  have hdiv : (‖x‖ - (1 : ℝ) / (m + 2)) /
      ((1 : ℝ) / (m + 1) - (1 : ℝ) / (m + 2)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hden
  rw [max_eq_left hdiv, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

/-- The cutoff `nodeCutoff` equals one outside the ball of radius `1/(m+1)`. -/
private lemma nodeCutoff_eq_one_of_norm_ge {d m : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : (1 : ℝ) / (m + 1) ≤ ‖x‖) : nodeCutoff d m x = 1 := by
  unfold nodeCutoff
  have hden := nodeCutoff_den_pos m
  have hnum : (1 : ℝ) / (m + 1) - (1 : ℝ) / (m + 2) ≤
      ‖x‖ - (1 : ℝ) / (m + 2) := sub_le_sub_right hx _
  have hdiv : (1 : ℝ) ≤ (‖x‖ - (1 : ℝ) / (m + 2)) /
      ((1 : ℝ) / (m + 1) - (1 : ℝ) / (m + 2)) := by
    rw [le_div_iff₀ hden]
    simpa using hnum
  have hdiv0 : (0 : ℝ) ≤ (‖x‖ - (1 : ℝ) / (m + 2)) /
      ((1 : ℝ) / (m + 1) - (1 : ℝ) / (m + 2)) := zero_le_one.trans hdiv
  rw [max_eq_right hdiv0, min_eq_left hdiv]

/-- Each cutoff `nodeCutoff` is a punctured test function. -/
private lemma nodeCutoff_isPuncturedTest (d m : ℕ) :
    IsPuncturedTest (nodeCutoff d m) := by
  refine ⟨continuous_nodeCutoff d m, nodeCutoff_nonneg d m, ?_, ?_⟩
  · have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((1 : ℝ) / (m + 2)) ∈
        𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
      Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [hball] with x hx
    apply nodeCutoff_eq_zero_of_norm_le
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hx.le
  · refine ⟨1, ?_⟩
    have hev : ∀ᶠ x in Filter.cocompact (EuclideanSpace ℝ (Fin d)),
        (1 : ℝ) / (m + 1) ≤ ‖x‖ := by
      rw [Filter.Eventually, mem_cocompact]
      refine ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((1 : ℝ) / (m + 1)),
        isCompact_closedBall _ _, ?_⟩
      intro x hx
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hx.le
    refine tendsto_const_nhds.congr' (hev.mono fun x hx => ?_)
    exact (nodeCutoff_eq_one_of_norm_ge hx).symm

/-- The integral of a cutoff against a Lévy measure is finite. -/
private lemma lintegral_nodeCutoff_lt_top (d m : ℕ) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) :
    ∫⁻ x, ENNReal.ofReal (nodeCutoff d m x) ∂ν < ∞ := by
  let a : ℝ := (1 : ℝ) / (m + 2)
  let c : ℝ := min (a ^ 2) 1
  have ha : 0 < a := by positivity
  have hc : 0 < c := lt_min (pow_pos ha 2) zero_lt_one
  have hcenn : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
  have hcne : ENNReal.ofReal c ≠ ∞ := ENNReal.ofReal_ne_top
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (nodeCutoff d m x) ≤ (ENNReal.ofReal c)⁻¹ * min (‖x‖ₑ ^ 2) 1 := by
    intro x
    by_cases hx : ‖x‖ ≤ a
    · rw [nodeCutoff_eq_zero_of_norm_le hx]
      simp
    · have hxa : a < ‖x‖ := lt_of_not_ge hx
      have hmin : ENNReal.ofReal c ≤ min (‖x‖ₑ ^ 2) 1 := by
        have hsq : ENNReal.ofReal (a ^ 2) ≤ ‖x‖ₑ ^ 2 := by
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x) 2]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le hxa.le 2)
        calc
          ENNReal.ofReal c = min (ENNReal.ofReal (a ^ 2)) 1 := by
            rw [show c = min (a ^ 2) 1 from rfl, ENNReal.ofReal_min]
            simp
          _ ≤ min (‖x‖ₑ ^ 2) 1 := min_le_min hsq le_rfl
      have hone : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal c)⁻¹ * min (‖x‖ₑ ^ 2) 1 := by
        have hmul : (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c ≤
            (ENNReal.ofReal c)⁻¹ * min (‖x‖ₑ ^ 2) 1 := by
          gcongr
        have hinv : (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c = 1 := by
          rw [mul_comm, ENNReal.mul_inv_cancel hcenn.ne' hcne]
        simpa [hinv] using hmul
      exact (ENNReal.ofReal_le_one.mpr (nodeCutoff_le_one d m x)).trans hone
  have hint : ∫⁻ x, ENNReal.ofReal (nodeCutoff d m x) ∂ν ≤
      (ENNReal.ofReal c)⁻¹ * ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := by
    calc
      ∫⁻ x, ENNReal.ofReal (nodeCutoff d m x) ∂ν
          ≤ ∫⁻ x, (ENNReal.ofReal c)⁻¹ * min (‖x‖ₑ ^ 2) 1 ∂ν :=
            lintegral_mono hpoint
      _ = (ENNReal.ofReal c)⁻¹ * ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν :=
            lintegral_const_mul' _ _ (ne_of_lt (ENNReal.inv_lt_top.mpr hcenn))
  exact hint.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hcenn) hν.lintegral_lt_top)

/-! ### Covariance bounds and a diagonal choice lemma -/

/-- Covariance of two almost surely bounded nonnegative random variables is bounded by
`2 * h * E[X]`. -/
private lemma abs_covariance_le_of_ae_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {h : ℝ} (_hh : 0 ≤ h)
    (hXmeas : AEStronglyMeasurable X P) (hYmeas : AEStronglyMeasurable Y P)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hXh : ∀ᵐ ω ∂P, X ω ≤ h) (hYh : ∀ᵐ ω ∂P, Y ω ≤ h) :
    |cov[X, Y; P]| ≤ 2 * h * ∫ ω, X ω ∂P := by
  have hX2 : MemLp X 2 P := by
    refine MemLp.of_bound hXmeas h ?_
    filter_upwards [hX0, hXh] with ω h0 hhω
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hhω
  have hY2 : MemLp Y 2 P := by
    refine MemLp.of_bound hYmeas h ?_
    filter_upwards [hY0, hYh] with ω h0 hhω
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hhω
  have hXint : Integrable X P := hX2.integrable (by norm_num)
  have hYint : Integrable Y P := hY2.integrable (by norm_num)
  have hXYint : Integrable (fun ω => X ω * Y ω) P := hX2.integrable_mul hY2
  have hEX0 : 0 ≤ ∫ ω, X ω ∂P := integral_nonneg_of_ae hX0
  have hEY0 : 0 ≤ ∫ ω, Y ω ∂P := integral_nonneg_of_ae hY0
  have hXY0 : 0 ≤ ∫ ω, X ω * Y ω ∂P := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hX0, hY0] with ω hx hy
    exact mul_nonneg hx hy
  have hXYle : ∫ ω, X ω * Y ω ∂P ≤ h * ∫ ω, X ω ∂P := by
    calc
      ∫ ω, X ω * Y ω ∂P ≤ ∫ ω, h * X ω ∂P := by
        refine integral_mono_ae hXYint (hXint.const_mul h) ?_
        filter_upwards [hX0, hYh] with ω hx hy
        nlinarith [hx, hy]
      _ = h * ∫ ω, X ω ∂P := integral_const_mul h X
  have hEYle : ∫ ω, Y ω ∂P ≤ h := by
    calc
      ∫ ω, Y ω ∂P ≤ ∫ _ω, h ∂P := integral_mono_ae hYint (integrable_const h) hYh
      _ = h := by simp
  have hEXEY0 : 0 ≤ (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P := mul_nonneg hEX0 hEY0
  have hEXEYle : (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P ≤ h * ∫ ω, X ω ∂P := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hEYle hEX0
  calc
    |cov[X, Y; P]| = |(∫ ω, (X * Y) ω ∂P) -
        (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P| := by rw [covariance_eq_sub hX2 hY2]
    _ = |(∫ ω, X ω * Y ω ∂P) -
        (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P| := by simp only [Pi.mul_apply]
    _ ≤ |∫ ω, X ω * Y ω ∂P| + |(∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P| := abs_sub _ _
    _ = (∫ ω, X ω * Y ω ∂P) + (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P := by
      rw [abs_of_nonneg hXY0, abs_of_nonneg hEXEY0]
    _ ≤ h * ∫ ω, X ω ∂P + h * ∫ ω, X ω ∂P := add_le_add hXYle hEXEYle
    _ = 2 * h * ∫ ω, X ω ∂P := by ring

/-- A diagonal choice of parameters tending to infinity while satisfying an eventually true
property for every fixed parameter. -/
private lemma exists_tendsto_atTop_eventually {Q : ℕ → ℕ → Prop}
    (hQ : ∀ m : ℕ, ∀ᶠ n in atTop, Q n m) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ᶠ n in atTop, Q n (m n) := by
  classical
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, Q n k := fun k =>
    Filter.eventually_atTop.mp (hQ k)
  choose N hN using hN
  let S : ℕ → ℕ := fun M => (Finset.range (M + 1)).sup N
  let good : ℕ → ℕ → Prop := fun n k => ∀ r ≤ k, N r ≤ n
  let m : ℕ → ℕ := fun n => Nat.findGreatest (good n) n
  have hm : Tendsto m atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨max M (S M), ?_⟩
    intro n hn
    have hMn : M ≤ n := le_of_max_le_left hn
    have hSn : S M ≤ n := le_of_max_le_right hn
    have hgood : good n M := by
      intro r hr
      exact (Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).trans hSn
    exact Nat.le_findGreatest hMn hgood
  have hQev : ∀ᶠ n in atTop, Q n (m n) := by
    filter_upwards [Filter.eventually_ge_atTop (N 0)] with n hn
    have hgood0 : good n 0 := by
      intro r hr
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst r
      exact hn
    have hspec : good n (m n) :=
      Nat.findGreatest_spec (m := 0) (n := n) (P := good n) (Nat.zero_le n) hgood0
    exact hN (m n) n (hspec (m n) le_rfl)
  exact ⟨m, hm, hQev⟩

/-! ### Bounds for punctured test functions -/

/-- A punctured test vanishes on a neighborhood of the origin. -/
private lemma exists_pos_norm_lt_eq_zero_of_puncturedTest {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {f : E → ℝ} (hf : IsPuncturedTest f) :
    ∃ δ > 0, ∀ x, ‖x‖ < δ → f x = 0 := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hf.eventually_eq_zero
  exact ⟨δ, hδ, fun x hx => h (y := x) (by simpa [Metric.mem_ball] using hx)⟩

/-- A punctured test is bounded. -/
private lemma bounded_of_puncturedTest {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {f : E → ℝ} (hf : IsPuncturedTest f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨l, hl⟩ := hf.tendsto_cocompact
  have hev := hl (Metric.ball_mem_nhds l zero_lt_one)
  rw [Filter.mem_map] at hev
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hev
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨max (1 + |l|) (max C 0), le_max_of_le_left (by positivity), fun x => ?_⟩
  by_cases hx : x ∈ K
  · have h1 : |f x| ≤ C := by simpa [Real.norm_eq_abs] using hC x hx
    exact h1.trans ((le_max_left C 0).trans (le_max_right _ _))
  · have hxs : dist (f x) l < 1 := hKs hx
    rw [Real.dist_eq] at hxs
    have h1 : |f x| ≤ |f x - l| + |l| := by
      simpa [sub_eq_add_neg, add_comm] using abs_add_le (f x - l) l
    have h2 : |f x - l| ≤ 1 := le_of_lt hxs
    linarith [le_max_left (1 + |l|) (max C 0)]

/-- The finite-row form of Theorem 7.14 applied to a finite subrow of a countable array. -/
private lemma finite_subrow_tendstoInDistribution_iff
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d)
    {T : LevyTriple d} (hZ : Measurable Z) (hT : HasCharacteristics (P'.map Z) T)
    {h : ℝ} (hh : 0 < h) (hsphere : T.levy {x | ‖x‖ = h} = 0)
    (s : ∀ n, Finset (ι n)) :
    TendstoInDistribution
        (fun n ω ↦ ∑ j : Fin (s n).card, (ξ n ((s n).equivFin.symm j)) ω)
        atTop Z (fun _ ↦ P) P' ↔
      TendstoPunctured
          (fun n ↦ ∑ j : Fin (s n).card, P.map (ξ n ((s n).equivFin.symm j))) atTop T.levy ∧
        Tendsto (fun n ↦ fun i k ↦ ∑ j : Fin (s n).card,
          cov[fun ω ↦ {ω | ‖(ξ n ((s n).equivFin.symm j)) ω‖ ≤ h}.indicator
                (fun ω ↦ (ξ n ((s n).equivFin.symm j)) ω i) ω,
              fun ω ↦ {ω | ‖(ξ n ((s n).equivFin.symm j)) ω‖ ≤ h}.indicator
                (fun ω ↦ (ξ n ((s n).equivFin.symm j)) ω k) ω; P]) atTop
            (𝓝 (T.truncCov h)) ∧
        Tendsto (fun n ↦ ∑ j : Fin (s n).card,
            ∫ ω in {ω | ‖(ξ n ((s n).equivFin.symm j)) ω‖ ≤ h},
              (ξ n ((s n).equivFin.symm j)) ω ∂P) atTop (𝓝 (T.truncDrift h)) := by
  let Y : (n : ℕ) → Fin (s n).card → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n j ω => ξ n ((s n).equivFin.symm j) ω
  have hYnull : IsNullArray Y P := isNullArray_finset hnull s
  have hYpos : ∀ n j, ∀ᵐ ω ∂P, Y n j ω ∈ nonnegOrthant d := fun n j => hpos n _
  simpa only [Y] using
    (Kallenberg.Internal.InfinitelyDivisible.IsNullArray.tendstoInDistribution_iff_of (d := d) hYnull hZ hT hh hsphere
      (fun hT hT₀ _ hh hs => Kallenberg.Internal.InfinitelyDivisible.tendsto_iff_of_levyExponent hT hT₀ hh hs)
      (fun hn hh hi hl hμ hμ' =>
        Kallenberg.Internal.InfinitelyDivisible.IsNullArray.subseqEquiv_compoundPoisson hn hh hi hl hμ hμ'))

/-- The sequence `1/(n+1)` tends to `0` in `ℝ≥0∞`. -/
private lemma tendsto_ennreal_one_div_add_one_zero :
    Tendsto (fun n : ℕ => (ENNReal.ofReal ((1 : ℝ) / (n + 1)))) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 (ENNReal.ofReal 0)) :=
    ENNReal.continuous_ofReal.tendsto 0
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcont.comp hreal

/-- The sequence `ofReal (n+1)` tends to `∞` in `ℝ≥0∞`. -/
private lemma tendsto_ennreal_ofReal_add_one_atTop :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1)) atTop (𝓝 ∞) := by
  refine ENNReal.tendsto_nhds_top fun k => ?_
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  have hreal : (k : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
  have hlt : ENNReal.ofReal (k : ℝ) < ENNReal.ofReal ((n : ℝ) + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal
  simpa [ENNReal.ofReal_natCast] using hlt

/-- If finite partial sums approach `L`, and each summand is approximated either by a small
complement or from below when the total is infinite, then the total sum tends to `L`. -/
private lemma tendsto_tsum_of_finset_approx
    {κ : ℕ → Type*} [∀ n, Countable (κ n)]
    (a : (n : ℕ) → κ n → ℝ≥0∞) (s : ∀ n, Finset (κ n)) {L : ℝ≥0∞}
    {ε N : ℕ → ℝ≥0∞}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : Tendsto N atTop (𝓝 ∞))
    (hV : Tendsto (fun n => ∑ j ∈ s n, a n j) atTop (𝓝 L))
    (happrox : ∀ n,
      (∑' j, a n j ≠ ∞ → ∀ u : Finset (κ n), s n ⊆ u →
        ∑' j : {j // j ∉ u}, a n j ≤ ε n) ∧
      (∑' j, a n j = ∞ → N n ≤ ∑ j ∈ s n, a n j)) :
    Tendsto (fun n => ∑' j, a n j) atTop (𝓝 L) := by
  classical
  by_cases hLtop : L = ∞
  · have hVtop : Tendsto (fun n => ∑ j ∈ s n, a n j) atTop (𝓝 ∞) := by
      simpa only [hLtop] using hV
    simpa only [hLtop] using tendsto_nhds_top_mono hVtop
      (Eventually.of_forall fun n => ENNReal.sum_le_tsum (s n))
  · obtain ⟨b, hLb, hbtop⟩ := exists_between (lt_top_iff_ne_top.mpr hLtop)
    have hVlt : ∀ᶠ n in atTop, (∑ j ∈ s n, a n j) < b :=
      (tendsto_order.mp hV).2 b hLb
    have hNgt : ∀ᶠ n in atTop, b < N n :=
      (tendsto_order.mp hN).1 b hbtop
    have hUfin : ∀ᶠ n in atTop, ∑' j, a n j ≠ ∞ := by
      filter_upwards [hVlt, hNgt] with n hVn hNn hU
      have hle : N n ≤ ∑ j ∈ s n, a n j := (happrox n).2 hU
      exact (lt_irrefl b (lt_of_lt_of_le hNn (hle.trans hVn.le))).elim
    let W : ℕ → ℝ≥0∞ := fun n => ∑' j : {j // j ∉ s n}, a n j
    have hW : Tendsto W atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε ?_ ?_
      · exact Eventually.of_forall fun _ => zero_le
      · filter_upwards [hUfin] with n hn
        exact (happrox n).1 hn (s n) subset_rfl
    have hsplit : ∀ n, (∑ j ∈ s n, a n j) + W n = ∑' j, a n j := by
      intro n
      have h := ENNReal.sum_add_tsum_compl (s n) (a n)
      rw [← tsum_compl_eq_set (s n) (a n)] at h
      exact h
    have hsum : Tendsto (fun n => (∑ j ∈ s n, a n j) + W n) atTop (𝓝 (L + 0)) :=
      hV.add hW
    rw [add_zero] at hsum
    exact Tendsto.congr' (Eventually.of_forall fun n => hsplit n) hsum

/-- Weak convergence of extended row-sum laws to `ρ.map extVec` is equivalent to convergence in
distribution of the extended sums to the push-forward of `ρ`. -/
private lemma tendsto_probabilityMeasure_map_extVec_of_tid
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → Fin d → EReal} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : Measurable Z)
    (h : TendstoInDistribution X atTop (fun ω ↦ extVec (Z ω)) (fun _ ↦ P) P') :
    let ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨P'.map Z, inferInstance⟩
    Tendsto (fun n ↦ (⟨P.map (X n), inferInstance⟩ : ProbabilityMeasure (Fin d → EReal)))
      atTop (𝓝 (ρ.map extVec) : Filter (ProbabilityMeasure (Fin d → EReal))) := by
  intro ρ
  let ρ' : ProbabilityMeasure (Fin d → EReal) :=
    ⟨P'.map (fun ω ↦ extVec (Z ω)), inferInstance⟩
  have hρ : ρ.map extVec = ρ' := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk, ρ, ρ']
    exact Measure.map_map measurable_extVec hZ
  rw [hρ]
  exact h.tendsto

/-- From convergence in distribution of the `extVec`-image of finite sums to a Euclidean law
`ρ`, recover convergence in distribution of the finite sums to `Z` under `P'`. -/
private lemma tendstoInDistribution_of_extVec_tid
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    {s : ∀ n, Finset (ι n)} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : Measurable Z)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ ∑ j ∈ s n, ξ n j ω) P)
    (ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (h : TendstoInDistribution (fun n ω ↦ extVec (∑ j ∈ s n, ξ n j ω))
      atTop extVec (fun _ ↦ P) (ρ : Measure (EuclideanSpace ℝ (Fin d))))
    (hρ : ρ.map extVec = ⟨P'.map (fun ω ↦ extVec (Z ω)), inferInstance⟩) :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ s n, ξ n j ω) atTop Z (fun _ ↦ P) P' := by
  have h' : TendstoInDistribution (fun n ω ↦ extVec (∑ j ∈ s n, ξ n j ω))
      atTop (fun ω ↦ extVec (Z ω)) (fun _ ↦ P) P' := by
    refine ⟨fun n ↦ measurable_extVec.comp_aemeasurable (hmeas n),
      measurable_extVec.comp_aemeasurable hZ.aemeasurable, ?_⟩
    rw [← hρ]
    exact h.tendsto
  exact (tendstoInDistribution_extVec_iff (l := atTop) (P := fun _ : ℕ ↦ P) (P' := P')
    (X := fun n ω ↦ ∑ j ∈ s n, ξ n j ω) (Z := Z)).mp h'

/-- Forward implication of the countable-row Theorem 7.14. -/
private lemma tendstoInDistribution_extSum_iff_forward
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d)
    {T : LevyTriple d} (hZ : Measurable Z) (hT : HasCharacteristics (P'.map Z) T)
    {h : ℝ} (hh : 0 < h) (hsphere : T.levy {x | ‖x‖ = h} = 0)
    (hTID : TendstoInDistribution (fun n ω ↦ extSum fun j ↦ ξ n j ω)
      atTop (fun ω ↦ extVec (Z ω)) (fun _ ↦ P) P') :
    TendstoPunctured (fun n ↦ Measure.sum fun j ↦ P.map (ξ n j)) atTop T.levy ∧
      (∀ i k : Fin d,
        (∀ᶠ n in atTop, Summable fun j ↦
          cov[{ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω i),
            {ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω k); P]) ∧
        Tendsto (fun n ↦ ∑' j,
          cov[{ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω i),
            {ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω k); P]) atTop
          (𝓝 (T.truncCov h i k))) ∧
      Tendsto (fun n ↦ extSum fun j ↦ truncMeanOf (ξ n j) P h) atTop
        (𝓝 (extVec (T.truncDrift h))) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let μ : (n : ℕ) → ι n → Measure E := fun n j ↦ P.map (ξ n j)
  let mean : (n : ℕ) → ι n → E := fun n j ↦ truncMeanOf (ξ n j) P h
  let A : (n : ℕ) → ι n → Set Ω := fun n j ↦ {ω | ‖ξ n j ω‖ ≤ h}
  let X : (n : ℕ) → ι n → Fin d → Ω → ℝ :=
    fun n j i ω ↦ (A n j).indicator (fun ω ↦ ξ n j ω i) ω
  let covT : (n : ℕ) → ι n → Fin d → Fin d → ℝ :=
    fun n j i k ↦ cov[X n j i, X n j k; P]
  have hX : ∀ n j, AEMeasurable (ξ n j) P := fun n j ↦ (hnull.measurable n j).aemeasurable
  have hRext : ∀ n, IsExtSumInProbability (ξ n) (fun ω ↦ extSum fun j ↦ ξ n j ω) P :=
    fun n ↦ isExtSumInProbability_extSum (hX n) (hpos n)
  obtain ⟨s0, hs0⟩ := exists_finset_extSubseqEquiv hX hRext
  have hAmeas : ∀ n j, MeasurableSet (A n j) := fun n j ↦
    measurableSet_le (hnull.measurable n j).norm measurable_const
  have hXmeas : ∀ n j i, AEStronglyMeasurable (X n j i) P := by
    intro n j i
    have hcoord : Measurable (fun ω ↦ ξ n j ω i) := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x i) := by
        simpa using PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
      exact hcont.measurable.comp (hnull.measurable n j)
    exact (hcoord.indicator (hAmeas n j)).aestronglyMeasurable
  have hX0 : ∀ n j i, ∀ᵐ ω ∂P, 0 ≤ X n j i ω := by
    intro n j i
    filter_upwards [hpos n j] with ω hω
    by_cases hm : ω ∈ A n j
    · rw [show X n j i ω = ξ n j ω i from Set.indicator_of_mem hm _]
      exact hω i
    · rw [show X n j i ω = 0 from Set.indicator_of_notMem hm _]
  have hXh : ∀ n j i, ∀ᵐ ω ∂P, X n j i ω ≤ h := by
    intro n j i
    filter_upwards [] with ω
    by_cases hm : ω ∈ A n j
    · rw [show X n j i ω = ξ n j ω i from Set.indicator_of_mem hm _]
      have hnorm : ‖ξ n j ω‖ ≤ h := hm
      have hcoord : ξ n j ω i ≤ ‖ξ n j ω‖ := by
        have habs : |ξ n j ω i| ≤ ‖ξ n j ω‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ n j ω) i
        exact (le_abs_self _).trans habs
      exact hcoord.trans hnorm
    · rw [show X n j i ω = 0 from Set.indicator_of_notMem hm _]
      exact hh.le
  have hXint_eq : ∀ n j i, ∫ ω, X n j i ω ∂P = mean n j i := by
    intro n j i
    have hint_vec : Integrable (ξ n j) (P.restrict (A n j)) := by
      refine Integrable.of_bound (hnull.measurable n j).aestronglyMeasurable (max h 0) ?_
      filter_upwards [ae_restrict_mem (hAmeas n j)] with ω hω
      exact hω.trans (le_max_left h 0)
    have hproj := ContinuousLinearMap.integral_comp_comm (L := EuclideanSpace.proj i) hint_vec
    have hcoord : (∫ ω in A n j, ξ n j ω ∂P) i = ∫ ω in A n j, ξ n j ω i ∂P := by
      simpa [EuclideanSpace.coe_proj] using hproj.symm
    calc
      ∫ ω, X n j i ω ∂P = ∫ ω in A n j, ξ n j ω i ∂P := by
        change ∫ ω, (A n j).indicator (fun ω ↦ ξ n j ω i) ω ∂P = _
        exact integral_indicator (hAmeas n j)
      _ = (∫ ω in A n j, ξ n j ω ∂P) i := hcoord.symm
      _ = mean n j i := rfl
  have hmean_nonneg : ∀ n j i, 0 ≤ mean n j i := by
    intro n j i
    rw [← hXint_eq n j i]
    exact integral_nonneg_of_ae (hX0 n j i)
  let ρ : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
  let ρ' : ProbabilityMeasure (Fin d → EReal) :=
    ⟨P'.map (fun ω ↦ extVec (Z ω)), inferInstance⟩
  have hρmap : ρ.map extVec = ρ' := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk, ρ, ρ']
    exact Measure.map_map measurable_extVec hZ
  have hfiniteTID : ∀ (s : ∀ n, Finset (ι n)), (∀ n, s0 n ⊆ s n) →
      TendstoInDistribution
        (fun n ω ↦ ∑ j : Fin (s n).card, ξ n ((s n).equivFin.symm j) ω)
        atTop Z (fun _ ↦ P) P' := by
    intro s hs
    have hweak : Tendsto
        (fun n ↦ (⟨P.map (fun ω ↦ extSum fun j ↦ ξ n j ω), inferInstance⟩ :
          ProbabilityMeasure (Fin d → EReal)))
        atTop (𝓝 (ρ.map extVec) : Filter (ProbabilityMeasure (Fin d → EReal))) :=
      tendsto_probabilityMeasure_map_extVec_of_tid hZ hTID
    have hweak_tid : TendstoInDistribution (fun n ω ↦ extSum fun j ↦ ξ n j ω)
        atTop extVec (fun _ ↦ P) (ρ : Measure E) := by
      refine ⟨fun n ↦ aemeasurable_extSum (hX n), measurable_extVec.aemeasurable, ?_⟩
      exact hweak
    have hweak_fin := (hs0 s hs id strictMono_id ρ).mp hweak_tid
    have hmeas_sum : ∀ n, AEMeasurable (fun ω ↦ ∑ j ∈ s n, ξ n j ω) P := fun n ↦
      (s n).aemeasurable_fun_sum fun j _ ↦ hX n j
    have htid_s := tendstoInDistribution_of_extVec_tid hZ hmeas_sum ρ hweak_fin hρmap
    have heq : (fun n ω ↦ ∑ j : Fin (s n).card, ξ n ((s n).equivFin.symm j) ω) =
        (fun n ω ↦ ∑ j ∈ s n, ξ n j ω) := by
      funext n ω
      exact sum_equivFin_symm (s n) (fun j ↦ ξ n j ω)
    rwa [heq]
  let Pmean : (n : ℕ) → (Fin d) → Finset (ι n) → Prop := fun n i s ↦
    ((∑' j, ENNReal.ofReal (mean n j i)) ≠ ∞ →
        ∀ u : Finset (ι n), s ⊆ u →
          ∑' j : {j // j ∉ u}, ENNReal.ofReal (mean n j i) ≤
            ENNReal.ofReal ((1 : ℝ) / (n + 1))) ∧
      ((∑' j, ENNReal.ofReal (mean n j i)) = ∞ →
        ENNReal.ofReal ((n : ℝ) + 1) ≤ ∑ j ∈ s, ENNReal.ofReal (mean n j i))
  have hexA : ∀ n, ∃ s : Finset (ι n), s0 n ⊆ s ∧ ∀ i : Fin d, Pmean n i s := by
    intro n
    have hmono : ∀ i s t, s ⊆ t → Pmean n i s → Pmean n i t := by
      intro i s t hst hPs
      refine ⟨fun hfin u hu ↦ hPs.1 hfin u (hst.trans hu), fun hinf ↦ ?_⟩
      exact (hPs.2 hinf).trans (Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ zero_le)
    have hhex : ∀ i (s₀ : Finset (ι n)), ∃ s, s₀ ⊆ s ∧ Pmean n i s := by
      intro i s₀
      exact exists_finset_approx_tsum (fun j ↦ ENNReal.ofReal (mean n j i)) s₀
        (ε := ENNReal.ofReal ((1 : ℝ) / (n + 1)))
        (N := ENNReal.ofReal ((n : ℝ) + 1))
        (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
    obtain ⟨s, hb, hP⟩ := exists_finset_all_of_monotone
      (Finset.univ : Finset (Fin d)) (s0 n) (Pmean n) hmono hhex
    exact ⟨s, hb, fun i ↦ hP i (Finset.mem_univ i)⟩
  choose sA hs0A hmeanApprox using hexA
  have hfin_sA := (finite_subrow_tendstoInDistribution_iff hnull hpos hZ hT hh hsphere sA).mp
    (hfiniteTID sA hs0A)
  have hdrift_sA : Tendsto (fun n ↦ ∑ j ∈ sA n, mean n j) atTop
      (𝓝 (T.truncDrift h)) := by
    refine hfin_sA.2.2.congr fun n ↦ ?_
    rw [← sum_equivFin_symm (sA n) (fun j ↦ mean n j)]
    rfl
  have hdrift_coord : ∀ i : Fin d,
      Tendsto (fun n ↦ ∑ j ∈ sA n, mean n j i) atTop (𝓝 (T.truncDrift h i)) := by
    intro i
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := by
      simpa using PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
    have hsum_coord : ∀ n, (∑ j ∈ sA n, mean n j) i = ∑ j ∈ sA n, mean n j i := by
      intro n
      have h := WithLp.ofLp_sum 2 (Fin d → ℝ) (sA n) (fun j ↦ mean n j)
      simpa only [Finset.sum_apply] using congrFun h i
    have hcomp := (hcont.tendsto (T.truncDrift h)).comp hdrift_sA
    simpa only [Function.comp_def] using
      Tendsto.congr' (Eventually.of_forall fun n ↦ hsum_coord n) hcomp
  have hU_to_ofReal : ∀ i : Fin d,
      Tendsto (fun n ↦ ∑' j, ENNReal.ofReal (mean n j i)) atTop
        (𝓝 (ENNReal.ofReal (T.truncDrift h i))) := by
    intro i
    have hV : Tendsto (fun n ↦ ∑ j ∈ sA n, ENNReal.ofReal (mean n j i)) atTop
        (𝓝 (ENNReal.ofReal (T.truncDrift h i))) := by
      have hof := (ENNReal.continuous_ofReal.tendsto (T.truncDrift h i)).comp (hdrift_coord i)
      refine Tendsto.congr' (Eventually.of_forall fun n ↦ ?_) hof
      exact ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hmean_nonneg n j i)
    exact tendsto_tsum_of_finset_approx
      (fun n j ↦ ENNReal.ofReal (mean n j i)) sA
      tendsto_ennreal_one_div_add_one_zero tendsto_ennreal_ofReal_add_one_atTop hV
      (fun n ↦ hmeanApprox n i)
  have hU_fin : ∀ i : Fin d, ∀ᶠ n in atTop, ∑' j, ENNReal.ofReal (mean n j i) ≠ ∞ := by
    intro i
    have hlt : ∀ᶠ n in atTop, (∑' j, ENNReal.ofReal (mean n j i)) < ∞ :=
      (tendsto_order.mp (hU_to_ofReal i)).2 ∞
        (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
    filter_upwards [hlt] with n hn
    exact ne_of_lt hn
  have hdrift_nonneg : ∀ i : Fin d, 0 ≤ T.truncDrift h i := by
    intro i
    exact ge_of_tendsto' (hdrift_coord i) fun n ↦
      Finset.sum_nonneg fun j _ ↦ hmean_nonneg n j i
  have hfull_mean : Tendsto (fun n ↦ extSum fun j ↦ mean n j) atTop
      (𝓝 (extVec (T.truncDrift h))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hcoe := (continuous_coe_ennreal_ereal.tendsto
      (ENNReal.ofReal (T.truncDrift h i))).comp (hU_to_ofReal i)
    have hlim : ((ENNReal.ofReal (T.truncDrift h i) : ℝ≥0∞) : EReal) =
        (T.truncDrift h i : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (hdrift_nonneg i)]
    rw [hlim] at hcoe
    simpa only [Function.comp_def, extSum, extVec] using hcoe
  have hU_fin_all : ∀ᶠ n in atTop, ∀ i : Fin d,
      ∑' j, ENNReal.ofReal (mean n j i) ≠ ∞ :=
    Filter.eventually_all.mpr hU_fin
  have hmean_summable : ∀ n, (∀ i : Fin d, ∑' j, ENNReal.ofReal (mean n j i) ≠ ∞) →
      ∀ i : Fin d, Summable (fun j ↦ mean n j i) := by
    intro n hn i
    have h := ENNReal.summable_toReal (hn i)
    have heq : (fun j ↦ (ENNReal.ofReal (mean n j i)).toReal) =
        (fun j ↦ mean n j i) := by
      funext j
      exact ENNReal.toReal_ofReal (hmean_nonneg n j i)
    simpa [heq] using h
  have hcov_summable : ∀ n, (∀ i : Fin d, ∑' j, ENNReal.ofReal (mean n j i) ≠ ∞) →
      ∀ i k : Fin d, Summable (fun j ↦ covT n j i k) := by
    intro n hn i k
    have hg : Summable (fun j ↦ 2 * h * mean n j i) :=
      (hmean_summable n hn i).mul_left (2 * h)
    refine Summable.of_norm_bounded hg ?_
    intro j
    have hbound := abs_covariance_le_of_ae_bounds (P := P) (X := X n j i) (Y := X n j k)
      hh.le (hXmeas n j i) (hXmeas n j k) (hX0 n j i) (hX0 n j k)
      (hXh n j i) (hXh n j k)
    rw [hXint_eq n j i] at hbound
    simpa [covT, Real.norm_eq_abs] using hbound
  let Pcov : (n : ℕ) → (Fin d × Fin d) → Finset (ι n) → Prop := fun n p s ↦
    ∀ u : Finset (ι n), s ⊆ u →
      |(∑' j, covT n j p.1 p.2) - ∑ j ∈ u, covT n j p.1 p.2| ≤ (1 : ℝ) / (n + 1)
  have hexCov : ∀ n, ∃ s, sA n ⊆ s ∧
      ((∀ i : Fin d, ∑' j, ENNReal.ofReal (mean n j i) ≠ ∞) →
        ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)), Pcov n p s) := by
    intro n
    by_cases hn : ∀ i : Fin d, ∑' j, ENNReal.ofReal (mean n j i) ≠ ∞
    · have hmono : ∀ p s t, s ⊆ t → Pcov n p s → Pcov n p t := by
        intro p s t hst hPs u htu
        exact hPs u (hst.trans htu)
      have hhex : ∀ p (s₀ : Finset (ι n)), ∃ s, s₀ ⊆ s ∧ Pcov n p s := by
        intro p s₀
        exact exists_finset_forall_superset_abs_tsum_sub_le
          (hcov_summable n hn p.1 p.2) s₀ (by positivity)
      obtain ⟨s, hb, hP⟩ := exists_finset_all_of_monotone
        (Finset.univ : Finset (Fin d × Fin d)) (sA n) (Pcov n) hmono hhex
      refine ⟨s, hb, ?_⟩
      intro _ p hp
      exact hP p hp
    · refine ⟨sA n, subset_rfl, ?_⟩
      intro h
      exact (hn h).elim
  choose sCov hsACov hcovApprox using hexCov
  have hs0Cov : ∀ n, s0 n ⊆ sCov n := fun n ↦ (hs0A n).trans (hsACov n)
  have hcov_sCov : Tendsto (fun n ↦ fun i k ↦ ∑ j ∈ sCov n, covT n j i k) atTop
      (𝓝 (T.truncCov h)) := by
    have hfin_sCov := (finite_subrow_tendstoInDistribution_iff
      hnull hpos hZ hT hh hsphere sCov).mp (hfiniteTID sCov hs0Cov)
    refine hfin_sCov.2.1.congr fun n ↦ ?_
    funext i k
    rw [← sum_equivFin_symm (sCov n) (fun j ↦ covT n j i k)]
  have hcov_ev : ∀ i k : Fin d,
      (∀ᶠ n in atTop, Summable fun j ↦ covT n j i k) ∧
        Tendsto (fun n ↦ ∑' j, covT n j i k) atTop (𝓝 (T.truncCov h i k)) := by
    intro i k
    constructor
    · filter_upwards [hU_fin_all] with n hn
      exact hcov_summable n hn i k
    · have hcoordCov : Tendsto (fun n ↦ ∑ j ∈ sCov n, covT n j i k) atTop
          (𝓝 (T.truncCov h i k)) := by
        have h1 : Tendsto (fun n ↦ fun k ↦ ∑ j ∈ sCov n, covT n j i k) atTop
            (𝓝 (fun k ↦ T.truncCov h i k)) := by
          simpa using tendsto_pi_nhds.mp hcov_sCov i
        have h2 := tendsto_pi_nhds.mp h1 k
        simpa using h2
      let diff : ℕ → ℝ := fun n ↦
        (∑' j, covT n j i k) - ∑ j ∈ sCov n, covT n j i k
      have hdiff_small : ∀ᶠ n in atTop, |diff n| ≤ (1 : ℝ) / (n + 1) := by
        filter_upwards [hU_fin_all] with n hn
        exact (hcovApprox n hn (i, k) (Finset.mem_univ _)) (sCov n) subset_rfl
      have hdiff0 : Tendsto diff atTop (𝓝 0) := by
        have habs0 : Tendsto (fun n ↦ |diff n|) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            tendsto_one_div_add_atTop_nhds_zero_nat
            (Eventually.of_forall fun n ↦ abs_nonneg (diff n)) hdiff_small
        simpa only [Function.comp_def] using (tendsto_zero_iff_abs_tendsto_zero diff).mpr habs0
      have hsum := hcoordCov.add hdiff0
      rw [add_zero] at hsum
      have hsplit : ∀ n, (∑ j ∈ sCov n, covT n j i k) + diff n = ∑' j, covT n j i k := by
        intro n
        dsimp [diff]
        ring
      exact Tendsto.congr' (Eventually.of_forall fun n ↦ hsplit n) hsum
  have hpunct : TendstoPunctured (fun n ↦ Measure.sum fun j ↦ μ n j) atTop T.levy := by
    intro f hf
    let aF : (n : ℕ) → ι n → ℝ≥0∞ :=
      fun n j ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(μ n j)
    have hexF : ∀ n, ∃ s, s0 n ⊆ s ∧
        (∑' j, aF n j ≠ ∞ → ∀ u : Finset (ι n), s ⊆ u →
          ∑' j : {j // j ∉ u}, aF n j ≤ ENNReal.ofReal ((1 : ℝ) / (n + 1))) ∧
        (∑' j, aF n j = ∞ →
          ENNReal.ofReal ((n : ℝ) + 1) ≤ ∑ j ∈ s, aF n j) := by
      intro n
      exact exists_finset_approx_tsum (aF n) (s0 n)
        (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
    choose sF hs0F hFapprox using hexF
    have hfin_sF := (finite_subrow_tendstoInDistribution_iff
      hnull hpos hZ hT hh hsphere sF).mp (hfiniteTID sF hs0F)
    have hVf : Tendsto (fun n ↦ ∑ j ∈ sF n, aF n j) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂T.levy)) := by
      have hfun := hfin_sF.1 f hf
      refine hfun.congr fun n ↦ ?_
      rw [lintegral_finsetSum_measure]
      exact sum_equivFin_symm (sF n) (aF n)
    have hfull := tendsto_tsum_of_finset_approx aF sF
      tendsto_ennreal_one_div_add_one_zero tendsto_ennreal_ofReal_add_one_atTop hVf
      hFapprox
    refine hfull.congr fun n ↦ ?_
    exact (lintegral_sum_measure (fun x ↦ ENNReal.ofReal (f x)) (fun j ↦ μ n j)).symm
  exact ⟨hpunct, hcov_ev, hfull_mean⟩

/-- Convergence in Euclidean space is equivalent to coordinatewise convergence. -/
private lemma euclidean_tendsto_of_coord_tendsto {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (h : ∀ i : Fin d, Tendsto (fun a ↦ f a i) l (𝓝 (x i))) :
    Tendsto f l (𝓝 x) := by
  have hpi : Tendsto (fun a ↦ fun i : Fin d ↦ f a i) l (𝓝 (fun i : Fin d ↦ x i)) :=
    tendsto_pi_nhds.mpr h
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have hcomp := (e.symm.continuous.tendsto (fun i : Fin d ↦ x i)).comp hpi
  simpa [e, PiLp.homeomorph, Function.comp_def, WithLp.toLp_ofLp] using hcomp

/-- Backward implication of the countable-row Theorem 7.14. -/
private lemma tendstoInDistribution_extSum_iff_backward
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d)
    {T : LevyTriple d} (hZ : Measurable Z) (hT : HasCharacteristics (P'.map Z) T)
    {h : ℝ} (hh : 0 < h) (hsphere : T.levy {x | ‖x‖ = h} = 0)
    (hpunct : TendstoPunctured (fun n ↦ Measure.sum fun j ↦ P.map (ξ n j)) atTop T.levy)
    (hcov : ∀ i k : Fin d,
      (∀ᶠ n in atTop, Summable fun j ↦
        cov[{ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω i),
          {ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω k); P]) ∧
      Tendsto (fun n ↦ ∑' j,
        cov[{ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω i),
          {ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω k); P]) atTop
        (𝓝 (T.truncCov h i k)))
    (hdrift : Tendsto (fun n ↦ extSum fun j ↦ truncMeanOf (ξ n j) P h) atTop
      (𝓝 (extVec (T.truncDrift h)))) :
    TendstoInDistribution (fun n ω ↦ extSum fun j ↦ ξ n j ω)
      atTop (fun ω ↦ extVec (Z ω)) (fun _ ↦ P) P' := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let μ : (n : ℕ) → ι n → Measure E := fun n j ↦ P.map (ξ n j)
  let mean : (n : ℕ) → ι n → E := fun n j ↦ truncMeanOf (ξ n j) P h
  let A : (n : ℕ) → ι n → Set Ω := fun n j ↦ {ω | ‖ξ n j ω‖ ≤ h}
  let X : (n : ℕ) → ι n → Fin d → Ω → ℝ :=
    fun n j i ω ↦ (A n j).indicator (fun ω ↦ ξ n j ω i) ω
  let covT : (n : ℕ) → ι n → Fin d → Fin d → ℝ :=
    fun n j i k ↦ cov[X n j i, X n j k; P]
  have hX : ∀ n j, AEMeasurable (ξ n j) P := fun n j ↦ (hnull.measurable n j).aemeasurable
  have hRext : ∀ n, IsExtSumInProbability (ξ n) (fun ω ↦ extSum fun j ↦ ξ n j ω) P :=
    fun n ↦ isExtSumInProbability_extSum (hX n) (hpos n)
  obtain ⟨s0, hs0⟩ := exists_finset_extSubseqEquiv hX hRext
  have hAmeas : ∀ n j, MeasurableSet (A n j) := fun n j ↦
    measurableSet_le (hnull.measurable n j).norm measurable_const
  have hXmeas : ∀ n j i, AEStronglyMeasurable (X n j i) P := by
    intro n j i
    have hcoord : Measurable (fun ω ↦ ξ n j ω i) := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x i) := by
        simpa using PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
      exact hcont.measurable.comp (hnull.measurable n j)
    exact (hcoord.indicator (hAmeas n j)).aestronglyMeasurable
  have hX0 : ∀ n j i, ∀ᵐ ω ∂P, 0 ≤ X n j i ω := by
    intro n j i
    filter_upwards [hpos n j] with ω hω
    by_cases hm : ω ∈ A n j
    · rw [show X n j i ω = ξ n j ω i from Set.indicator_of_mem hm _]
      exact hω i
    · rw [show X n j i ω = 0 from Set.indicator_of_notMem hm _]
  have hXh : ∀ n j i, ∀ᵐ ω ∂P, X n j i ω ≤ h := by
    intro n j i
    filter_upwards [] with ω
    by_cases hm : ω ∈ A n j
    · rw [show X n j i ω = ξ n j ω i from Set.indicator_of_mem hm _]
      have hnorm : ‖ξ n j ω‖ ≤ h := hm
      have hcoord : ξ n j ω i ≤ ‖ξ n j ω‖ := by
        have habs : |ξ n j ω i| ≤ ‖ξ n j ω‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ n j ω) i
        exact (le_abs_self _).trans habs
      exact hcoord.trans hnorm
    · rw [show X n j i ω = 0 from Set.indicator_of_notMem hm _]
      exact hh.le
  have hXint_eq : ∀ n j i, ∫ ω, X n j i ω ∂P = mean n j i := by
    intro n j i
    have hint_vec : Integrable (ξ n j) (P.restrict (A n j)) := by
      refine Integrable.of_bound (hnull.measurable n j).aestronglyMeasurable (max h 0) ?_
      filter_upwards [ae_restrict_mem (hAmeas n j)] with ω hω
      exact hω.trans (le_max_left h 0)
    have hproj := ContinuousLinearMap.integral_comp_comm (L := EuclideanSpace.proj i) hint_vec
    have hcoord : (∫ ω in A n j, ξ n j ω ∂P) i = ∫ ω in A n j, ξ n j ω i ∂P := by
      simpa [EuclideanSpace.coe_proj] using hproj.symm
    calc
      ∫ ω, X n j i ω ∂P = ∫ ω in A n j, ξ n j ω i ∂P := by
        change ∫ ω, (A n j).indicator (fun ω ↦ ξ n j ω i) ω ∂P = _
        exact integral_indicator (hAmeas n j)
      _ = (∫ ω in A n j, ξ n j ω ∂P) i := hcoord.symm
      _ = mean n j i := rfl
  have hmean_nonneg : ∀ n j i, 0 ≤ mean n j i := by
    intro n j i
    rw [← hXint_eq n j i]
    exact integral_nonneg_of_ae (hX0 n j i)
  let ρ : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
  let ρ' : ProbabilityMeasure (Fin d → EReal) :=
    ⟨P'.map (fun ω ↦ extVec (Z ω)), inferInstance⟩
  have hρmap : ρ.map extVec = ρ' := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk, ρ, ρ']
    exact Measure.map_map measurable_extVec hZ
  have hdrift_coord_EReal : ∀ i : Fin d,
      Tendsto (fun n ↦ ((∑' j, ENNReal.ofReal (mean n j i) : ℝ≥0∞) : EReal)) atTop
        (𝓝 ((T.truncDrift h i : ℝ) : EReal)) := by
    intro i
    have hpi := tendsto_pi_nhds.mp hdrift i
    simpa only [extSum, extVec] using hpi
  have hL_nonneg : ∀ i : Fin d, 0 ≤ T.truncDrift h i := by
    intro i
    have h0 : (0 : EReal) ≤ (T.truncDrift h i : EReal) := by
      refine ge_of_tendsto' (hdrift_coord_EReal i) fun n ↦ ?_
      exact EReal.coe_ennreal_nonneg _
    exact EReal.coe_nonneg.mp h0
  have hU_to_ofReal : ∀ i : Fin d,
      Tendsto (fun n ↦ ∑' j, ENNReal.ofReal (mean n j i)) atTop
        (𝓝 (ENNReal.ofReal (T.truncDrift h i))) := by
    intro i
    have hlim : ((ENNReal.ofReal (T.truncDrift h i) : ℝ≥0∞) : EReal) =
        (T.truncDrift h i : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (hL_nonneg i)]
    have h := hdrift_coord_EReal i
    rw [← hlim] at h
    exact EReal.tendsto_coe_ennreal.mp h
  have hU_fin : ∀ i : Fin d, ∀ᶠ n in atTop, ∑' j, ENNReal.ofReal (mean n j i) ≠ ∞ := by
    intro i
    have hlt : ∀ᶠ n in atTop, (∑' j, ENNReal.ofReal (mean n j i)) < ∞ :=
      (tendsto_order.mp (hU_to_ofReal i)).2 ∞
        (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
    filter_upwards [hlt] with n hn
    exact ne_of_lt hn
  have hU_fin_all : ∀ᶠ n in atTop, ∀ i : Fin d,
      ∑' j, ENNReal.ofReal (mean n j i) ≠ ∞ :=
    Filter.eventually_all.mpr hU_fin
  let Pmean : (n : ℕ) → (Fin d) → Finset (ι n) → Prop := fun n i s ↦
    ((∑' j, ENNReal.ofReal (mean n j i)) ≠ ∞ →
      ∀ u : Finset (ι n), s ⊆ u →
        ∑' j : {j // j ∉ u}, ENNReal.ofReal (mean n j i) ≤
          ENNReal.ofReal ((1 : ℝ) / (n + 1)))
  have hexMean : ∀ n, ∃ s : Finset (ι n), s0 n ⊆ s ∧ ∀ i : Fin d, Pmean n i s := by
    intro n
    have hmono : ∀ i s t, s ⊆ t → Pmean n i s → Pmean n i t := by
      intro i s t hst hPs hfin u hu
      exact hPs hfin u (hst.trans hu)
    have hhex : ∀ i (s₀ : Finset (ι n)), ∃ s, s₀ ⊆ s ∧ Pmean n i s := by
      intro i s₀
      obtain ⟨s, hb, hprop, _⟩ := exists_finset_approx_tsum
        (fun j ↦ ENNReal.ofReal (mean n j i)) s₀
        (ε := ENNReal.ofReal ((1 : ℝ) / (n + 1))) (N := 0)
        (ENNReal.ofReal_pos.mpr (by positivity)) (by simp)
      exact ⟨s, hb, hprop⟩
    obtain ⟨s, hb, hP⟩ := exists_finset_all_of_monotone
      (Finset.univ : Finset (Fin d)) (s0 n) (Pmean n) hmono hhex
    exact ⟨s, hb, fun i ↦ hP i (Finset.mem_univ i)⟩
  choose sMean hs0Mean hmeanApprox using hexMean
  have hcov_sum_all : ∀ᶠ n in atTop, ∀ i k : Fin d, Summable (fun j ↦ covT n j i k) :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun k ↦ (hcov i k).1
  let Pcov : (n : ℕ) → (Fin d × Fin d) → Finset (ι n) → Prop := fun n p s ↦
    (∀ i k : Fin d, Summable (fun j ↦ covT n j i k)) →
      ∀ u : Finset (ι n), s ⊆ u →
        |(∑' j, covT n j p.1 p.2) - ∑ j ∈ u, covT n j p.1 p.2| ≤ (1 : ℝ) / (n + 1)
  have hexCov : ∀ n, ∃ s, sMean n ⊆ s ∧
      ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)), Pcov n p s := by
    intro n
    have hmono : ∀ p s t, s ⊆ t → Pcov n p s → Pcov n p t := by
      intro p s t hst hPs hsum u htu
      exact hPs hsum u (hst.trans htu)
    have hhex : ∀ p (s₀ : Finset (ι n)), ∃ s, s₀ ⊆ s ∧ Pcov n p s := by
      intro p s₀
      by_cases hsum : ∀ i k : Fin d, Summable (fun j ↦ covT n j i k)
      · obtain ⟨s, hb, hprop⟩ := exists_finset_forall_superset_abs_tsum_sub_le
          (f := fun j ↦ covT n j p.1 p.2) (hsum p.1 p.2) s₀
          (ε := (1 : ℝ) / (n + 1)) (by positivity)
        exact ⟨s, hb, fun _ ↦ hprop⟩
      · exact ⟨s₀, subset_rfl, fun h ↦ (hsum h).elim⟩
    obtain ⟨s, hb, hP⟩ := exists_finset_all_of_monotone
      (Finset.univ : Finset (Fin d × Fin d)) (sMean n) (Pcov n) hmono hhex
    exact ⟨s, hb, fun p hp ↦ hP p hp⟩
  choose sCov hsMeanCov hcovApprox using hexCov
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦ nodeCutoff d m
  have hg_test : ∀ m : ℕ, IsPuncturedTest (g m) := fun m ↦ nodeCutoff_isPuncturedTest d m
  have hfin_g_target : ∀ m : ℕ, (∫⁻ x, ENNReal.ofReal (g m x) ∂T.levy) < ∞ := fun m ↦
    lintegral_nodeCutoff_lt_top d m T.isLevyMeasure
  let Q : ℕ → ℕ → Prop := fun n m ↦
    (∫⁻ x, ENNReal.ofReal (g m x) ∂(Measure.sum fun j ↦ μ n j)) < ∞
  have hQev : ∀ m : ℕ, ∀ᶠ n in atTop, Q n m := by
    intro m
    have hp := hpunct (g m) (hg_test m)
    exact (tendsto_order.mp hp).2 ∞ (lt_top_iff_ne_top.mpr (hfin_g_target m).ne)
  obtain ⟨mseq, hm_tend, hm_ev⟩ := exists_tendsto_atTop_eventually hQev
  let gval : (n : ℕ) → ι n → ℝ≥0∞ :=
    fun n j ↦ ∫⁻ x, ENNReal.ofReal (g (mseq n) x) ∂(μ n j)
  have hexG : ∀ n, ∃ s, sCov n ⊆ s ∧
      (Q n (mseq n) → ∀ u : Finset (ι n), s ⊆ u →
        ∑' j : {j // j ∉ u}, gval n j ≤ ENNReal.ofReal ((1 : ℝ) / (n + 1))) := by
    intro n
    by_cases hQn : Q n (mseq n)
    · have hfin_g : ∑' j, gval n j ≠ ∞ := by
        rw [← lintegral_sum_measure]
        exact ne_of_lt hQn
      obtain ⟨s, hb, hprop, _⟩ := exists_finset_approx_tsum (gval n) (sCov n)
        (ε := ENNReal.ofReal ((1 : ℝ) / (n + 1))) (N := 0)
        (ENNReal.ofReal_pos.mpr (by positivity)) (by simp)
      exact ⟨s, hb, fun _ u hu ↦ hprop hfin_g u hu⟩
    · exact ⟨sCov n, subset_rfl, fun h ↦ (hQn h).elim⟩
  choose sG hsCovG hGapprox using hexG
  have hsMeanG : ∀ n, sMean n ⊆ sG n := fun n ↦ (hsMeanCov n).trans (hsCovG n)
  have hs0G : ∀ n, s0 n ⊆ sG n := fun n ↦ (hs0Mean n).trans (hsMeanG n)
  have hsum_coord_G : ∀ n (i : Fin d),
      (∑ j ∈ sG n, mean n j) i = ∑ j ∈ sG n, mean n j i := by
    intro n i
    have h := WithLp.ofLp_sum 2 (Fin d → ℝ) (sG n) (fun j ↦ mean n j)
    simpa only [Finset.sum_apply] using congrFun h i
  have hdrift_coord_G : ∀ i : Fin d,
      Tendsto (fun n ↦ (∑ j ∈ sG n, mean n j) i) atTop (𝓝 (T.truncDrift h i)) := by
    intro i
    let V : ℕ → ℝ≥0∞ := fun n ↦ ∑ j ∈ sG n, ENNReal.ofReal (mean n j i)
    let W : ℕ → ℝ≥0∞ := fun n ↦
      ∑' j : {j // j ∉ sG n}, ENNReal.ofReal (mean n j i)
    have hVleU : ∀ᶠ n in atTop, V n ≤ ∑' j, ENNReal.ofReal (mean n j i) :=
      Eventually.of_forall fun n ↦ ENNReal.sum_le_tsum (sG n)
    have hsplit : ∀ n, V n + W n = ∑' j, ENNReal.ofReal (mean n j i) := by
      intro n
      have h := ENNReal.sum_add_tsum_compl (sG n) (fun j ↦ ENNReal.ofReal (mean n j i))
      rw [← tsum_compl_eq_set (sG n) (fun j ↦ ENNReal.ofReal (mean n j i))] at h
      exact h
    have hUleVW : ∀ᶠ n in atTop,
        (∑' j, ENNReal.ofReal (mean n j i)) ≤ V n + W n :=
      Eventually.of_forall fun n ↦ (hsplit n).ge
    have hWsmall : ∀ᶠ n in atTop, W n ≤ ENNReal.ofReal ((1 : ℝ) / (n + 1)) := by
      filter_upwards [hU_fin_all] with n hn
      exact hmeanApprox n i (hn i) (sG n) (hsMeanG n)
    have hW0 : Tendsto W atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_ennreal_one_div_add_one_zero
        (Eventually.of_forall fun _ ↦ zero_le) hWsmall
    have hVenn : Tendsto V atTop (𝓝 (ENNReal.ofReal (T.truncDrift h i))) :=
      tendsto_of_tendsto_of_le_add hVleU hUleVW (hU_to_ofReal i) hW0
    have hVeq : ∀ n, V n = ENNReal.ofReal (∑ j ∈ sG n, mean n j i) := by
      intro n
      exact (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hmean_nonneg n j i).symm
    have hVtoReal : Tendsto (fun n ↦ (V n).toReal) atTop (𝓝 (T.truncDrift h i)) := by
      have hto := (ENNReal.tendsto_toReal
        (a := ENNReal.ofReal (T.truncDrift h i)) ENNReal.ofReal_ne_top).comp hVenn
      have hlim : (ENNReal.ofReal (T.truncDrift h i)).toReal = T.truncDrift h i :=
        ENNReal.toReal_ofReal (hL_nonneg i)
      rw [hlim] at hto
      exact hto
    have hEq : (fun n ↦ (V n).toReal) = fun n ↦ ∑ j ∈ sG n, mean n j i := by
      funext n
      rw [hVeq n, ENNReal.toReal_ofReal
        (Finset.sum_nonneg fun j _ ↦ hmean_nonneg n j i)]
    have hreal : Tendsto (fun n ↦ ∑ j ∈ sG n, mean n j i) atTop
        (𝓝 (T.truncDrift h i)) := by
      simpa [hEq] using hVtoReal
    refine Tendsto.congr' (Eventually.of_forall fun n ↦ ?_) hreal
    exact (hsum_coord_G n i).symm
  have hdrift_G : Tendsto (fun n ↦ ∑ j ∈ sG n, mean n j) atTop
      (𝓝 (T.truncDrift h)) :=
    euclidean_tendsto_of_coord_tendsto hdrift_coord_G
  have hcov_G_coord : ∀ i k : Fin d,
      Tendsto (fun n ↦ ∑ j ∈ sG n, covT n j i k) atTop (𝓝 (T.truncCov h i k)) := by
    intro i k
    have hfull := (hcov i k).2
    let diff : ℕ → ℝ := fun n ↦
      (∑' j, covT n j i k) - ∑ j ∈ sG n, covT n j i k
    have hdiff_small : ∀ᶠ n in atTop, |diff n| ≤ (1 : ℝ) / (n + 1) := by
      filter_upwards [hcov_sum_all] with n hn
      exact hcovApprox n (i, k) (Finset.mem_univ _) hn (sG n) (hsCovG n)
    have hdiff0 : Tendsto diff atTop (𝓝 0) := by
      have habs0 : Tendsto (fun n ↦ |diff n|) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat
          (Eventually.of_forall fun n ↦ abs_nonneg (diff n)) hdiff_small
      simpa only [Function.comp_def] using
        (tendsto_zero_iff_abs_tendsto_zero diff).mpr habs0
    have hsub := hfull.sub hdiff0
    rw [sub_zero] at hsub
    have hEq : ∀ n, (∑' j, covT n j i k) - diff n = ∑ j ∈ sG n, covT n j i k := by
      intro n
      dsimp [diff]
      ring
    exact Tendsto.congr' (Eventually.of_forall hEq) hsub
  have hcov_G : Tendsto (fun n ↦ fun i k ↦ ∑ j ∈ sG n, covT n j i k) atTop
      (𝓝 (T.truncCov h)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    simpa using hcov_G_coord i k
  have hpunct_G : TendstoPunctured
      (fun n ↦ ∑ j : Fin (sG n).card, P.map (ξ n ((sG n).equivFin.symm j))) atTop T.levy := by
    intro f hf
    obtain ⟨M, hM0, hM⟩ := bounded_of_puncturedTest hf
    obtain ⟨δ, hδ, hfzero⟩ := exists_pos_norm_lt_eq_zero_of_puncturedTest hf
    have hb_le : ∀ᶠ n in atTop, (1 : ℝ) / (mseq n + 1) ≤ δ := by
      have hsmall : Tendsto (fun n ↦ (1 : ℝ) / (mseq n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hm_tend
      exact hsmall.eventually (Iic_mem_nhds hδ)
    have hbound_f : ∀ᶠ n in atTop, ∀ x : E, f x ≤ M * g (mseq n) x := by
      filter_upwards [hb_le] with n hn x
      by_cases hx : ‖x‖ < (1 : ℝ) / (mseq n + 1)
      · rw [hfzero x (lt_of_lt_of_le hx hn)]
        exact mul_nonneg hM0 (nodeCutoff_nonneg d (mseq n) x)
      · dsimp only [g]
        rw [nodeCutoff_eq_one_of_norm_ge (le_of_not_gt hx), mul_one]
        exact (le_abs_self _).trans (hM x)
    let aF : (n : ℕ) → ι n → ℝ≥0∞ :=
      fun n j ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(μ n j)
    let Wf : ℕ → ℝ≥0∞ := fun n ↦ ∑' j : {j // j ∉ sG n}, aF n j
    have hpoint (n : ℕ) (hn : ∀ x : E, f x ≤ M * g (mseq n) x)
        (x : E) : ENNReal.ofReal (f x) ≤
          ENNReal.ofReal M * ENNReal.ofReal (g (mseq n) x) := by
      rw [← ENNReal.ofReal_mul hM0]
      exact ENNReal.ofReal_le_ofReal (hn x)
    have hWf_le : ∀ᶠ n in atTop, Wf n ≤
        ENNReal.ofReal M * ENNReal.ofReal ((1 : ℝ) / (n + 1)) := by
      filter_upwards [hbound_f, hm_ev, hU_fin_all] with n hbn hQn _
      have hcompG : ∑' j : {j // j ∉ sG n}, gval n j ≤
          ENNReal.ofReal ((1 : ℝ) / (n + 1)) :=
        hGapprox n hQn (sG n) subset_rfl
      calc
        Wf n = ∑' j : {j // j ∉ sG n}, aF n j := rfl
        _ ≤ ∑' j : {j // j ∉ sG n}, ENNReal.ofReal M * gval n j := by
          refine ENNReal.tsum_le_tsum fun j ↦ ?_
          calc
            aF n j = ∫⁻ x, ENNReal.ofReal (f x) ∂(μ n j) := rfl
            _ ≤ ∫⁻ x, ENNReal.ofReal M * ENNReal.ofReal (g (mseq n) x) ∂(μ n j) :=
              lintegral_mono fun x ↦ hpoint n hbn x
            _ = ENNReal.ofReal M * gval n j :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal M * ∑' j : {j // j ∉ sG n}, gval n j :=
          ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal ((1 : ℝ) / (n + 1)) := by
          gcongr
    have hsmallM : Tendsto (fun n : ℕ ↦ ENNReal.ofReal M * ENNReal.ofReal ((1 : ℝ) / (n + 1)))
        atTop (𝓝 0) := by
      have hcont : Continuous fun x : ℝ≥0∞ ↦ ENNReal.ofReal M * x :=
        ENNReal.continuous_const_mul ENNReal.ofReal_ne_top
      have h := hcont.tendsto 0 |>.comp tendsto_ennreal_one_div_add_one_zero
      simpa only [Function.comp_def, mul_zero] using h
    have hWf0 : Tendsto Wf atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmallM
        (Eventually.of_forall fun _ ↦ zero_le) hWf_le
    have hUf : Tendsto (fun n ↦ ∑' j, aF n j) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂T.levy)) := by
      have hp := hpunct f hf
      exact Tendsto.congr' (Eventually.of_forall fun n ↦
        lintegral_sum_measure (fun x ↦ ENNReal.ofReal (f x)) (fun j ↦ μ n j)) hp
    let Vf : ℕ → ℝ≥0∞ := fun n ↦ ∑ j ∈ sG n, aF n j
    have hVfleU : ∀ᶠ n in atTop, Vf n ≤ ∑' j, aF n j :=
      Eventually.of_forall fun n ↦ ENNReal.sum_le_tsum (sG n)
    have hsplitF : ∀ n, Vf n + Wf n = ∑' j, aF n j := by
      intro n
      have h := ENNReal.sum_add_tsum_compl (sG n) (aF n)
      rw [← tsum_compl_eq_set (sG n) (aF n)] at h
      exact h
    have hUfleVW : ∀ᶠ n in atTop, (∑' j, aF n j) ≤ Vf n + Wf n :=
      Eventually.of_forall fun n ↦ (hsplitF n).ge
    have hVf : Tendsto Vf atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂T.levy)) :=
      tendsto_of_tendsto_of_le_add hVfleU hUfleVW hUf hWf0
    refine Tendsto.congr (fun n ↦ ?_) hVf
    dsimp only [Vf, aF, μ]
    rw [lintegral_finsetSum_measure]
    exact (sum_equivFin_symm (sG n)
      (fun j ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(P.map (ξ n j)))).symm
  have hcov_fin : Tendsto (fun n ↦ fun i k ↦ ∑ j : Fin (sG n).card,
      cov[fun ω ↦ {ω | ‖ξ n ((sG n).equivFin.symm j) ω‖ ≤ h}.indicator
            (fun ω ↦ ξ n ((sG n).equivFin.symm j) ω i) ω,
        fun ω ↦ {ω | ‖ξ n ((sG n).equivFin.symm j) ω‖ ≤ h}.indicator
            (fun ω ↦ ξ n ((sG n).equivFin.symm j) ω k) ω; P]) atTop
        (𝓝 (T.truncCov h)) := by
    have hEq : (fun n ↦ fun i k ↦ ∑ j ∈ sG n, covT n j i k) =
        (fun n ↦ fun i k ↦ ∑ j : Fin (sG n).card,
          cov[fun ω ↦ {ω | ‖ξ n ((sG n).equivFin.symm j) ω‖ ≤ h}.indicator
                (fun ω ↦ ξ n ((sG n).equivFin.symm j) ω i) ω,
            fun ω ↦ {ω | ‖ξ n ((sG n).equivFin.symm j) ω‖ ≤ h}.indicator
                (fun ω ↦ ξ n ((sG n).equivFin.symm j) ω k) ω; P]) := by
      funext n i k
      rw [sum_equivFin_symm (sG n) (fun j ↦ covT n j i k)]
    rwa [hEq] at hcov_G
  have hdrift_fin : Tendsto (fun n ↦ ∑ j : Fin (sG n).card,
      ∫ ω in {ω | ‖ξ n ((sG n).equivFin.symm j) ω‖ ≤ h},
        ξ n ((sG n).equivFin.symm j) ω ∂P) atTop (𝓝 (T.truncDrift h)) := by
    have hEq : (fun n ↦ ∑ j ∈ sG n, mean n j) =
        (fun n ↦ ∑ j : Fin (sG n).card,
          ∫ ω in {ω | ‖ξ n ((sG n).equivFin.symm j) ω‖ ≤ h},
            ξ n ((sG n).equivFin.symm j) ω ∂P) := by
      funext n
      exact (sum_equivFin_symm (sG n) (fun j ↦ mean n j)).symm
    rwa [hEq] at hdrift_G
  have hTID_fin := (finite_subrow_tendstoInDistribution_iff hnull hpos hZ hT hh hsphere sG).mpr
    ⟨hpunct_G, hcov_fin, hdrift_fin⟩
  have hTID_sum : TendstoInDistribution (fun n ω ↦ ∑ j ∈ sG n, ξ n j ω)
      atTop Z (fun _ ↦ P) P' := by
    have heq : (fun n ω ↦ ∑ j : Fin (sG n).card, ξ n ((sG n).equivFin.symm j) ω) =
        (fun n ω ↦ ∑ j ∈ sG n, ξ n j ω) := by
      funext n ω
      exact sum_equivFin_symm (sG n) (fun j ↦ ξ n j ω)
    rwa [heq] at hTID_fin
  have h_ext_sG : TendstoInDistribution (fun n ω ↦ extVec (∑ j ∈ sG n, ξ n j ω))
      atTop (fun ω ↦ extVec (Z ω)) (fun _ ↦ P) P' :=
    (tendstoInDistribution_extVec_iff (l := atTop) (P := fun _ : ℕ ↦ P) (P' := P')
      (X := fun n ω ↦ ∑ j ∈ sG n, ξ n j ω) (Z := Z)).mpr hTID_sum
  have hweak : Tendsto
      (fun n ↦ (⟨P.map (fun ω ↦ extVec (∑ j ∈ sG n, ξ n j ω)), inferInstance⟩ :
        ProbabilityMeasure (Fin d → EReal)))
      atTop (𝓝 (ρ.map extVec) : Filter (ProbabilityMeasure (Fin d → EReal))) := by
    have h := h_ext_sG.tendsto
    rw [hρmap]
    exact h
  have hweak_tid : TendstoInDistribution (fun n ω ↦ extVec (∑ j ∈ sG n, ξ n j ω))
      atTop extVec (fun _ ↦ P) (ρ : Measure E) := by
    refine ⟨fun n ↦ measurable_extVec.comp_aemeasurable
      ((sG n).aemeasurable_fun_sum fun j _ ↦ hX n j), measurable_extVec.aemeasurable, ?_⟩
    exact hweak
  have hweak_extsum := (hs0 sG hs0G id strictMono_id ρ).mpr hweak_tid
  refine ⟨fun n ↦ aemeasurable_extSum (hX n), measurable_extVec.comp_aemeasurable hZ.aemeasurable, ?_⟩
  have htarget : Tendsto
      (fun n ↦ (⟨P.map (fun ω ↦ extSum fun j ↦ ξ n j ω), inferInstance⟩ :
        ProbabilityMeasure (Fin d → EReal)))
      atTop (𝓝 (ρ.map extVec) : Filter (ProbabilityMeasure (Fin d → EReal))) :=
    hweak_extsum.tendsto
  rw [hρmap] at htarget
  exact htarget

/-- [kallenberg2021], Theorem 7.14, countable rows: convergence of the row sums of a null array in
the nonnegative orthant to an infinitely divisible vector. The covariances of the truncated terms
are absolutely summable for large `n`, and the truncated means are summed in `[0, ∞]`. -/
theorem tendstoInDistribution_extSum_iff
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) {T : LevyTriple d} (hZ : Measurable Z)
    (hT : HasCharacteristics (P'.map Z) T) {h : ℝ} (hh : 0 < h)
    (hsphere : T.levy {x | ‖x‖ = h} = 0) :
    TendstoInDistribution (fun n ω ↦ extSum fun j ↦ ξ n j ω) atTop (fun ω ↦ extVec (Z ω))
        (fun _ ↦ P) P' ↔
      TendstoPunctured (fun n ↦ Measure.sum fun j ↦ P.map (ξ n j)) atTop T.levy ∧
        (∀ i k, (∀ᶠ n in atTop, Summable fun j ↦
              cov[{ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω i),
                {ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω k); P]) ∧
            Tendsto (fun n ↦ ∑' j,
              cov[{ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω i),
                {ω | ‖ξ n j ω‖ ≤ h}.indicator (fun ω ↦ ξ n j ω k); P]) atTop
              (𝓝 (T.truncCov h i k))) ∧
        Tendsto (fun n ↦ extSum fun j ↦ truncMeanOf (ξ n j) P h) atTop
          (𝓝 (extVec (T.truncDrift h))) := by
  constructor
  · exact tendstoInDistribution_extSum_iff_forward hnull hpos hZ hT hh hsphere
  · intro h
    exact tendstoInDistribution_extSum_iff_backward hnull hpos hZ hT hh hsphere h.1 h.2.1 h.2.2

end Kallenberg.Internal.InfinitelyDivisible.Countable
