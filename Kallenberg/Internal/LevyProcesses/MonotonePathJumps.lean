/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Internal.LevyProcesses.NonnegativeOrthant
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Paths with nondecreasing coordinates and their jumps

For a càdlàg path with increments in the nonnegative orthant, the sum of the jumps up to a fixed
time converges, and the path without its jumps is continuous with increments in the orthant.

* `integrableOn_jumpPointMeasure_Ioc_of_mono`: the convergence of the sum of the jumps.
* `candidateDrift`: a process without its jumps, as a measurable function of the paths.
* `exists_continuous_eq_candidateDrift`: for a process with independent increments, the process
  without its jumps is almost surely equal to a continuous function which is not random, since a
  nonnegative Gaussian variable is constant. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

section Basic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- A vector in the closed nonnegative orthant has norm at most the sum of its coordinates. -/
private theorem norm_le_sum_coord_of_mem_nonnegOrthant {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ nonnegOrthant d) : ‖v‖ ≤ ∑ i, v i := by
  have hsq : ∑ i, v i ^ 2 ≤ (∑ i, v i) ^ 2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i ↦ v i) (fun i _ ↦ hv i)
    simpa only [sq_abs] using h
  have hnorm_sq : ‖v‖ ^ 2 = ∑ i, v i ^ 2 := EuclideanSpace.real_norm_sq_eq v
  have hsum_nonneg : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ ↦ hv i
  nlinarith [norm_nonneg v, hnorm_sq, hsq, hsum_nonneg]

/-- There is a sequence of rationals whose nonnegative parts stay between `a` and a given `b`
and tend to `a` from the right. -/
private theorem exists_rat_seq_gt_tendsto_of_lt {a b : ℝ≥0} (hab : a < b) :
    ∃ q : ℕ → ℚ, (∀ n, a < Real.toNNReal (q n) ∧ Real.toNNReal (q n) < b) ∧
      Tendsto (fun n ↦ Real.toNNReal (q n)) atTop (𝓝[>] a) := by
  have hchoose : ∀ n : ℕ, ∃ q : ℚ, a < Real.toNNReal q ∧
      Real.toNNReal q < min b (a + (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) := by
    intro n
    have hpos : (0 : ℝ≥0) < (1 : ℝ≥0) / ((n : ℝ≥0) + 1) := by positivity
    have hlt : a < min b (a + (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) :=
      lt_min hab (lt_add_of_pos_right a hpos)
    obtain ⟨q, -, haq, hqb⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 hlt
    exact ⟨q, haq, hqb⟩
  choose q hq using hchoose
  refine ⟨q, fun n ↦ ?_, ?_⟩
  · exact ⟨(hq n).1, (hq n).2.trans_le (min_le_left _ _)⟩
  have hle : ∀ n, Real.toNNReal (q n) ≤ a + (1 : ℝ≥0) / ((n : ℝ≥0) + 1) :=
    fun n ↦ (hq n).2.le.trans (min_le_right _ _)
  have h1 : Tendsto (fun _ : ℕ ↦ a) atTop (𝓝 a) := tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hlim : Tendsto (fun n : ℕ ↦ a + (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 a) := by
    simpa using h1.add h2
  have hqlim : Tendsto (fun n ↦ Real.toNNReal (q n)) atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ (hq n).1.le) hle
  exact tendsto_nhdsWithin_iff.2 ⟨hqlim, .of_forall fun n ↦ (hq n).1⟩

/-- Let `Y` be a càdlàg version of a process `X` whose increments are almost surely in the
nonnegative orthant. Then almost surely all increments of `Y` are in the nonnegative orthant. -/
theorem ae_forall_sub_mem_nonnegOrthant_of_isVersion {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : IsVersion P X Y) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω)
    (hmono : ∀ s t, s ≤ t → ∀ᵐ ω ∂P, X t ω - X s ω ∈ nonnegOrthant d) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → Y t ω - Y s ω ∈ nonnegOrthant d := by
  have hrat : ∀ᵐ ω ∂P, ∀ q r : ℚ, Real.toNNReal q ≤ Real.toNNReal r →
      Y (Real.toNNReal r) ω - Y (Real.toNNReal q) ω ∈ nonnegOrthant d := by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro r
    by_cases hqr : Real.toNNReal q ≤ Real.toNNReal r
    · filter_upwards [hmono (Real.toNNReal q) (Real.toNNReal r) hqr,
        hXY (Real.toNNReal q), hXY (Real.toNNReal r)] with ω hm hq hr _
      simpa [hq, hr] using hm
    · exact .of_forall fun ω h ↦ (hqr h).elim
  filter_upwards [hrat, hcad] with ω hω hcadω
  intro s t hst
  rcases eq_or_ne s t with rfl | hne
  · simp [nonnegOrthant]
  have hst' : s < t := lt_of_le_of_ne hst hne
  obtain ⟨q, hqs, hqlim⟩ := exists_rat_seq_gt_tendsto_of_lt hst'
  obtain ⟨r, hrt, hrlim⟩ := exists_rat_seq_gt_tendsto_of_lt (lt_add_of_pos_right t zero_lt_one)
  have hq_le_r : ∀ n, Real.toNNReal (q n) ≤ Real.toNNReal (r n) := by
    intro n
    exact (hqs n).2.le.trans (hrt n).1.le
  have hqY : Tendsto (fun n ↦ Y (Real.toNNReal (q n)) ω) atTop (𝓝 (Y s ω)) :=
    ((hcadω.isRightContinuous s).tendsto).comp hqlim
  have hrY : Tendsto (fun n ↦ Y (Real.toNNReal (r n)) ω) atTop (𝓝 (Y t ω)) :=
    ((hcadω.isRightContinuous t).tendsto).comp hrlim
  have hlim : Tendsto (fun n ↦ Y (Real.toNNReal (r n)) ω - Y (Real.toNNReal (q n)) ω) atTop
      (𝓝 (Y t ω - Y s ω)) := hrY.sub hqY
  exact Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant.mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ hω (q n) (r n) (hq_le_r n))

/-- The jump of a path in the closed nonnegative orthant whose increments are in that orthant lies
in the orthant. -/
private theorem pathJump_mem_nonnegOrthant_of_monotone {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d) (t : ℝ≥0) :
    pathJump x t ∈ nonnegOrthant d := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [pathJump_zero_eq]
    simp [nonnegOrthant]
  have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
  have hlim : Tendsto (fun u ↦ x t - x u) (𝓝[<] t) (𝓝 (x t - Function.leftLim x t)) :=
    tendsto_const_nhds.sub (hx.tendsto_nhdsLT_leftLim t)
  have hev : ∀ᶠ u in 𝓝[<] t, x t - x u ∈ nonnegOrthant d := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hmono u t hu.le
  exact Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant.mem_of_tendsto hlim hev

/-- A nondecreasing real path has nonnegative jumps. -/
private theorem pathJump_nonneg_of_monotone {a : ℝ≥0 → ℝ} (ha : Monotone a) (t : ℝ≥0) :
    0 ≤ pathJump a t := by
  have h := ha.leftLim_le (le_refl t)
  simpa [pathJump, sub_nonneg] using h

/-- For a nondecreasing right-continuous real path, the sum of its jumps over a finite subset of
`(s, t]` is at most `a t - a s`. -/
private theorem sum_pathJump_le_of_monotone_Ioc {a : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) {s t : ℝ≥0} (hst : s ≤ t) (S : Finset ℝ≥0)
    (hS : ∀ u ∈ S, s < u ∧ u ≤ t) :
    ∑ u ∈ S, pathJump a u ≤ a t - a s := by
  let μ := pathMeasure a
  have hspec := Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc
  have hnonneg : ∀ u, 0 ≤ pathJump a u := fun u ↦ pathJump_nonneg_of_monotone ha u
  have hdisj : Set.PairwiseDisjoint (S : Set ℝ≥0) (fun x ↦ ({x} : Set ℝ≥0)) := by
    intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  have hunion : (⋃ x ∈ S, ({x} : Set ℝ≥0)) = (S : Set ℝ≥0) := by
    ext x; simp
  have hsum_eq : ∑ u ∈ S, μ {u} = μ (S : Set ℝ≥0) := by
    rw [← measure_biUnion_finset hdisj (fun x _ ↦ MeasurableSet.singleton x), hunion]
  have hsum_real : ∑ u ∈ S, pathJump a u = (∑ u ∈ S, μ {u}).toReal := by
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hspec.2.1 u, ENNReal.toReal_ofReal (hnonneg u)]
    · intro u _
      rw [hspec.2.1 u]
      exact ENNReal.ofReal_lt_top.ne
  have hsub : (S : Set ℝ≥0) ⊆ Set.Ioc s t := by
    intro u hu
    exact hS u (Finset.mem_coe.1 hu)
  have hfin : μ (Set.Ioc s t) ≠ ∞ := by
    rw [hspec.1 s t]
    simp
  calc
    ∑ u ∈ S, pathJump a u = (∑ u ∈ S, μ {u}).toReal := hsum_real
    _ = (μ (S : Set ℝ≥0)).toReal := by rw [hsum_eq]
    _ ≤ (μ (Set.Ioc s t)).toReal :=
      ENNReal.toReal_mono hfin (measure_mono hsub)
    _ = a t - a s := by
      rw [hspec.1 s t, ENNReal.toReal_ofReal (sub_nonneg.mpr (ha hst))]

/-- For a nondecreasing right-continuous real path, the sum of its jumps over any finite subset of
`[0, t]` is at most `a t - a 0`. -/
private theorem sum_pathJump_le_of_monotone {a : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) {t : ℝ≥0} (S : Finset ℝ≥0) (hS : ∀ s ∈ S, s ≤ t) :
    ∑ s ∈ S, pathJump a s ≤ a t - a 0 := by
  rw [← Finset.sum_erase S (pathJump_zero_eq a)]
  exact sum_pathJump_le_of_monotone_Ioc ha hrc zero_le _ fun u hu ↦
    ⟨pos_iff_ne_zero.2 (Finset.ne_of_mem_erase hu), hS u (Finset.mem_of_mem_erase hu)⟩

/-- For a nondecreasing cadlag vector path in the orthant, the sum of the norms of finitely many
jumps in `(0, t]` is bounded by the sum of the coordinate increments. -/
private theorem sum_norm_pathJump_le {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : IsCadlag x)
    (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d) {t : ℝ≥0}
    (S : Finset {s : ℝ≥0 // 0 < s ∧ pathJump x s ≠ 0})
    (hS : ∀ u ∈ S, (u : ℝ≥0) ≤ t) :
    ∑ u ∈ S, ‖pathJump x (u : ℝ≥0)‖ ≤ ∑ i, (x t i - x 0 i) := by
  have hcoord : ∀ i : Fin d, Monotone (fun s ↦ x s i) := by
    intro i s t hst
    have h := hmono s t hst i
    simpa using h
  have hrc : ∀ i : Fin d, IsRightContinuous (fun s ↦ x s i) := by
    intro i t
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (x t)).comp
      (hx.isRightContinuous t)
  calc
    ∑ u ∈ S, ‖pathJump x (u : ℝ≥0)‖
        ≤ ∑ u ∈ S, ∑ i, pathJump x (u : ℝ≥0) i := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          exact norm_le_sum_coord_of_mem_nonnegOrthant
            (pathJump_mem_nonnegOrthant_of_monotone hx hmono (u : ℝ≥0))
    _ = ∑ i, ∑ u ∈ S, pathJump x (u : ℝ≥0) i := Finset.sum_comm
    _ = ∑ i, ∑ u ∈ S, pathJump (fun s ↦ x s i) (u : ℝ≥0) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      exact pathJump_apply_coord hx (u : ℝ≥0) i
    _ ≤ ∑ i, (x t i - x 0 i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      let T : Finset ℝ≥0 := S.image Subtype.val
      have hsum_image : ∑ u ∈ S, pathJump (fun s ↦ x s i) (u : ℝ≥0) =
          ∑ s ∈ T, pathJump (fun s ↦ x s i) s := by
        dsimp [T]
        rw [Finset.sum_image]
        intro u _ v _ huv
        exact Subtype.ext huv
      rw [hsum_image]
      refine sum_pathJump_le_of_monotone (hcoord i) (hrc i) T ?_
      intro s hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
      exact hS u hu

/-- For a càdlàg path with increments in the nonnegative orthant, the point measure of the jumps
does not charge the jumps outside the orthant. -/
theorem jumpPointMeasure_setOf_notMem_nonnegOrthant {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d) :
    jumpPointMeasure x {p | p.2.val ∉ nonnegOrthant d} = 0 := by
  have hmeas : MeasurableSet {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      p.2.val ∉ nonnegOrthant d} :=
    ((measurableSet_nonnegOrthant _).compl.preimage (JumpVector.measurable_val.comp measurable_snd))
  by_contra h0
  obtain ⟨s, v, hs, hv, hmem⟩ := (jumpPointMeasure_ne_zero_iff hx hmeas).1 h0
  apply hmem
  rw [← hv]
  exact pathJump_mem_nonnegOrthant_of_monotone hx hmono s

/-- For a càdlàg path with increments in the nonnegative orthant, the jumps are integrable over
`(0, t]` for the point measure of the jumps. -/
theorem integrableOn_jumpPointMeasure_Ioc_of_mono {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d) (t : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) (jumpPointMeasure x) := by
  let A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := Set.Ioc 0 t ×ˢ Set.univ
  let I := {s : ℝ≥0 // 0 < s ∧ pathJump x s ≠ 0}
  let q : I → ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) :=
    fun u ↦ ((u : ℝ≥0), (⟨pathJump x u, u.2.2⟩ : JumpVector (EuclideanSpace ℝ (Fin d))))
  have hI : Countable I := ((countable_setOf_pathJump_ne_zero hx).mono fun _ hs ↦ hs.2).to_subtype
  rw [IntegrableOn, jumpPointMeasure, Measure.restrict_sum_of_countable]
  rw [integrable_sum_measure_iff]
  constructor
  · intro u
    have hd : Integrable (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
        (Measure.dirac (q u)) := by
      refine integrable_dirac ?_
      simp
    exact hd.mono_measure Measure.restrict_le_self
  · let g : I → ℝ := fun u ↦
      ∫ p, ‖(p.2.val : EuclideanSpace ℝ (Fin d))‖ ∂(Measure.dirac (q u)).restrict A
    have hg_eq : ∀ u : I, g u = if q u ∈ A then ‖(q u).2.val‖ else 0 := by
      intro u
      change ∫ p, ‖p.2.val‖ ∂(Measure.dirac (q u)).restrict A = _
      exact setIntegral_dirac (fun p ↦ ‖p.2.val‖) (q u) A
    refine summable_of_sum_le (c := ∑ i, (x t i - x 0 i)) (fun u ↦ ?_) ?_
    · change (0 : ℝ) ≤ g u
      rw [hg_eq]
      split_ifs <;> positivity
    · intro S
      have hsum : ∑ u ∈ S, g u =
          ∑ u ∈ S.filter (fun u ↦ q u ∈ A), ‖pathJump x (u : ℝ≥0)‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hg_eq]
        by_cases h : q u ∈ A
        · simp [h, q, JumpVector.val]
        · simp [h, q]
      rw [hsum]
      have hsub : S.filter (fun u ↦ q u ∈ A) ⊆ S := Finset.filter_subset _ _
      have hle := sum_norm_pathJump_le (t := t) hx hmono (S.filter (fun u ↦ q u ∈ A)) ?_
      · exact hle
      · intro u hu
        have hmemA : q u ∈ A := (Finset.mem_filter.1 hu).2
        exact hmemA.1.2

/-- The norm is controlled by the sum of the absolute values of the coordinates. -/
private theorem norm_le_sum_abs_coord {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v i| := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : Fin d, |v i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin d, ‖v.ofLp i‖ ^ 2 = ∑ i : Fin d, |v i| ^ 2 := by
        simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : Fin d, |v i| * (∑ j : Fin d, |v j|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i))
          (abs_nonneg _)
      _ = (∑ i : Fin d, |v i|) ^ 2 := by rw [sq, Finset.sum_mul]
  nlinarith [norm_nonneg v, hsum_nonneg, hsq]

/-- The coordinate integral against the jump point measure over `(s, t]` is the nonnegative
integral of the coordinate. -/
private theorem coordIntegral_eq_toReal_lintegral {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d)
    {s t : ℝ≥0} (i : Fin d) :
    ((∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x) i) =
      (∫⁻ p in Set.Ioc s t ×ˢ Set.univ, ENNReal.ofReal ((p.2.val) i) ∂jumpPointMeasure x).toReal := by
  let μ := jumpPointMeasure x
  let A := Set.Ioc s t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))
  let f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.2.val
  let fi : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ := fun p ↦ (p.2.val) i
  have hInt0 : IntegrableOn f (Set.Ioc 0 t ×ˢ Set.univ) μ :=
    integrableOn_jumpPointMeasure_Ioc_of_mono hx hmono t
  have hsub : A ⊆ Set.Ioc 0 t ×ˢ Set.univ := by
    intro p hp
    exact ⟨⟨lt_of_le_of_lt (show (0 : ℝ≥0) ≤ s from bot_le) hp.1.1, hp.1.2⟩, hp.2⟩
  have hIntA : IntegrableOn f A μ := by
    change Integrable f (μ.restrict A)
    have hInt0' : Integrable f (μ.restrict (Set.Ioc 0 t ×ˢ Set.univ)) := hInt0
    exact hInt0'.mono_measure (Measure.restrict_mono_set μ hsub)
  have hIntco : Integrable fi (μ.restrict A) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hIntA
  have hCLM : ((∫ p in A, f p ∂μ) i) = ∫ p in A, fi p ∂μ := by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ p in A, f p ∂μ) = _
    exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hIntA).symm
  rw [hCLM]
  have hae_orth : ∀ᵐ p ∂μ, p.2.val ∈ nonnegOrthant d := by
    have hzero := jumpPointMeasure_setOf_notMem_nonnegOrthant hx hmono
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with p hp
    simpa using hp
  have hae_nn : 0 ≤ᵐ[μ.restrict A] fi := by
    filter_upwards [ae_restrict_of_ae hae_orth] with p hp
    exact hp i
  have hfi_meas : Measurable fi := by
    have hval : Measurable (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val) :=
      JumpVector.measurable_val.comp measurable_snd
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp hval
  exact integral_eq_lintegral_of_nonneg_ae hae_nn hfi_meas.aestronglyMeasurable

/-- The nonnegative integral of a coordinate over the jump point measure on `(s, t]` is bounded by
the coordinate increment. -/
private theorem lintegral_coord_Ioc_le {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d)
    {s t : ℝ≥0} (hst : s ≤ t) (i : Fin d) :
    ∫⁻ p in Set.Ioc s t ×ˢ Set.univ, ENNReal.ofReal ((p.2.val) i) ∂jumpPointMeasure x ≤
      ENNReal.ofReal (x t i - x s i) := by
  classical
  let I := {u : ℝ≥0 // 0 < u ∧ pathJump x u ≠ 0}
  let q : I → ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) :=
    fun u ↦ ((u : ℝ≥0), (⟨pathJump x u, u.2.2⟩ : JumpVector (EuclideanSpace ℝ (Fin d))))
  let A := Set.Ioc s t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))
  let hterm : I → ℝ≥0∞ := fun u ↦
    if q u ∈ A then ENNReal.ofReal ((pathJump x (u : ℝ≥0)) i) else 0
  have hI : Countable I := ((countable_setOf_pathJump_ne_zero hx).mono fun _ hs ↦ hs.2).to_subtype
  have hcongr : (∫⁻ p in A, ENNReal.ofReal ((p.2.val) i) ∂jumpPointMeasure x) =
      ∑' u : I, hterm u := by
    rw [jumpPointMeasure, Measure.restrict_sum_of_countable, lintegral_sum_measure]
    congr 1 with u
    dsimp [hterm, q]
    rw [setLIntegral_dirac]
    split_ifs <;> simp [JumpVector.val]
  rw [hcongr]
  refine ENNReal.summable.tsum_le_of_sum_le fun F ↦ ?_
  have hfilter : ∑ u ∈ F, hterm u =
      ∑ u ∈ F.filter (fun u ↦ q u ∈ A), ENNReal.ofReal ((pathJump x (u : ℝ≥0)) i) := by
    simp [Finset.sum_filter, hterm]
  rw [hfilter]
  have hnonneg_jump : ∀ u : ℝ≥0, 0 ≤ (pathJump x u) i := by
    intro u
    exact (pathJump_mem_nonnegOrthant_of_monotone hx hmono u) i
  have hofReal_sum : ∑ u ∈ F.filter (fun u ↦ q u ∈ A), ENNReal.ofReal ((pathJump x (u : ℝ≥0)) i) =
      ENNReal.ofReal (∑ u ∈ F.filter (fun u ↦ q u ∈ A), (pathJump x (u : ℝ≥0)) i) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro u _
    exact hnonneg_jump u
  rw [hofReal_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  let T : Finset ℝ≥0 := (F.filter (fun u ↦ q u ∈ A)).image Subtype.val
  have hsum_image : ∑ u ∈ F.filter (fun u ↦ q u ∈ A), (pathJump x (u : ℝ≥0)) i =
      ∑ v ∈ T, (pathJump x v) i := by
    dsimp [T]
    rw [Finset.sum_image]
    intro u _ v _ huv
    exact Subtype.ext huv
  rw [hsum_image]
  have hcoord : Monotone (fun v ↦ x v i) := by
    intro a b hab
    exact sub_nonneg.mp (hmono a b hab i)
  have hrc : IsRightContinuous (fun v ↦ x v i) := fun u ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (x u)).comp (hx.isRightContinuous u)
  have hTsum : ∑ v ∈ T, (pathJump x v) i = ∑ v ∈ T, pathJump (fun u ↦ x u i) v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← pathJump_apply_coord hx v i]
  rw [hTsum]
  refine sum_pathJump_le_of_monotone_Ioc hcoord hrc hst T ?_
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  have hmemA : q u ∈ A := (Finset.mem_filter.1 hu).2
  exact ⟨hmemA.1.1, hmemA.1.2⟩

/-- The coordinate integral against the jump point measure over `(s, t]` is bounded above by the
coordinate increment. -/
private theorem coordIntegral_le {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d)
    {s t : ℝ≥0} (hst : s ≤ t) (i : Fin d) :
    ((∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x) i) ≤ x t i - x s i := by
  have h1 := coordIntegral_eq_toReal_lintegral hx hmono (s := s) (t := t) i
  have h2 := lintegral_coord_Ioc_le hx hmono hst i
  have hfin : ENNReal.ofReal (x t i - x s i) ≠ ∞ := ENNReal.ofReal_lt_top.ne
  have h3 := ENNReal.toReal_mono hfin h2
  have hnonneg : 0 ≤ x t i - x s i := by
    have h := hmono s t hst i
    simpa using h
  rw [ENNReal.toReal_ofReal hnonneg] at h3
  rw [h1]
  exact h3

/-- The coordinate integral against the jump point measure over `(s, t]` is nonnegative. -/
private theorem coordIntegral_nonneg {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d)
    {s t : ℝ≥0} (i : Fin d) :
    0 ≤ ((∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x) i) := by
  rw [coordIntegral_eq_toReal_lintegral hx hmono i]
  exact ENNReal.toReal_nonneg

/-- The coordinate of the jump at time `t` is bounded by the coordinate integral against the jump
point measure over `(s, t]`, when `s < t`. -/
private theorem pathJump_coord_le_coordIntegral {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d)
    {s t : ℝ≥0} (hst : s < t) (i : Fin d) :
    (pathJump x t) i ≤
      ((∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x) i) := by
  let μ := jumpPointMeasure x
  let A := Set.Ioc s t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))
  let f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.2.val
  let fi : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ := fun p ↦ (p.2.val) i
  by_cases hzero : (pathJump x t) i = 0
  · calc
      (pathJump x t) i = 0 := hzero
      _ ≤ ((∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x) i) :=
        coordIntegral_nonneg hx hmono i
  · have hj : pathJump x t ≠ 0 := by
      intro h
      exact hzero (by rw [h]; rfl)
    have htpos : 0 < t := lt_of_le_of_ne bot_le (fun h ↦ by
      rw [← h] at hj
      exact hj (pathJump_zero_eq x))
    let v : JumpVector (EuclideanSpace ℝ (Fin d)) := ⟨pathJump x t, hj⟩
    let I := {u : ℝ≥0 // 0 < u ∧ pathJump x u ≠ 0}
    let q : I → ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) :=
      fun u ↦ ((u : ℝ≥0), (⟨pathJump x u, u.2.2⟩ : JumpVector (EuclideanSpace ℝ (Fin d))))
    have hIcount : Countable I :=
      ((countable_setOf_pathJump_ne_zero hx).mono fun _ hs ↦ hs.2).to_subtype
    let u0 : I := ⟨t, htpos, hj⟩
    have hdirac_le : Measure.dirac (t, v) ≤ jumpPointMeasure x := by
      rw [jumpPointMeasure]
      have h := Measure.le_sum (fun u : I ↦ Measure.dirac (q u)) u0
      simpa [q, u0, v] using h
    have hInt0 : IntegrableOn f (Set.Ioc 0 t ×ˢ Set.univ) μ :=
      integrableOn_jumpPointMeasure_Ioc_of_mono hx hmono t
    have hsub : A ⊆ Set.Ioc 0 t ×ˢ Set.univ := by
      intro p hp
      exact ⟨⟨lt_of_le_of_lt bot_le hp.1.1, hp.1.2⟩, hp.2⟩
    have hIntA : IntegrableOn f A μ := by
      change Integrable f (μ.restrict A)
      have hInt0' : Integrable f (μ.restrict (Set.Ioc 0 t ×ˢ Set.univ)) := hInt0
      exact hInt0'.mono_measure (Measure.restrict_mono_set μ hsub)
    have hIntco : Integrable fi (μ.restrict A) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hIntA
    have hae_orth : ∀ᵐ p ∂μ, p.2.val ∈ nonnegOrthant d := by
      have hzero_orth := jumpPointMeasure_setOf_notMem_nonnegOrthant hx hmono
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero_orth] with p hp
      simpa using hp
    have hae_nn : 0 ≤ᵐ[μ.restrict A] fi := by
      filter_upwards [ae_restrict_of_ae hae_orth] with p hp
      exact hp i
    have hAmeas : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
    have hmemA : (t, v) ∈ A := ⟨⟨hst, le_rfl⟩, trivial⟩
    have hdirac_le_restrict : Measure.dirac (t, v) ≤ μ.restrict A := by
      have hdirac_restrict : (Measure.dirac (t, v)).restrict A = Measure.dirac (t, v) := by
        rw [restrict_dirac' hAmeas]
        simp [hmemA]
      rw [← hdirac_restrict]
      exact Measure.restrict_mono subset_rfl hdirac_le
    have hmono_int := integral_mono_measure hdirac_le_restrict hae_nn hIntco
    have hval : ∫ p, fi p ∂Measure.dirac (t, v) = (pathJump x t) i := by
      simp [fi, v, JumpVector.val]
    have hCLM : ((∫ p in A, f p ∂μ) i) = ∫ p in A, fi p ∂μ := by
      change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ p in A, f p ∂μ) = _
      exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hIntA).symm
    calc
      (pathJump x t) i = ∫ p, fi p ∂Measure.dirac (t, v) := hval.symm
      _ ≤ ∫ p, fi p ∂μ.restrict A := hmono_int
      _ = ((∫ p in A, f p ∂μ) i) := hCLM.symm

/-- For a nondecreasing cadlag vector path in the orthant, the increment minus the integral of the
jumps over the same interval lies in the orthant. -/
private theorem sub_integral_mem_nonnegOrthant {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (x t - x s) - (∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x) ∈
      nonnegOrthant d := by
  intro i
  have hle := coordIntegral_le hx hmono hst i
  simpa using sub_nonneg.mpr hle

/-- Additivity of the set integral of a vector function over adjacent intervals `(0, s]` and
`(s, t]`. -/
private theorem setIntegral_Ioc_sub {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {s t : ℝ≥0} (hst : s ≤ t)
    (hInt : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) (jumpPointMeasure x)) :
    (∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x) -
        ∫ p in Set.Ioc 0 s ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x =
      ∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x := by
  let μ := jumpPointMeasure x
  let f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.2.val
  let A0 := Set.Ioc 0 s ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))
  let A1 := Set.Ioc s t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))
  let At := Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))
  have hA0 : A0 ⊆ At := by
    intro p hp
    exact ⟨⟨lt_of_le_of_lt bot_le hp.1.1, hp.1.2.trans hst⟩, hp.2⟩
  have hA1 : A1 ⊆ At := by
    intro p hp
    exact ⟨⟨lt_of_le_of_lt bot_le hp.1.1, hp.1.2⟩, hp.2⟩
  have hInt0 : IntegrableOn f A0 μ := by
    change Integrable f (μ.restrict A0)
    have hInt' : Integrable f (μ.restrict At) := hInt
    exact hInt'.mono_measure (Measure.restrict_mono_set μ hA0)
  have hInt1 : IntegrableOn f A1 μ := by
    change Integrable f (μ.restrict A1)
    have hInt' : Integrable f (μ.restrict At) := hInt
    exact hInt'.mono_measure (Measure.restrict_mono_set μ hA1)
  have hunion : A0 ∪ A1 = At := by
    ext p
    simp only [Set.mem_union, A0, A1, At, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans hst⟩
      · exact ⟨lt_of_le_of_lt bot_le h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases le_or_gt p.1 s with hps | hps
      · exact Or.inl ⟨h1, hps⟩
      · exact Or.inr ⟨hps, h2⟩
  have hdisj : Disjoint A0 A1 := by
    rw [Set.disjoint_left]
    intro p hp0 hp1
    exact (not_lt_of_ge hp0.1.2) hp1.1.1
  have hA1meas : MeasurableSet A1 := measurableSet_Ioc.prod MeasurableSet.univ
  have hsum := setIntegral_union hdisj hA1meas hInt0 hInt1
  rw [hunion] at hsum
  rw [show (∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x) = ∫ p in At, f p ∂μ from rfl,
    show (∫ p in Set.Ioc 0 s ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x) = ∫ p in A0, f p ∂μ from rfl,
    show (∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x) = ∫ p in A1, f p ∂μ from rfl]
  rw [hsum]
  abel

/-- Clamping a cadlag path at a fixed time preserves right-continuity with left limits. -/
private theorem isCadlag_min_sub_of_cadlag {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → E}
    (hx : IsCadlag x) (t : ℝ≥0) (v : E) :
    IsCadlag (fun u ↦ x (min u t) - v) := by
  have hc : Continuous fun u : ℝ≥0 ↦ min u t := continuous_id.min continuous_const
  have hm : Monotone fun u : ℝ≥0 ↦ min u t := fun _ _ h ↦ min_le_min_right t h
  exact (isCadlag_comp_sub_const_and_pathJump hx hc hm v).1

/-- There is a strictly increasing sequence in `(0, t)` tending to `t` from the left. -/
private theorem exists_seq_lt_tendsto_nhdsLT {t : ℝ≥0} (ht : 0 < t) :
    ∃ u : ℕ → ℝ≥0, StrictMono u ∧ (∀ n, u n < t) ∧ Tendsto u atTop (𝓝[<] t) := by
  obtain ⟨u, hu_mono, hu_mem, hu_tend⟩ := exists_seq_strictMono_tendsto' (x := t) (y := 0) ht
  exact ⟨u, hu_mono, fun n ↦ (hu_mem n).2,
    tendsto_nhdsWithin_iff.2 ⟨hu_tend, Eventually.of_forall fun n ↦ (hu_mem n).2⟩⟩

/-- A sequence in `ℝᵈ` converging coordinatewise converges in norm. -/
private theorem tendsto_of_tendsto_coord {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin d)}
    (h : ∀ i, Tendsto (fun a ↦ (f a) i) l (𝓝 (y i))) :
    Tendsto f l (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcoord : ∀ i, Tendsto (fun a ↦ |(f a) i - y i|) l (𝓝 0) := by
    intro i
    have hc : Tendsto (fun _ : α ↦ y i) l (𝓝 (y i)) := tendsto_const_nhds
    simpa using ((h i).sub hc).abs
  have hfin : Tendsto (fun a ↦ ∑ i : Fin d, |(f a) i - y i|) l (𝓝 0) := by
    have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ hcoord i)
    simpa using hsum
  refine squeeze_zero (fun a ↦ norm_nonneg _) (fun a ↦ ?_) hfin
  calc
    ‖f a - y‖ ≤ ∑ i : Fin d, |(f a - y) i| := norm_le_sum_abs_coord (f a - y)
    _ = ∑ i : Fin d, |(f a) i - y i| := by simp

/-- The process `Y` minus the sum of its jumps: `Y_t` minus the integral over `(0, t]` for the
measure `J x`, where `x` is the path of `Y - Y_0` stopped at `t` and `J` is a measurable map which
gives the point measure of the jumps of a path. -/
noncomputable def candidateDrift {Ω : Type*} {d : ℕ}
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (J : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  Y t ω - ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂
    J (fun u ↦ Y (min u t) ω - Y 0 ω)

/-- The candidate drift is adapted to the filtration induced by `Y`. -/
private theorem adapted_candidateDrift {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hYm : ∀ t, Measurable (Y t))
    {J : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hJm : Measurable J) :
    Adapted (Filtration.induced Y hYm) (candidateDrift Y J) := by
  intro t
  let 𝓕 := Filtration.induced Y hYm
  have hYfilt : ∀ s ≤ t, Measurable[𝓕 t] (Y s) := by
    intro s hs
    have hle : MeasurableSpace.comap (Y s) inferInstance ≤ 𝓕 t :=
      le_iSup₂ (f := fun s (_ : s ≤ t) ↦ MeasurableSpace.comap (Y s) inferInstance) s hs
    exact (comap_measurable (Y s)).mono hle le_rfl
  have hclamp : Measurable[𝓕 t] (fun ω (u : ℝ≥0) ↦ Y (min u t) ω - Y 0 ω) := by
    refine (@measurable_pi_iff Ω ℝ≥0 (fun _ ↦ EuclideanSpace ℝ (Fin d)) (𝓕 t) _ _).2 fun u ↦ ?_
    exact (hYfilt (min u t) (min_le_right _ _)).sub (hYfilt 0 bot_le)
  have hval : Measurable (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val) :=
    JumpVector.measurable_val.comp measurable_snd
  have hA : MeasurableSet (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hΦ : Measurable (fun ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) ↦
      ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂ρ) :=
    Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure hval hA
  exact (hYfilt t le_rfl).sub (hΦ.comp (hJm.comp hclamp))

/-- On a càdlàg path, `candidateDrift Y J t` is `Y_t` minus the integral over `(0, t]` for the point
measure of the jumps. -/
theorem candidateDrift_eq_of_isCadlag {Ω : Type*} {d : ℕ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {J : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hJc : ∀ x, IsCadlag x → J x = jumpPointMeasure x) {ω : Ω}
    (hx : IsCadlag fun t ↦ Y t ω) (t : ℝ≥0) :
    candidateDrift Y J t ω = Y t ω -
      ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂
        jumpPointMeasure (fun s ↦ Y s ω) := by
  unfold candidateDrift
  let x : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun s ↦ Y s ω
  let A := Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))
  change Y t ω - ∫ p in A, p.2.val ∂J (fun u ↦ x (min u t) - x 0) =
    Y t ω - ∫ p in A, p.2.val ∂jumpPointMeasure x
  congr 1
  have hc : IsCadlag (fun u ↦ x (min u t) - x 0) :=
    isCadlag_min_sub_of_cadlag hx t (x 0)
  have hJclamp : J (fun u ↦ x (min u t) - x 0) =
      jumpPointMeasure (fun u ↦ x (min u t) - x 0) := hJc _ hc
  have hrest : (jumpPointMeasure x).restrict A =
      jumpPointMeasure (fun u ↦ x (min u t) - x 0) := by
    simpa [A, x] using jumpPointMeasure_restrict_Ioc hx 0 t
  rw [hJclamp, ← hrest, Measure.restrict_restrict (by measurability), Set.inter_self]

/-- On a good path, each increment of the candidate drift is in the nonnegative orthant. -/
private theorem candidateDrift_sub_mem_nonnegOrthant {Ω : Type*} {d : ℕ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {J : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hJc : ∀ x, IsCadlag x → J x = jumpPointMeasure x) {ω : Ω}
    (hx : IsCadlag fun t ↦ Y t ω)
    (hmono : ∀ s t, s ≤ t → Y t ω - Y s ω ∈ nonnegOrthant d) {s t : ℝ≥0} (hst : s ≤ t) :
    candidateDrift Y J t ω - candidateDrift Y J s ω ∈ nonnegOrthant d := by
  let x : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun s ↦ Y s ω
  let Z : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun r ↦
    ∫ p in Set.Ioc 0 r ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x
  have hxs : candidateDrift Y J s ω = Y s ω - Z s :=
    candidateDrift_eq_of_isCadlag hJc hx s
  have hxt : candidateDrift Y J t ω = Y t ω - Z t :=
    candidateDrift_eq_of_isCadlag hJc hx t
  have hsub := setIntegral_Ioc_sub (x := x) hst
    (integrableOn_jumpPointMeasure_Ioc_of_mono hx hmono t)
  have hrewrite : (Y t ω - Z t) - (Y s ω - Z s) =
      (x t - x s) - (Z t - Z s) := by abel
  rw [hxs, hxt, hrewrite, hsub]
  exact sub_integral_mem_nonnegOrthant hx hmono hst

/-- The cadlag path `t ↦ x_t - ∫_{(0, t]} x dη` associated with a cadlag path `x`. -/
private noncomputable def jumpCompensatedPath {d : ℕ}
    (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : EuclideanSpace ℝ (Fin d) :=
  x t - ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x

/-- The coordinate paths of `jumpCompensatedPath` are nondecreasing when `x` is nondecreasing
cadlag in the orthant. -/
private theorem monotone_jumpCompensatedPath_coord {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d) (i : Fin d) :
    Monotone (fun t ↦ jumpCompensatedPath x t i) := by
  intro s t hst
  let x' : ℝ≥0 → EuclideanSpace ℝ (Fin d) := x
  let Z : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun r ↦
    ∫ p in Set.Ioc 0 r ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x
  have hsub := setIntegral_Ioc_sub (x := x) hst
    (integrableOn_jumpPointMeasure_Ioc_of_mono hx hmono t)
  have hmem := sub_integral_mem_nonnegOrthant hx hmono hst
  have heq : jumpCompensatedPath x t - jumpCompensatedPath x s =
      (x t - x s) - (Z t - Z s) := by
    unfold jumpCompensatedPath Z
    abel
  have heq2 : jumpCompensatedPath x t - jumpCompensatedPath x s ∈ nonnegOrthant d := by
    rw [heq, hsub]
    exact hmem
  have hcoord := heq2 i
  simpa using sub_nonneg.mp hcoord

/-- Along a sequence converging to `t` from the right, `jumpCompensatedPath` converges to its value
at `t`. -/
private theorem tendsto_jumpCompensatedPath_nhdsGT {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d) {t : ℝ≥0}
    {v : ℕ → ℝ≥0} (hvlt : ∀ n, t < v n) (hvlim : Tendsto v atTop (𝓝[>] t)) :
    Tendsto (fun n ↦ jumpCompensatedPath x (v n)) atTop (𝓝 (jumpCompensatedPath x t)) := by
  let Z : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun r ↦
    ∫ p in Set.Ioc 0 r ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x
  let Zint : ℝ≥0 → ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun s r ↦
    ∫ p in Set.Ioc s r ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x
  have hA_diff : ∀ n, jumpCompensatedPath x (v n) - jumpCompensatedPath x t =
      (x (v n) - x t) - Zint t (v n) := by
    intro n
    have hsub := setIntegral_Ioc_sub (x := x) (hvlt n).le
      (integrableOn_jumpPointMeasure_Ioc_of_mono hx hmono (v n))
    calc
      jumpCompensatedPath x (v n) - jumpCompensatedPath x t
          = (x (v n) - x t) - (Z (v n) - Z t) := by
              dsimp only [jumpCompensatedPath, Z]
              abel
      _ = (x (v n) - x t) - Zint t (v n) := by rw [hsub]
  have hZmem : ∀ n, Zint t (v n) ∈ nonnegOrthant d := by
    intro n i
    exact coordIntegral_nonneg hx hmono i
  have hZle : ∀ n i, Zint t (v n) i ≤ x (v n) i - x t i := by
    intro n i
    exact coordIntegral_le hx hmono (hvlt n).le i
  have hbound : ∀ n, ‖jumpCompensatedPath x (v n) - jumpCompensatedPath x t‖ ≤
      ‖x (v n) - x t‖ + ∑ i, (x (v n) i - x t i) := by
    intro n
    have hZnorm : ‖Zint t (v n)‖ ≤ ∑ i, (x (v n) i - x t i) := by
      refine (norm_le_sum_coord_of_mem_nonnegOrthant (hZmem n)).trans ?_
      exact Finset.sum_le_sum fun i _ ↦ hZle n i
    calc
      ‖jumpCompensatedPath x (v n) - jumpCompensatedPath x t‖
          = ‖(x (v n) - x t) - Zint t (v n)‖ := by rw [hA_diff n]
      _ ≤ ‖x (v n) - x t‖ + ‖Zint t (v n)‖ := norm_sub_le _ _
      _ ≤ ‖x (v n) - x t‖ + ∑ i, (x (v n) i - x t i) := by
        gcongr
  have hYright : Tendsto (fun n ↦ x (v n)) atTop (𝓝 (x t)) :=
    (hx.isRightContinuous t).tendsto.comp hvlim
  have hnorm : Tendsto (fun n ↦ ‖x (v n) - x t‖) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ ↦ x t) atTop (𝓝 (x t)) := tendsto_const_nhds
    simpa using (hYright.sub hc).norm
  have hcoord : ∀ i : Fin d, Tendsto (fun n ↦ x (v n) i - x t i) atTop (𝓝 0) := by
    intro i
    have hc : Tendsto (fun _ : ℕ ↦ x t i) atTop (𝓝 (x t i)) := tendsto_const_nhds
    have hproj : Tendsto (fun n ↦ x (v n) i) atTop (𝓝 (x t i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (x t)).comp hYright
    simpa using hproj.sub hc
  have hsum : Tendsto (fun n ↦ ∑ i, (x (v n) i - x t i)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ ↦ hcoord i)
    simpa using h
  have hR : Tendsto (fun n ↦ ‖x (v n) - x t‖ + ∑ i, (x (v n) i - x t i)) atTop (𝓝 0) := by
    simpa using hnorm.add hsum
  have hnormdiff : Tendsto
      (fun n ↦ ‖jumpCompensatedPath x (v n) - jumpCompensatedPath x t‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hbound hR
  have hdiffzero : Tendsto (fun n ↦ jumpCompensatedPath x (v n) - jumpCompensatedPath x t)
      atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnormdiff
  have hc : Tendsto (fun _ : ℕ ↦ jumpCompensatedPath x t) atTop (𝓝 (jumpCompensatedPath x t)) :=
    tendsto_const_nhds
  simpa using hdiffzero.add hc

/-- Along a sequence converging to `t` from the left, `jumpCompensatedPath` converges to its value
at `t`. -/
private theorem tendsto_jumpCompensatedPath_nhdsLT {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d) {t : ℝ≥0}
    {u : ℕ → ℝ≥0} (hult : ∀ n, u n < t) (hulim : Tendsto u atTop (𝓝[<] t)) :
    Tendsto (fun n ↦ jumpCompensatedPath x (u n)) atTop (𝓝 (jumpCompensatedPath x t)) := by
  let Z : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun r ↦
    ∫ p in Set.Ioc 0 r ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x
  let Zint : ℝ≥0 → ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun s r ↦
    ∫ p in Set.Ioc s r ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x
  have hAt_vec : ∀ n, jumpCompensatedPath x t - jumpCompensatedPath x (u n) =
      (x t - x (u n)) - Zint (u n) t := by
    intro n
    have hsub := setIntegral_Ioc_sub (x := x) (hult n).le
      (integrableOn_jumpPointMeasure_Ioc_of_mono hx hmono t)
    calc
      jumpCompensatedPath x t - jumpCompensatedPath x (u n)
          = (x t - x (u n)) - (Z t - Z (u n)) := by
              dsimp only [jumpCompensatedPath, Z]
              abel
      _ = (x t - x (u n)) - Zint (u n) t := by rw [hsub]
  have hAt_coord : ∀ n i, jumpCompensatedPath x t i - jumpCompensatedPath x (u n) i =
      (x t i - x (u n) i) - Zint (u n) t i := by
    intro n i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hAt_vec n)
    simpa only [PiLp.sub_apply] using this
  have hYlim : Tendsto (fun n ↦ x (u n)) atTop (𝓝 (Function.leftLim x t)) :=
    (hx.tendsto_nhdsLT_leftLim t).comp hulim
  have hpath_coord (i : Fin d) :
      x t i - (Function.leftLim x t) i = (pathJump x t) i := by
    rw [pathJump]
    exact (PiLp.sub_apply (fun _ : Fin d => ℝ) (x t) (Function.leftLim x t) i).symm
  have hcoord : ∀ i : Fin d, Tendsto (fun n ↦ jumpCompensatedPath x (u n) i) atTop
      (𝓝 (jumpCompensatedPath x t i)) := by
    intro i
    have hYlimi : Tendsto (fun n ↦ x (u n) i) atTop (𝓝 ((Function.leftLim x t) i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (Function.leftLim x t)).comp hYlim
    have hupper0 : Tendsto (fun n ↦ x t i - x (u n) i) atTop
        (𝓝 (x t i - (Function.leftLim x t) i)) := by
      have hc : Tendsto (fun _ : ℕ ↦ x t i) atTop (𝓝 (x t i)) := tendsto_const_nhds
      simpa using hc.sub hYlimi
    have hupper : Tendsto (fun n ↦ x t i - x (u n) i) atTop (𝓝 ((pathJump x t) i)) := by
      rwa [hpath_coord i] at hupper0
    have hZlow : ∀ n, (pathJump x t) i ≤ Zint (u n) t i := fun n ↦
      pathJump_coord_le_coordIntegral hx hmono (hult n) i
    have hZup : ∀ n, Zint (u n) t i ≤ x t i - x (u n) i := fun n ↦
      coordIntegral_le hx hmono (hult n).le i
    have hZlim : Tendsto (fun n ↦ Zint (u n) t i) atTop (𝓝 ((pathJump x t) i)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds (x := (pathJump x t) i)) hupper hZlow hZup
    have hdiff : Tendsto (fun n ↦ (x t i - x (u n) i) - Zint (u n) t i) atTop (𝓝 0) := by
      have := hupper.sub hZlim
      simpa using this
    have hAminus : Tendsto
        (fun n ↦ jumpCompensatedPath x t i - jumpCompensatedPath x (u n) i) atTop (𝓝 0) := by
      simpa only [hAt_coord] using hdiff
    have hconst : Tendsto (fun _ : ℕ ↦ jumpCompensatedPath x t i) atTop
        (𝓝 (jumpCompensatedPath x t i)) := tendsto_const_nhds
    have hsub := hconst.sub hAminus
    have hfun : (fun n ↦ jumpCompensatedPath x t i -
        (jumpCompensatedPath x t i - jumpCompensatedPath x (u n) i)) =
        fun n ↦ jumpCompensatedPath x (u n) i := by
      funext n
      abel
    rw [hfun] at hsub
    simpa using hsub
  exact tendsto_of_tendsto_coord hcoord

/-- For a nondecreasing cadlag path in the orthant, `jumpCompensatedPath` is continuous. -/
private theorem continuousAt_jumpCompensatedPath {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d) (t : ℝ≥0) :
    ContinuousAt (fun s ↦ jumpCompensatedPath x s) t := by
  let A : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun s ↦ jumpCompensatedPath x s
  have hright_i : ∀ i : Fin d,
      Tendsto (fun s ↦ A s i) (𝓝[>] t) (𝓝 (A t i)) := by
    intro i
    have hmonoi := monotone_jumpCompensatedPath_coord hx hmono i
    obtain ⟨v, -, hv_gt, hv_lim⟩ := exists_seq_strictAnti_tendsto_nhdsWithin t
    have hconv : Tendsto (fun n ↦ A (v n)) atTop (𝓝 (A t)) :=
      tendsto_jumpCompensatedPath_nhdsGT hx hmono hv_gt hv_lim
    have hconv_i : Tendsto (fun n ↦ A (v n) i) atTop (𝓝 (A t i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (A t)).comp hconv
    have hnonempty : (Set.image (fun s ↦ A s i) (Set.Ioi t)).Nonempty := by
      refine ⟨A (t + 1) i, ?_⟩
      exact ⟨t + 1, lt_add_of_pos_right t zero_lt_one, rfl⟩
    have hsinf : sInf (Set.image (fun s ↦ A s i) (Set.Ioi t)) = A t i := by
      refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hnonempty ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        exact hmonoi hs.le
      · intro w hw
        have hev := hconv_i.eventually (Iio_mem_nhds hw)
        obtain ⟨n, hn⟩ := hev.exists
        exact ⟨A (v n) i, ⟨v n, hv_gt n, rfl⟩, hn⟩
    have h := hmonoi.tendsto_nhdsGT t
    rwa [hsinf] at h
  have hright : ContinuousWithinAt A (Set.Ioi t) t := by
    rw [ContinuousWithinAt]
    exact tendsto_of_tendsto_coord hright_i
  have hleft : ContinuousWithinAt A (Set.Iio t) t := by
    rw [ContinuousWithinAt]
    by_cases ht0 : t = 0
    · subst t
      have hbot : 𝓝[Set.Iio (0 : ℝ≥0)] 0 = ⊥ := by simp
      rw [hbot]
      exact tendsto_bot
    · have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht0)
      change Tendsto A (𝓝[<] t) (𝓝 (A t))
      refine tendsto_of_tendsto_coord fun i ↦ ?_
      have hmonoi := monotone_jumpCompensatedPath_coord hx hmono i
      obtain ⟨u, -, hu_lt, hu_lim⟩ := exists_seq_lt_tendsto_nhdsLT htpos
      have hconv : Tendsto (fun n ↦ A (u n)) atTop (𝓝 (A t)) :=
        tendsto_jumpCompensatedPath_nhdsLT hx hmono hu_lt hu_lim
      have hconv_i : Tendsto (fun n ↦ A (u n) i) atTop (𝓝 (A t i)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (A t)).comp hconv
      have hnonempty : (Set.image (fun s ↦ A s i) (Set.Iio t)).Nonempty :=
        ⟨A 0 i, ⟨0, htpos, rfl⟩⟩
      have hsup : sSup (Set.image (fun s ↦ A s i) (Set.Iio t)) = A t i := by
        refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hnonempty ?_ ?_
        · rintro _ ⟨s, hs, rfl⟩
          exact hmonoi hs.le
        · intro w hw
          have hev := hconv_i.eventually (Ioi_mem_nhds hw)
          obtain ⟨n, hn⟩ := hev.exists
          exact ⟨A (u n) i, ⟨u n, hu_lt n, rfl⟩, hn⟩
      have h := hmonoi.tendsto_nhdsLT t
      rwa [hsup] at h
  exact continuousAt_iff_continuous_left'_right'.2 ⟨hleft, hright⟩

/-- Shifting the jump point measure by `s` identifies the integrals over `(0, t - s]` and
`(s, t]`. -/
private theorem setIntegral_jumpPointMeasure_shift_Ioc {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx : IsCadlag x) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ p in Set.Ioc 0 (t - s) ×ˢ Set.univ, p.2.val ∂
        jumpPointMeasure (fun u ↦ x (s + u) - x s)) =
      ∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x := by
  let μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := jumpPointMeasure x
  let μs : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
    μ.restrict (Set.Ioi s ×ˢ Set.univ)
  let g : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) →
      ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) := fun p ↦ (p.1 - s, p.2)
  let f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.2.val
  have hg : Measurable g := (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hf : Measurable f := JumpVector.measurable_val.comp measurable_snd
  have hmap : jumpPointMeasure (fun u ↦ x (s + u) - x s) = μs.map g := by
    simpa [μ, μs, g] using jumpPointMeasure_shift hx s
  let B := Set.Ioc 0 (t - s) ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))
  have hB : MeasurableSet B := measurableSet_Ioc.prod MeasurableSet.univ
  have hset : g ⁻¹' B = Set.Ioc s t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d)))) := by
    ext p
    simp only [B, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true, g]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨tsub_pos_iff_lt.mp h1, (tsub_le_tsub_iff_right hst).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨tsub_pos_iff_lt.mpr h1, (tsub_le_tsub_iff_right hst).mpr h2⟩
  have hEq : (∫ p in B, f p ∂μs.map g) = ∫ p in (Set.Ioc s t ×ˢ Set.univ), f p ∂μs := by
    rw [setIntegral_map hB hf.aestronglyMeasurable hg.aemeasurable, hset]
  have hsub : (Set.Ioc s t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) ⊆
      Set.Ioi s ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d)))) := by
    intro p hp
    exact ⟨hp.1.1, hp.2⟩
  have hrestrict : μs.restrict (Set.Ioc s t ×ˢ Set.univ) =
      μ.restrict (Set.Ioc s t ×ˢ Set.univ) := by
    dsimp [μs]
    rw [Measure.restrict_restrict_of_subset hsub]
  have hEq2 : (∫ p in (Set.Ioc s t ×ˢ Set.univ), f p ∂μs) =
      ∫ p in (Set.Ioc s t ×ˢ Set.univ), f p ∂μ := by
    rw [hrestrict]
  rw [hmap]
  change ∫ p in B, f p ∂μs.map g = ∫ p in (Set.Ioc s t ×ˢ Set.univ), f p ∂μ
  rw [hEq, hEq2]

/-- The candidate drift functional on a single path. -/
private noncomputable def candidateDriftPath {d : ℕ}
    (J : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : EuclideanSpace ℝ (Fin d) :=
  x t - ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂
    J (fun u ↦ x (min u t) - x 0)

/-- The candidate drift at time `t` depends only on the path at that time. -/
private theorem candidateDrift_eq_path {Ω : Type*} {d : ℕ}
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (J : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (t : ℝ≥0) (ω : Ω) :
    candidateDrift Y J t ω = candidateDriftPath J (fun r ↦ Y r ω) t := by
  rfl

/-- The candidate drift functional on paths is measurable. -/
private theorem measurable_candidateDriftPath {d : ℕ}
    {J : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hJm : Measurable J)
    (t : ℝ≥0) :
    Measurable fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ candidateDriftPath J x t := by
  have hclamp : Measurable fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦
      (fun u : ℝ≥0 ↦ x (min u t) - x 0) := by
    refine measurable_pi_iff.2 fun u ↦ ?_
    exact (measurable_pi_apply (min u t)).sub (measurable_pi_apply 0)
  have hval : Measurable (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val) :=
    JumpVector.measurable_val.comp measurable_snd
  have hA : MeasurableSet (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hΦ : Measurable (fun ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) ↦
      ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂ρ) :=
    Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure hval hA
  exact (measurable_pi_apply t).sub (hΦ.comp (hJm.comp hclamp))

/-- On a cadlag path, the candidate drift functional is `x_t` minus the integral against the jump
point measure. -/
private theorem candidateDriftPath_eq_of_cadlag {d : ℕ}
    {J : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hJc : ∀ x, IsCadlag x → J x = jumpPointMeasure x)
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : IsCadlag x) (t : ℝ≥0) :
    candidateDriftPath J x t =
      x t - ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x := by
  unfold candidateDriftPath
  let A := Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))
  change x t - ∫ p in A, p.2.val ∂J (fun u ↦ x (min u t) - x 0) =
    x t - ∫ p in A, p.2.val ∂jumpPointMeasure x
  congr 1
  have hc : IsCadlag (fun u ↦ x (min u t) - x 0) :=
    isCadlag_min_sub_of_cadlag hx t (x 0)
  have hJclamp : J (fun u ↦ x (min u t) - x 0) =
      jumpPointMeasure (fun u ↦ x (min u t) - x 0) := hJc _ hc
  have hrest : (jumpPointMeasure x).restrict A =
      jumpPointMeasure (fun u ↦ x (min u t) - x 0) := by
    simpa [A] using jumpPointMeasure_restrict_Ioc hx 0 t
  rw [hJclamp, ← hrest, Measure.restrict_restrict (by measurability), Set.inter_self]

/-- The candidate drift functional is additive under time shifts. -/
private theorem candidateDriftPath_shift_eq {d : ℕ}
    {J : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hJc : ∀ x, IsCadlag x → J x = jumpPointMeasure x)
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : IsCadlag x)
    (hmono : ∀ s t, s ≤ t → x t - x s ∈ nonnegOrthant d)
    {s t : ℝ≥0} (hst : s ≤ t) :
    candidateDriftPath J (fun u ↦ x (s + u) - x s) (t - s) =
      candidateDriftPath J x t - candidateDriftPath J x s := by
  have hxshift : IsCadlag (fun u ↦ x (s + u) - x s) := isCadlag_shift_sub hx s
  rw [candidateDriftPath_eq_of_cadlag hJc hxshift,
    candidateDriftPath_eq_of_cadlag hJc hx, candidateDriftPath_eq_of_cadlag hJc hx]
  rw [add_tsub_cancel_of_le hst]
  have hsub : (∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x) -
      (∫ p in Set.Ioc 0 s ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x) =
      ∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂jumpPointMeasure x :=
    setIntegral_Ioc_sub (x := x) hst (integrableOn_jumpPointMeasure_Ioc_of_mono hx hmono t)
  have hshift := setIntegral_jumpPointMeasure_shift_Ioc hx hst
  rw [hshift]
  rw [← hsub]
  abel

/-- Independence of the σ-field generated by a random variable is unchanged under almost sure
equality of the variable. -/
private theorem indep_comap_congr_ae {Ω β : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace β] {P : Measure Ω} {f g : Ω → β} {𝓜 : MeasurableSpace Ω}
    (h : Indep (MeasurableSpace.comap f inferInstance) 𝓜 P) (hfg : f =ᵐ[P] g) :
    Indep (MeasurableSpace.comap g inferInstance) 𝓜 P := by
  refine (Indep_iff (MeasurableSpace.comap g inferInstance) 𝓜 P).2 ?_
  intro t1 t2 ht1 ht2
  rcases ht1 with ⟨A, hA, rfl⟩
  have hpre : g ⁻¹' A =ᵐ[P] f ⁻¹' A := (hfg.fun_comp (· ∈ A)).symm
  have h1 : P (g ⁻¹' A ∩ t2) = P (f ⁻¹' A ∩ t2) :=
    measure_congr (hpre.inter EventuallyEq.rfl)
  have h2 : P (g ⁻¹' A) = P (f ⁻¹' A) := measure_congr hpre
  have hh := (Indep_iff (MeasurableSpace.comap f inferInstance) 𝓜 P).1 h
    (f ⁻¹' A) t2 ((comap_measurable f) hA) ht2
  rw [h1, h2, hh]

/-- If `Y` has independent increments and cadlag nondecreasing paths in the orthant, then its
candidate drift has independent increments. -/
private theorem hasIndepIncrements_candidateDrift {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hYm : ∀ t, Measurable (Y t))
    (hYind : HasIndepIncrements Y P) (hYzero : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω)
    (hYmono : ∀ᵐ ω ∂P, ∀ s t, s ≤ t → Y t ω - Y s ω ∈ nonnegOrthant d)
    {J : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hJm : Measurable J)
    (hJc : ∀ x, IsCadlag x → J x = jumpPointMeasure x) :
    HasIndepIncrements (candidateDrift Y J) P := by
  let 𝓕 := Filtration.induced Y hYm
  have hYfuture : HasIndepFutureIncrements Y 𝓕 P :=
    Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_of_hasIndepIncrements
      hYm hYzero hYind
  have hadapt : Adapted 𝓕 (candidateDrift Y J) := adapted_candidateDrift hYm hJm
  have hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ candidateDrift Y J t ω - candidateDrift Y J s ω)
        inferInstance) (𝓕 s) P := by
    intro s t hst
    let g : Ω → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
      fun ω u ↦ Y (s + u) ω - Y s ω
    let φ : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ candidateDriftPath J x (t - s)
    have hg_indep : Indep (MeasurableSpace.comap g inferInstance) (𝓕 s) P :=
      hYfuture.indep s
    have hφm : Measurable φ := measurable_candidateDriftPath hJm (t - s)
    have hle : MeasurableSpace.comap (fun ω ↦ φ (g ω)) inferInstance ≤
        MeasurableSpace.comap g inferInstance := by
      change MeasurableSpace.comap (φ ∘ g) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hφm.comap_le
    have hcomp_indep : Indep (MeasurableSpace.comap (fun ω ↦ φ (g ω)) inferInstance)
        (𝓕 s) P :=
      indep_of_indep_of_le_left hg_indep hle
    have hae : (fun ω ↦ candidateDrift Y J t ω - candidateDrift Y J s ω) =ᵐ[P]
        fun ω ↦ φ (g ω) := by
      filter_upwards [hYcad, hYmono] with ω hcad hmono
      have h1 : candidateDrift Y J t ω - candidateDrift Y J s ω =
          candidateDriftPath J (fun r ↦ Y r ω) t - candidateDriftPath J (fun r ↦ Y r ω) s := by
        rw [candidateDrift_eq_path, candidateDrift_eq_path]
      have h2 : candidateDriftPath J (g ω) (t - s) =
          candidateDriftPath J (fun r ↦ Y r ω) t - candidateDriftPath J (fun r ↦ Y r ω) s :=
        candidateDriftPath_shift_eq hJc hcad hmono hst
      rw [h1]
      exact h2.symm
    exact indep_comap_congr_ae hcomp_indep hae.symm
  exact hasIndepIncrements_of_indep_filtration hadapt hind

/-- A real Gaussian random variable that is almost surely nonnegative has zero variance. -/
private theorem variance_eq_zero_of_hasGaussianLaw_of_ae_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ X ω) : Var[X; P] = 0 := by
  let v : ℝ≥0 := Var[X; P].toNNReal
  by_contra hvne
  have hv : v ≠ 0 := by
    intro hv0
    apply hvne
    have hle : Var[X; P] ≤ 0 := Real.toNNReal_eq_zero.mp hv0
    exact le_antisymm hle (variance_nonneg X P)
  have hlaw : P.map X = gaussianReal P[X] v := hX.map_eq_gaussianReal
  have hae_law : ∀ᵐ x ∂(P.map X), 0 ≤ x := by
    rw [ae_map_iff hX.aemeasurable measurableSet_Ici]
    exact hnn
  have hIio0 : (P.map X) (Set.Iio 0) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_law] with x hx hmem
    exact not_lt_of_ge hx hmem
  have hpos : 0 < (P.map X) (Set.Iio 0) := by
    rw [hlaw, gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ measurableSet_Iio]
    rw [setLIntegral_pos_iff (measurable_gaussianPDF _ _)]
    have hsupp : Function.support (gaussianPDF P[X] v) ∩ Set.Iio 0 = Set.Iio 0 := by
      rw [support_gaussianPDF hv, Set.univ_inter]
    rw [hsupp]
    simp
  rw [hIio0] at hpos
  exact (lt_irrefl 0) hpos

/-- A nonnegative Gaussian random variable is almost surely equal to its mean. -/
private theorem ae_eq_integral_of_hasGaussianLaw_of_ae_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasGaussianLaw X P)
    (hnn : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    ∀ᵐ ω ∂P, X ω = ∫ ω, X ω ∂P :=
  ae_eq_integral_of_variance_eq_zero hX.memLp_two
    (variance_eq_zero_of_hasGaussianLaw_of_ae_nonneg hX hnn)

/-- Let `Y` be a càdlàg process with independent increments in the nonnegative orthant and
`Y_0 = 0`. Then `Y` minus the sum of its jumps is almost surely equal, at all times, to a continuous
function which is not random, starts from `0` and has increments in the orthant. -/
theorem exists_continuous_eq_candidateDrift {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hYm : ∀ t, Measurable (Y t))
    (hYind : HasIndepIncrements Y P) (hYzero : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω)
    (hYmono : ∀ᵐ ω ∂P, ∀ s t, s ≤ t → Y t ω - Y s ω ∈ nonnegOrthant d)
    {J : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
      Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hJm : Measurable J)
    (hJc : ∀ x, IsCadlag x → J x = jumpPointMeasure x) :
    ∃ a : ℝ≥0 → EuclideanSpace ℝ (Fin d), Continuous a ∧ a 0 = 0 ∧
      (∀ s t, s ≤ t → a t - a s ∈ nonnegOrthant d) ∧
        ∀ᵐ ω ∂P, ∀ t, candidateDrift Y J t ω = a t := by
  let A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := candidateDrift Y J
  have hadapt : Adapted (Filtration.induced Y hYm) A := adapted_candidateDrift hYm hJm
  have hAmeas : ∀ t, Measurable (A t) := fun t ↦
    (hadapt t).mono ((Filtration.induced Y hYm).le t) le_rfl
  have hAind : HasIndepIncrements A P :=
    hasIndepIncrements_candidateDrift hYm hYind hYzero hYcad hYmono hJm hJc
  have hAcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω := by
    filter_upwards [hYcad, hYmono] with ω hcad hmono
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    have heq : (fun s ↦ A s ω) =
        fun s ↦ jumpCompensatedPath (fun r ↦ Y r ω) s := by
      funext s
      rw [show A s ω = candidateDriftPath J (fun r ↦ Y r ω) s from candidateDrift_eq_path Y J s ω,
        candidateDriftPath_eq_of_cadlag hJc hcad s]
      rfl
    rw [heq]
    exact continuousAt_jumpCompensatedPath hcad hmono t
  have hA0 : ∀ᵐ ω ∂P, A 0 ω = 0 := by
    filter_upwards [hYzero] with ω h0
    dsimp [A, candidateDrift]
    simp [h0]
  have hAmono : ∀ᵐ ω ∂P, ∀ s t, s ≤ t → A t ω - A s ω ∈ nonnegOrthant d := by
    filter_upwards [hYcad, hYmono] with ω hcad hmono
    intro s t hst
    exact candidateDrift_sub_mem_nonnegOrthant hJc hcad hmono hst
  have hAGauss : IsGaussianProcess A P :=
    Kallenberg.Internal.Brownian.isGaussianProcess_of_hasIndepIncrements
      hAmeas hA0 hAcont hAind
  let a : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun t ↦
    WithLp.toLp 2 fun i : Fin d ↦ ∫ ω, A t ω i ∂P
  have hae_mean : ∀ (t : ℝ≥0) (i : Fin d),
      ∀ᵐ ω ∂P, A t ω i = ∫ ω, A t ω i ∂P := by
    intro t i
    have hcoord : HasGaussianLaw (fun ω ↦ A t ω i) P :=
      (hAGauss.hasGaussianLaw_eval t).map_fun (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hnn : ∀ᵐ ω ∂P, 0 ≤ A t ω i := by
      filter_upwards [hAmono, hA0] with ω hmono hzero
      have hmem : A t ω - A 0 ω ∈ nonnegOrthant d := hmono 0 t bot_le
      simpa [hzero] using hmem i
    exact ae_eq_integral_of_hasGaussianLaw_of_ae_nonneg hcoord hnn
  have hGrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ i : Fin d,
      A (Real.toNNReal q) ω i = (a (Real.toNNReal q)) i := by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro i
    filter_upwards [hae_mean (Real.toNNReal q) i] with ω hω
    simpa [a] using hω
  let G : Set Ω := {ω | (∀ q : ℚ, ∀ i : Fin d,
      A (Real.toNNReal q) ω i = (a (Real.toNNReal q)) i) ∧
      Continuous (fun t ↦ A t ω) ∧ A 0 ω = 0 ∧
        ∀ s t, s ≤ t → A t ω - A s ω ∈ nonnegOrthant d}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hGrat, hAcont, hA0, hAmono] with ω hrat hcont h0 hmono
    exact ⟨hrat, hcont, h0, hmono⟩
  have hPG : P G = 1 := by
    have hcompl : P Gᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hG] with ω hω hmem
      exact hmem hω
    have := measure_of_measure_compl_eq_zero hcompl
    simpa using this
  have hGne : G.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : P G = 0 := by simp [h]
    rw [hPG] at this
    norm_num at this
  obtain ⟨ω0, hω0⟩ := hGne
  have hEq_on_G : ∀ ω ∈ G, ∀ t, A t ω = a t := by
    intro ω hω t
    refine PiLp.ext ?_
    intro i
    obtain ⟨q, hq, hqlim⟩ := exists_rat_seq_gt_tendsto_of_lt (lt_add_one t)
    have hq_gt : ∀ n, t < Real.toNNReal (q n) := fun n ↦ (hq n).1
    have hq_lim : Tendsto (fun n ↦ Real.toNNReal (q n)) atTop (𝓝 t) := hqlim.mono_right nhdsWithin_le_nhds
    let s : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (q n)
    have hsame (ω' : Ω) (hω' : ω' ∈ G) : A t ω' i = A t ω0 i := by
      have hvec : Tendsto (fun n ↦ A (s n) ω') atTop (𝓝 (A t ω')) :=
        (hω'.2.1.tendsto t).comp hq_lim
      have hvec0 : Tendsto (fun n ↦ A (s n) ω0) atTop (𝓝 (A t ω0)) :=
        (hω0.2.1.tendsto t).comp hq_lim
      have hc : Tendsto (fun n ↦ A (s n) ω' i) atTop (𝓝 (A t ω' i)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (A t ω')).comp hvec
      have hc0 : Tendsto (fun n ↦ A (s n) ω0 i) atTop (𝓝 (A t ω0 i)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (A t ω0)).comp hvec0
      have hseq_eq : (fun n ↦ A (s n) ω' i) = fun n ↦ A (s n) ω0 i := by
        funext n
        rw [hω'.1 (q n) i, hω0.1 (q n) i]
      rw [hseq_eq] at hc
      exact tendsto_nhds_unique hc hc0
    have hconst_ae : (fun ω' ↦ A t ω' i) =ᵐ[P] fun _ ↦ A t ω0 i := by
      filter_upwards [hG] with ω' hω'
      exact hsame ω' hω'
    have hint : ∫ ω', A t ω' i ∂P = A t ω0 i := by
      rw [integral_congr_ae hconst_ae]
      simp
    calc
      A t ω i = A t ω0 i := hsame ω hω
      _ = ∫ ω', A t ω' i ∂P := hint.symm
      _ = (a t) i := by rfl
  have ha_cont : Continuous a := by
    have hfun : a = fun t ↦ A t ω0 := by
      funext t
      exact (hEq_on_G ω0 hω0 t).symm
    rw [hfun]
    exact hω0.2.1
  have ha_zero : a 0 = 0 := by
    rw [← hEq_on_G ω0 hω0 0]
    exact hω0.2.2.1
  have ha_mono : ∀ s t, s ≤ t → a t - a s ∈ nonnegOrthant d := by
    intro s t hst
    have h := hω0.2.2.2 s t hst
    rwa [hEq_on_G ω0 hω0 t, hEq_on_G ω0 hω0 s] at h
  exact ⟨a, ha_cont, ha_zero, ha_mono, hG.mono fun ω hω ↦ hEq_on_G ω hω⟩

end Basic

end Kallenberg.Internal.LevyProcesses
