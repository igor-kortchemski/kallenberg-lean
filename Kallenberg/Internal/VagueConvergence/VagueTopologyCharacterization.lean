/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions

/-! # Auxiliary results

The vague topology is induced by countably many test functions; its Borel sets.

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueTopology`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

/-! ### Integrals of test functions -/

section General

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S]

/-- The integral of a bounded function with bounded support is finite, for a measure that is finite
on bounded sets. -/
theorem lintegral_lt_top_of_le_of_isBounded_support {S : Type*} [MeasurableSpace S] [Bornology S] {f : S → ℝ≥0} {C : ℝ≥0}
    (hC : ∀ s, f s ≤ C) (hb : Bornology.IsBounded (Function.support f)) {μ : Measure S} (hμ : μ.IsBoundedlyFinite) :
    ∫⁻ s, f s ∂μ < ∞ := by
  have hle : ∀ s, (f s : ℝ≥0∞) ≤ (Function.support f).indicator (fun _ ↦ (C : ℝ≥0∞)) s := by
    intro s
    by_cases hs : s ∈ Function.support f
    · rw [indicator_of_mem hs]
      exact_mod_cast hC s
    · rw [Function.notMem_support.1 hs]
      simp
  calc ∫⁻ s, f s ∂μ ≤ ∫⁻ s, (Function.support f).indicator (fun _ ↦ (C : ℝ≥0∞)) s ∂μ := lintegral_mono hle
    _ ≤ C * μ (Function.support f) := lintegral_indicator_const_le _ _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top (hμ.measure_lt_top_of_isBounded hb)

/-- Check of `IsVagueTestFunction`: the integral of such a function for a measure that is finite on
bounded sets is finite. -/
theorem lintegral_lt_top_of_isVagueTestFunction {f : S → ℝ≥0}
    (hf : IsVagueTestFunction f) {μ : Measure S} (hμ : μ.IsBoundedlyFinite) : ∫⁻ s, f s ∂μ < ∞ := by
  obtain ⟨C, hC⟩ := hf.exists_le
  exact lintegral_lt_top_of_le_of_isBounded_support hC hf.isBounded_support hμ

/-- The integral of a test function is a continuous function of the measure, for the vague topology.
-/
theorem continuous_lintegral_of_isVagueTestFunction {f : S → ℝ≥0} (hf : IsVagueTestFunction f) :
    Continuous fun μ : BoundedlyFiniteMeasure S ↦ ∫⁻ s, f s ∂(μ : Measure S) := by
  have h : Continuous fun (μ : BoundedlyFiniteMeasure S) (f : {f : S → ℝ≥0 // IsVagueTestFunction f}) ↦
      ∫⁻ s, f.1 s ∂(μ : Measure S) := continuous_induced_dom
  exact (continuous_apply (⟨f, hf⟩ : {f : S → ℝ≥0 // IsVagueTestFunction f})).comp h

/-- Convergence for the vague topology is the convergence of the integrals of all the test
functions. -/
theorem tendsto_boundedlyFiniteMeasure_iff {ι : Type*} {l : Filter ι} {μ : ι → BoundedlyFiniteMeasure S}
    {ν : BoundedlyFiniteMeasure S} :
    Tendsto μ l (𝓝 ν) ↔ ∀ f : S → ℝ≥0, IsVagueTestFunction f →
      Tendsto (fun i ↦ ∫⁻ s, f s ∂(μ i : Measure S)) l (𝓝 (∫⁻ s, f s ∂(ν : Measure S))) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  exact ⟨fun h f hf ↦ h ⟨f, hf⟩, fun h f ↦ h f.1 f.2⟩

/-- The zero function is a test function. -/
theorem isVagueTestFunction_zero {S : Type*} [TopologicalSpace S] [Bornology S] :
    IsVagueTestFunction (fun _ : S ↦ (0 : ℝ≥0)) where
  continuous := continuous_const
  exists_le := ⟨0, fun _ ↦ le_rfl⟩
  isBounded_support := by simp

end General

/-! ### Cutoffs -/

section Cutoff

variable {S : Type*} [PseudoMetricSpace S]

/-- The radial cutoff `max 0 (min 1 (N + 1 - d(x, x₀)))`: it is `1` on the closed ball of radius `N`
about `x₀`, and `0` outside the open ball of radius `N + 1`. -/
noncomputable def radialCutoff (x₀ : S) (N : ℕ) (x : S) : ℝ≥0 :=
  Real.toNNReal (min 1 (N + 1 - dist x x₀))

/-- The radial cutoffs are continuous. -/
theorem continuous_radialCutoff (x₀ : S) (N : ℕ) : Continuous (radialCutoff x₀ N) := by
  unfold radialCutoff
  fun_prop

/-- The radial cutoffs are at most `1`. -/
theorem radialCutoff_le_one (x₀ : S) (N : ℕ) (x : S) : radialCutoff x₀ N x ≤ 1 :=
  Real.toNNReal_le_one.2 (min_le_left _ _)

/-- The radial cutoff is `1` on the closed ball of radius `N`. -/
theorem radialCutoff_eq_one {x₀ : S} {N : ℕ} {x : S} (hx : x ∈ Metric.closedBall x₀ N) : radialCutoff x₀ N x = 1 := by
  have h : dist x x₀ ≤ N := hx
  rw [radialCutoff, min_eq_left (by linarith), Real.toNNReal_one]

/-- The radial cutoff is `0` outside the open ball of radius `N + 1`. -/
theorem radialCutoff_eq_zero {x₀ : S} {N : ℕ} {x : S} (hx : x ∉ Metric.ball x₀ (N + 1)) : radialCutoff x₀ N x = 0 := by
  have h : (N : ℝ) + 1 ≤ dist x x₀ := not_lt.1 hx
  exact Real.toNNReal_of_nonpos ((min_le_right _ _).trans (by linarith))

/-- The support of the radial cutoff is contained in the open ball of radius `N + 1`. -/
theorem support_radialCutoff_subset (x₀ : S) (N : ℕ) : Function.support (radialCutoff x₀ N) ⊆ Metric.ball x₀ (N + 1) :=
  fun _ hx ↦ by_contra fun h ↦ hx (radialCutoff_eq_zero h)

/-- The radial cutoffs increase with the radius. -/
theorem monotone_radialCutoff (x₀ : S) : Monotone (radialCutoff x₀) := by
  intro M N h x
  have h' : (M : ℝ) ≤ N := by exact_mod_cast h
  exact Real.toNNReal_le_toNNReal (min_le_min le_rfl (by linarith))

/-- The radial cutoffs are test functions. -/
theorem isVagueTestFunction_radialCutoff (x₀ : S) (N : ℕ) : IsVagueTestFunction (radialCutoff x₀ N) where
  continuous := continuous_radialCutoff x₀ N
  exists_le := ⟨1, radialCutoff_le_one x₀ N⟩
  isBounded_support := Metric.isBounded_ball.subset (support_radialCutoff_subset x₀ N)

/-- The indicator of a bounded open set is the supremum of an increasing sequence of test functions.
-/
theorem exists_monotone_isVagueTestFunction_iSup_eq_indicator {G : Set S} (hG : IsOpen G) (hb : Bornology.IsBounded G) :
    ∃ f : ℕ → S → ℝ≥0, (∀ n, IsVagueTestFunction (f n)) ∧ Monotone f ∧
      ∀ x, ⨆ n, (f n x : ℝ≥0∞) = G.indicator 1 x := by
  have hne : ∀ (n : ℕ) (x : S), min 1 ((n : ℝ≥0∞) * Metric.infEDist x Gᶜ) ≠ ∞ :=
    fun n x ↦ ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  have hzero : ∀ (n : ℕ), ∀ x ∉ G, min 1 ((n : ℝ≥0∞) * Metric.infEDist x Gᶜ) = 0 := by
    intro n x hx
    rw [Metric.infEDist_zero_of_mem (show x ∈ Gᶜ from hx), mul_zero]
    simp
  refine ⟨fun n x ↦ (min 1 ((n : ℝ≥0∞) * Metric.infEDist x Gᶜ)).toNNReal, fun n ↦ ⟨?_, ⟨1, fun x ↦ ?_⟩, ?_⟩, ?_, ?_⟩
  · exact ENNReal.continuousOn_toNNReal.comp_continuous
      (continuous_const.min ((ENNReal.continuous_const_mul (ENNReal.natCast_ne_top n)).comp Metric.continuous_infEDist)) (hne n)
  · exact ENNReal.toNNReal_mono ENNReal.one_ne_top (min_le_left _ _)
  · refine hb.subset fun x hx ↦ by_contra fun h ↦ hx ?_
    simp only [hzero n x h, ENNReal.toNNReal_zero]
  · intro m n h x
    exact ENNReal.toNNReal_mono (hne n x) (min_le_min le_rfl (by gcongr))
  · intro x
    simp only [ENNReal.coe_toNNReal (hne _ x)]
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx, Pi.one_apply]
      refine le_antisymm (iSup_le fun n ↦ min_le_left _ _) ?_
      have hpos : Metric.infEDist x Gᶜ ≠ 0 := fun h ↦
        (Metric.mem_iff_infEDist_zero_of_closed hG.isClosed_compl).2 h hx
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hpos ENNReal.one_ne_top
      exact le_iSup_of_le n (le_min le_rfl hn.le)
    · rw [indicator_of_notMem hx]
      simp only [hzero _ x hx, ciSup_const]

end Cutoff

/-! ### Test functions determine the measures and the σ-field -/

section Measurability

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- The mass of a bounded open set is the supremum of the integrals of a sequence of test functions,
the same for all measures. -/
theorem exists_isVagueTestFunction_measure_eq_iSup_lintegral {G : Set S} (hG : IsOpen G) (hb : Bornology.IsBounded G) :
    ∃ f : ℕ → S → ℝ≥0, (∀ n, IsVagueTestFunction (f n)) ∧ ∀ μ : Measure S, μ G = ⨆ n, ∫⁻ s, f n s ∂μ := by
  obtain ⟨f, hf, hmono, hsup⟩ := exists_monotone_isVagueTestFunction_iSup_eq_indicator hG hb
  refine ⟨f, hf, fun μ ↦ ?_⟩
  rw [← lintegral_iSup (fun n ↦ (hf n).continuous.measurable.coe_nnreal_ennreal)
    (fun m n h x ↦ ENNReal.coe_le_coe.2 (hmono h x))]
  simp_rw [hsup]
  exact (lintegral_indicator_one hG.measurableSet).symm

/-- Two measures, one of which is finite on bounded sets, are equal if they integrate every test
function to the same value. The space need not be separable. -/
theorem ext_of_forall_isVagueTestFunction {μ ν : Measure S} (hμ : μ.IsBoundedlyFinite)
    (h : ∀ f : S → ℝ≥0, IsVagueTestFunction f → ∫⁻ s, f s ∂μ = ∫⁻ s, f s ∂ν) : μ = ν := by
  have hopen : ∀ G : Set S, IsOpen G → Bornology.IsBounded G → μ G = ν G := by
    intro G hG hb
    obtain ⟨f, hf, hsup⟩ := exists_isVagueTestFunction_measure_eq_iSup_lintegral hG hb
    rw [hsup μ, hsup ν]
    exact iSup_congr fun n ↦ h _ (hf n)
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · exact Subsingleton.elim _ _
  · refine Measure.ext_of_iUnion_eq_univ (Metric.iUnion_ball_nat x₀) fun n ↦ ?_
    have : IsFiniteMeasure (μ.restrict (Metric.ball x₀ n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hμ.measure_lt_top_of_isBounded Metric.isBounded_ball⟩
    refine ext_of_generate_finite {s : Set S | IsOpen s} BorelSpace.measurable_eq isPiSystem_isOpen (fun G hG ↦ ?_) ?_
    · have hG' : IsOpen G := hG
      rw [Measure.restrict_apply hG'.measurableSet, Measure.restrict_apply hG'.measurableSet]
      exact hopen _ (hG'.inter Metric.isOpen_ball) (Metric.isBounded_ball.subset inter_subset_right)
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact hopen _ Metric.isOpen_ball Metric.isBounded_ball

/-- A map into the measures that are finite on bounded sets is measurable if the integrals of the
test functions are measurable. The space need not be separable. -/
theorem measurable_of_forall_isVagueTestFunction {α : Type*} [MeasurableSpace α] {κ : α → Measure S}
    (hκ : ∀ a, (κ a).IsBoundedlyFinite)
    (h : ∀ f : S → ℝ≥0, IsVagueTestFunction f → Measurable fun a ↦ ∫⁻ s, f s ∂κ a) : Measurable κ := by
  have hopen : ∀ G : Set S, IsOpen G → Bornology.IsBounded G → Measurable fun a ↦ κ a G := by
    intro G hG hb
    obtain ⟨f, hf, hsup⟩ := exists_isVagueTestFunction_measure_eq_iSup_lintegral hG hb
    simp_rw [hsup]
    exact Measurable.iSup fun n ↦ h _ (hf n)
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · exact measurable_of_subsingleton_codomain _
  · have hres : ∀ n : ℕ, Measurable fun a ↦ (κ a).restrict (Metric.ball x₀ n) := by
      intro n
      have : ∀ a, IsFiniteMeasure ((κ a).restrict (Metric.ball x₀ n)) := fun a ↦
        ⟨by rw [Measure.restrict_apply_univ]; exact (hκ a).measure_lt_top_of_isBounded Metric.isBounded_ball⟩
      refine Measurable.measure_of_isPiSystem (S := {s : Set S | IsOpen s}) BorelSpace.measurable_eq isPiSystem_isOpen
        (fun G hG ↦ ?_) ?_
      · have hG' : IsOpen G := hG
        simp_rw [Measure.restrict_apply hG'.measurableSet]
        exact hopen _ (hG'.inter Metric.isOpen_ball) (Metric.isBounded_ball.subset inter_subset_right)
      · simp_rw [Measure.restrict_apply_univ]
        exact hopen _ Metric.isOpen_ball Metric.isBounded_ball
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hmono : Monotone fun n : ℕ ↦ B ∩ Metric.ball x₀ n := fun m n hmn ↦
      inter_subset_inter_right B (Metric.ball_subset_ball (by exact_mod_cast hmn))
    have heq : (fun a ↦ κ a B) = fun a ↦ ⨆ n : ℕ, (κ a).restrict (Metric.ball x₀ n) B := by
      funext a
      simp_rw [Measure.restrict_apply hB]
      rw [← hmono.measure_iUnion, ← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
    rw [heq]
    exact Measurable.iSup fun n ↦ (Measure.measurable_coe hB).comp (hres n)

end Measurability

section Separation

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- [kallenberg2021], Lemma A5.5 (iii), last assertion: the σ-field of `𝓜_S` is also generated by
the maps `μ ↦ μ f`, for `f` in `Ĉ_S`. The space need not be separable. -/
theorem measurableSpace_boundedlyFiniteMeasure_eq_iSup_comap :
    (BoundedlyFiniteMeasure.instMeasurableSpace : MeasurableSpace (BoundedlyFiniteMeasure S)) =
      ⨆ f : {f : S → ℝ≥0 // IsVagueTestFunction f},
        MeasurableSpace.comap (fun μ : BoundedlyFiniteMeasure S ↦ ∫⁻ s, f.1 s ∂(μ : Measure S)) inferInstance := by
  refine le_antisymm ?_ (iSup_le fun f ↦ ?_)
  · refine Measurable.comap_le ?_
    refine @measurable_of_forall_isVagueTestFunction S _ _ _ (BoundedlyFiniteMeasure S) (_) _ (fun μ ↦ μ.2) fun f hf ↦ ?_
    exact Measurable.of_comap_le (le_iSup (fun f : {f : S → ℝ≥0 // IsVagueTestFunction f} ↦
      MeasurableSpace.comap (fun μ : BoundedlyFiniteMeasure S ↦ ∫⁻ s, f.1 s ∂(μ : Measure S)) inferInstance) ⟨f, hf⟩)
  · exact ((Measure.measurable_lintegral f.2.continuous.measurable.coe_nnreal_ennreal).comp
      measurable_subtype_coe).comap_le

/-- The vague topology of a metric space is Hausdorff. The space need not be separable. -/
theorem t2Space_boundedlyFiniteMeasure : T2Space (BoundedlyFiniteMeasure S) := by
  refine T2Space.of_injective_continuous
    (f := fun (μ : BoundedlyFiniteMeasure S) (f : {f : S → ℝ≥0 // IsVagueTestFunction f}) ↦ ∫⁻ s, f.1 s ∂(μ : Measure S))
    (fun μ ν h ↦ ?_) continuous_induced_dom
  exact Subtype.ext (ext_of_forall_isVagueTestFunction μ.2 fun f hf ↦ congrFun h ⟨f, hf⟩)

end Separation

/-! ### A countable family of bumps -/

section Bumps

variable {S : Type*} [PseudoMetricSpace S] [TopologicalSpace.SeparableSpace S] [Nonempty S]

/-- The bump `q · max 0 (1 - (m + 1) d(x, x_i))` of height `q` about the point `x_i` of a dense
sequence, for `b = (q, m, i)`. -/
noncomputable def rationalBump (b : ℚ × ℕ × ℕ) (x : S) : ℝ≥0 :=
  Real.toNNReal b.1 * Real.toNNReal (1 - (b.2.1 + 1) * dist x (TopologicalSpace.denseSeq S b.2.2))

/-- The maximum of finitely many bumps. These functions form a countable family of test functions.
-/
noncomputable def rationalBumpMax (J : Finset (ℚ × ℕ × ℕ)) (x : S) : ℝ≥0 :=
  J.sup fun b ↦ rationalBump b x

omit [TopologicalSpace.SeparableSpace S] [Nonempty S] in
private lemma one_sub_mul_dist_pos_iff {m : ℕ} {x y : S} : 0 < 1 - ((m : ℝ) + 1) * dist x y ↔ dist x y < 1 / ((m : ℝ) + 1) := by
  rw [sub_pos, lt_div_iff₀ (by positivity), mul_comm]

/-- The maxima of bumps are test functions. -/
theorem isVagueTestFunction_rationalBumpMax (J : Finset (ℚ × ℕ × ℕ)) : IsVagueTestFunction (rationalBumpMax (S := S) J) where
  continuous := by
    unfold rationalBumpMax
    refine Continuous.finset_sup_apply fun b _ ↦ ?_
    unfold rationalBump
    fun_prop
  exists_le := by
    refine ⟨J.sup fun b ↦ Real.toNNReal b.1, fun x ↦ Finset.sup_mono_fun fun b _ ↦ ?_⟩
    refine mul_le_of_le_one_right zero_le (Real.toNNReal_le_one.2 ?_)
    have : 0 ≤ ((b.2.1 : ℝ) + 1) * dist x (TopologicalSpace.denseSeq S b.2.2) := by positivity
    linarith
  isBounded_support := by
    refine ((Bornology.isBounded_biUnion_finset J).2 fun b _ ↦
      Metric.isBounded_ball (x := TopologicalSpace.denseSeq S b.2.2) (r := 1 / ((b.2.1 : ℝ) + 1))).subset fun x hx ↦ ?_
    by_contra hnot
    refine hx ?_
    simp only [mem_iUnion, not_exists] at hnot
    refine le_antisymm (Finset.sup_le fun b hb ↦ ?_) zero_le
    have h : ¬ 0 < 1 - ((b.2.1 : ℝ) + 1) * dist x (TopologicalSpace.denseSeq S b.2.2) := fun h ↦
      hnot b hb (one_sub_mul_dist_pos_iff.1 h)
    rw [rationalBump, Real.toNNReal_of_nonpos (not_lt.1 h), mul_zero]

/-- At a point where `f` is continuous, `f` is the supremum of the bumps below `f`. -/
private lemma exists_rationalBump_le_of_lt {f : S → ℝ≥0} {x : S} (hx : ContinuousAt f x) {r : ℝ≥0} (hr : r < f x) :
    ∃ b : ℚ × ℕ × ℕ, (∀ y, rationalBump b y ≤ f y) ∧ r < rationalBump b x := by
  obtain ⟨q, hrq, hqf⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hr)
  have hrq' : r < Real.toNNReal q := (Real.lt_toNNReal_iff_coe_lt).2 hrq
  have hqf' : Real.toNNReal q < f x := (Real.toNNReal_lt_iff_lt_coe (r.2.trans hrq.le)).2 hqf
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hx.eventually (lt_mem_nhds hqf'))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
  let g : S → ℝ≥0 := fun z ↦ Real.toNNReal q * Real.toNNReal (1 - ((m : ℝ) + 1) * dist x z)
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hgx : r < g x := by simpa [g] using hrq'
  have hopen : IsOpen {z | r < g z ∧ dist x z < δ / 2} :=
    (isOpen_lt continuous_const hg).inter (isOpen_lt (continuous_const.dist continuous_id) continuous_const)
  obtain ⟨i, hi, hi'⟩ := (TopologicalSpace.denseRange_denseSeq S).exists_mem_open hopen
    ⟨x, hgx, by rw [dist_self]; exact half_pos hδ⟩
  refine ⟨(q, m, i), fun y ↦ ?_, hi⟩
  by_cases hy : 0 < 1 - ((m : ℝ) + 1) * dist y (TopologicalSpace.denseSeq S i)
  · have hd : dist y (TopologicalSpace.denseSeq S i) < 1 / ((m : ℝ) + 1) := one_sub_mul_dist_pos_iff.1 hy
    have hyx : dist y x < δ := by
      have := dist_triangle_right y x (TopologicalSpace.denseSeq S i)
      linarith
    refine le_trans (mul_le_of_le_one_right zero_le (Real.toNNReal_le_one.2 ?_)) (hball hyx).le
    have : 0 ≤ ((m : ℝ) + 1) * dist y (TopologicalSpace.denseSeq S i) := by positivity
    simpa using this
  · have h0 : rationalBump (q, m, i) y = 0 := by
      rw [rationalBump, Real.toNNReal_of_nonpos (not_lt.1 hy), mul_zero]
    rw [h0]
    exact zero_le

/-- Every function `f ≥ 0` has an increasing sequence of maxima of bumps below it, whose supremum is
`f` at each point where `f` is continuous. No regularity of `f` is assumed. -/
theorem exists_monotone_rationalBumpMax (f : S → ℝ≥0) :
    ∃ J : ℕ → Finset (ℚ × ℕ × ℕ), Monotone (fun k ↦ rationalBumpMax (S := S) (J k)) ∧ (∀ k x, rationalBumpMax (J k) x ≤ f x) ∧
      ∀ x, ContinuousAt f x → ⨆ k, (rationalBumpMax (J k) x : ℝ≥0∞) = f x := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℕ × ℕ)
  let J : ℕ → Finset (ℚ × ℕ × ℕ) := fun k ↦ ((Finset.range k).image e).filter fun b ↦ ∀ y : S, rationalBump b y ≤ f y
  have hle : ∀ k x, rationalBumpMax (J k) x ≤ f x := fun k x ↦
    Finset.sup_le fun b hb ↦ (Finset.mem_filter.1 hb).2 x
  refine ⟨J, fun k l hkl x ↦ Finset.sup_mono ?_, hle, fun x hx ↦ ?_⟩
  · exact Finset.filter_subset_filter _ (Finset.image_subset_image (Finset.range_mono hkl))
  · refine le_antisymm (iSup_le fun k ↦ ENNReal.coe_le_coe.2 (hle k x)) (le_of_forall_lt fun r hr ↦ ?_)
    lift r to ℝ≥0 using (hr.trans ENNReal.coe_lt_top).ne
    obtain ⟨b, hb, hrb⟩ := exists_rationalBump_le_of_lt hx (ENNReal.coe_lt_coe.1 hr)
    obtain ⟨k, rfl⟩ := he b
    refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hrb) (le_iSup_of_le (k + 1) (ENNReal.coe_le_coe.2 ?_))
    refine Finset.le_sup (f := fun b ↦ rationalBump b x) (Finset.mem_filter.2 ⟨?_, hb⟩)
    exact Finset.mem_image_of_mem e (Finset.mem_range.2 k.lt_succ_self)

end Bumps

/-! ### The key lemma -/

section Key

variable {S : Type*} [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- The lower bound of the key lemma: the lower semicontinuity of the integral along the bumps. The
function need not be bounded. -/
theorem eventually_lt_lintegral_of_tendsto_rationalBumpMax [Nonempty S] {ι : Type*} {l : Filter ι} {μ : ι → Measure S} {ν : Measure S}
    (hH : ∀ J : Finset (ℚ × ℕ × ℕ), Tendsto (fun i ↦ ∫⁻ s, rationalBumpMax J s ∂μ i) l (𝓝 (∫⁻ s, rationalBumpMax J s ∂ν)))
    {f : S → ℝ≥0} (hd : ν {s | ¬ ContinuousAt f s} = 0) {a : ℝ≥0∞} (ha : a < ∫⁻ s, f s ∂ν) :
    ∀ᶠ i in l, a < ∫⁻ s, f s ∂μ i := by
  obtain ⟨J, hmono, hle, hsup⟩ := exists_monotone_rationalBumpMax f
  have hae : (fun s ↦ ⨆ k, (rationalBumpMax (J k) s : ℝ≥0∞)) =ᵐ[ν] fun s ↦ (f s : ℝ≥0∞) := by
    have h : ∀ᵐ s ∂ν, ContinuousAt f s := hd
    filter_upwards [h] with s hs using hsup s hs
  rw [← lintegral_congr_ae hae, lintegral_iSup
    (fun k ↦ (isVagueTestFunction_rationalBumpMax (J k)).continuous.measurable.coe_nnreal_ennreal)
    (fun k m h s ↦ ENNReal.coe_le_coe.2 (hmono h s))] at ha
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 ha
  filter_upwards [(hH (J k)).eventually (lt_mem_nhds hk)] with i hi
  exact hi.trans_le (lintegral_mono fun s ↦ ENNReal.coe_le_coe.2 (hle k s))

/-- The key lemma: if the integrals of the maxima of bumps and of the radial cutoffs converge along
a filter, then so do those of every bounded measurable function with bounded support, whose set of
discontinuities is null for the limit. Only the limit is assumed to be finite on bounded sets. -/
theorem tendsto_lintegral_of_tendsto_rationalBumpMax [Nonempty S] {ι : Type*} {l : Filter ι} {μ : ι → Measure S} {ν : Measure S}
    (hν : ν.IsBoundedlyFinite)
    (hH : ∀ J : Finset (ℚ × ℕ × ℕ), Tendsto (fun i ↦ ∫⁻ s, rationalBumpMax J s ∂μ i) l (𝓝 (∫⁻ s, rationalBumpMax J s ∂ν)))
    {x₀ : S} (hχ : ∀ N : ℕ, Tendsto (fun i ↦ ∫⁻ s, radialCutoff x₀ N s ∂μ i) l (𝓝 (∫⁻ s, radialCutoff x₀ N s ∂ν)))
    {f : S → ℝ≥0} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ s, f s ≤ C) (hb : Bornology.IsBounded (Function.support f))
    (hd : ν {s | ¬ ContinuousAt f s} = 0) :
    Tendsto (fun i ↦ ∫⁻ s, f s ∂μ i) l (𝓝 (∫⁻ s, f s ∂ν)) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall x₀
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have hfχ : ∀ s, f s ≤ C * radialCutoff x₀ N s := by
    intro s
    by_cases hs : s ∈ Function.support f
    · rw [radialCutoff_eq_one (Metric.closedBall_subset_closedBall hN (hR hs)), mul_one]
      exact hC s
    · rw [Function.notMem_support.1 hs]
      exact zero_le
  let g : S → ℝ≥0 := fun s ↦ C * radialCutoff x₀ N s - f s
  have hadd : ∀ ρ : Measure S, ∫⁻ s, f s ∂ρ + ∫⁻ s, g s ∂ρ = C * ∫⁻ s, radialCutoff x₀ N s ∂ρ := by
    intro ρ
    rw [← lintegral_add_left hf.coe_nnreal_ennreal,
      ← lintegral_const_mul _ (continuous_radialCutoff x₀ N).measurable.coe_nnreal_ennreal]
    refine lintegral_congr fun s ↦ ?_
    rw [← ENNReal.coe_add, ← ENNReal.coe_mul, add_tsub_cancel_of_le (hfχ s)]
  have hgd : ν {s | ¬ ContinuousAt g s} = 0 := by
    have hsub : {s | ¬ ContinuousAt g s} ⊆ {s | ¬ ContinuousAt f s} := fun s hs hfs ↦
      hs (((continuous_const.mul (continuous_radialCutoff x₀ N)).continuousAt).sub hfs)
    exact measure_mono_null hsub hd
  have hfin : C * ∫⁻ s, radialCutoff x₀ N s ∂ν ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (lintegral_lt_top_of_isVagueTestFunction (isVagueTestFunction_radialCutoff x₀ N) hν).ne
  have hgfin : ∫⁻ s, g s ∂ν ≠ ∞ := ne_top_of_le_ne_top hfin (by rw [← hadd ν]; exact le_add_self)
  have hmin : ∀ h : S → ℝ≥0, ν {s | ¬ ContinuousAt h s} = 0 →
      Tendsto (fun i ↦ min (∫⁻ s, h s ∂μ i) (∫⁻ s, h s ∂ν)) l (𝓝 (∫⁻ s, h s ∂ν)) := by
    intro h hh
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ Eventually.of_forall fun i ↦ (min_le_right _ _).trans_lt ha⟩
    filter_upwards [eventually_lt_lintegral_of_tendsto_rationalBumpMax hH hh ha] with i hi using lt_min hi ha
  have hupper : Tendsto (fun i ↦ C * ∫⁻ s, radialCutoff x₀ N s ∂μ i - min (∫⁻ s, g s ∂μ i) (∫⁻ s, g s ∂ν)) l
      (𝓝 (∫⁻ s, f s ∂ν)) := by
    have h := ENNReal.Tendsto.sub (ENNReal.Tendsto.const_mul (hχ N) (Or.inr ENNReal.coe_ne_top)) (hmin g hgd) (Or.inl hfin)
    rwa [← hadd ν, ENNReal.add_sub_cancel_right hgfin] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hmin f hd) hupper (fun i ↦ min_le_left _ _) fun i ↦ ?_
  refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hgfin (min_le_right _ _)) ?_
  rw [← hadd (μ i)]
  gcongr
  exact min_le_left _ _

/-- Convergence for the vague topology implies the convergence of the integrals of every bounded
measurable function with bounded support, whose set of discontinuities is null for the limit. -/
theorem tendsto_lintegral_of_tendsto_of_measure_not_continuousAt_eq_zero {ι : Type*} {l : Filter ι}
    {μ : ι → BoundedlyFiniteMeasure S} {ν : BoundedlyFiniteMeasure S} (h : Tendsto μ l (𝓝 ν)) {f : S → ℝ≥0} (hf : Measurable f)
    {C : ℝ≥0} (hC : ∀ s, f s ≤ C) (hb : Bornology.IsBounded (Function.support f))
    (hd : (ν : Measure S) {s | ¬ ContinuousAt f s} = 0) :
    Tendsto (fun i ↦ ∫⁻ s, f s ∂(μ i : Measure S)) l (𝓝 (∫⁻ s, f s ∂(ν : Measure S))) := by
  rw [tendsto_boundedlyFiniteMeasure_iff] at h
  rcases isEmpty_or_nonempty S with hS | hS
  · exact h f ⟨continuous_of_discreteTopology, ⟨C, hC⟩, hb⟩
  · exact tendsto_lintegral_of_tendsto_rationalBumpMax (x₀ := hS.some) ν.2
      (fun J ↦ h _ (isVagueTestFunction_rationalBumpMax J)) (fun N ↦ h _ (isVagueTestFunction_radialCutoff _ N)) hf hC hb hd

/-- Convergence for the vague topology implies the convergence of the masses of every bounded
measurable set whose boundary is null for the limit. -/
theorem tendsto_measure_of_tendsto_of_measure_frontier_eq_zero {ι : Type*} {l : Filter ι}
    {μ : ι → BoundedlyFiniteMeasure S} {ν : BoundedlyFiniteMeasure S} (h : Tendsto μ l (𝓝 ν)) {B : Set S} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) (hd : (ν : Measure S) (frontier B) = 0) :
    Tendsto (fun i ↦ (μ i : Measure S) B) l (𝓝 ((ν : Measure S) B)) := by
  have hint : ∀ ρ : Measure S, ∫⁻ s, (B.indicator (fun _ ↦ (1 : ℝ≥0)) s : ℝ≥0) ∂ρ = ρ B := by
    intro ρ
    rw [← lintegral_indicator_one hB]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ B <;> simp [hs]
  have hsub : {s | ¬ ContinuousAt (B.indicator fun _ ↦ (1 : ℝ≥0)) s} ⊆ frontier B := by
    intro s hs
    by_contra hs'
    refine hs ?_
    by_cases hsB : s ∈ B
    · have hmem : B ∈ 𝓝 s := mem_interior_iff_mem_nhds.1 (by_contra fun hi ↦ hs' ⟨subset_closure hsB, hi⟩)
      refine (continuousAt_const (y := (1 : ℝ≥0))).congr ?_
      filter_upwards [hmem] with y hy
      simp [hy]
    · have hmem : Bᶜ ∈ 𝓝 s := by
        refine mem_interior_iff_mem_nhds.1 ?_
        rw [interior_compl]
        exact fun hc ↦ hs' ⟨hc, fun hi ↦ hsB (interior_subset hi)⟩
      refine (continuousAt_const (y := (0 : ℝ≥0))).congr ?_
      filter_upwards [hmem] with y hy
      simp [show y ∉ B from hy]
  have key := tendsto_lintegral_of_tendsto_of_measure_not_continuousAt_eq_zero h (f := B.indicator fun _ ↦ (1 : ℝ≥0))
    (measurable_const.indicator hB) (C := 1) (fun s ↦ indicator_le_self' (fun _ _ ↦ zero_le) s)
    (hb.subset support_indicator_subset) (measure_mono_null hsub hd)
  simpa only [hint] using key

end Key

/-! ### The vague topology is induced by a sequence of test functions -/

section Embedding

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- The vague topology is induced by the integrals of any sequence of test functions that contains
the maxima of bumps and the radial cutoffs about a point. -/
theorem isEmbedding_lintegral_of_forall_mem_range [Nonempty S] {g : ℕ → S → ℝ≥0} (hg : ∀ n, IsVagueTestFunction (g n))
    (hH : ∀ J, rationalBumpMax J ∈ range g) {x₀ : S} (hχ : ∀ N, radialCutoff x₀ N ∈ range g) :
    Topology.IsEmbedding fun (μ : BoundedlyFiniteMeasure S) (n : ℕ) ↦ ∫⁻ s, g n s ∂(μ : Measure S) := by
  have hcont : Continuous fun (μ : BoundedlyFiniteMeasure S) (n : ℕ) ↦ ∫⁻ s, g n s ∂(μ : Measure S) :=
    continuous_pi fun n ↦ continuous_lintegral_of_isVagueTestFunction (hg n)
  have hind : Topology.IsInducing fun (μ : BoundedlyFiniteMeasure S) (n : ℕ) ↦ ∫⁻ s, g n s ∂(μ : Measure S) := by
    refine Topology.isInducing_iff_nhds.2 fun ν ↦ le_antisymm (hcont.tendsto ν).le_comap ?_
    have hev : ∀ h ∈ range g, Tendsto (fun μ : BoundedlyFiniteMeasure S ↦ ∫⁻ s, h s ∂(μ : Measure S))
        (comap (fun (μ : BoundedlyFiniteMeasure S) (n : ℕ) ↦ ∫⁻ s, g n s ∂(μ : Measure S))
          (𝓝 fun n ↦ ∫⁻ s, g n s ∂(ν : Measure S))) (𝓝 (∫⁻ s, h s ∂(ν : Measure S))) := by
      rintro _ ⟨n, rfl⟩
      exact ((continuous_apply n).tendsto fun n ↦ ∫⁻ s, g n s ∂(ν : Measure S)).comp tendsto_comap
    refine tendsto_id'.1 (tendsto_boundedlyFiniteMeasure_iff.2 fun f hf ↦ ?_)
    obtain ⟨C, hC⟩ := hf.exists_le
    refine tendsto_lintegral_of_tendsto_rationalBumpMax ν.2 (fun J ↦ hev _ (hH J)) (fun N ↦ hev _ (hχ N))
      hf.continuous.measurable hC hf.isBounded_support ?_
    simp [hf.continuous.continuousAt]
  have := t2Space_boundedlyFiniteMeasure (S := S)
  exact ⟨hind, hind.injective⟩

/-- The vague topology is induced by the integrals of a sequence of test functions, which may be
asked to contain a given countable set of test functions. -/
theorem exists_seq_isEmbedding_lintegral {T : Set (S → ℝ≥0)} (hT : T.Countable) (hTf : ∀ f ∈ T, IsVagueTestFunction f) :
    ∃ g : ℕ → S → ℝ≥0, (∀ n, IsVagueTestFunction (g n)) ∧ T ⊆ range g ∧
      Topology.IsEmbedding fun (μ : BoundedlyFiniteMeasure S) (n : ℕ) ↦ ∫⁻ s, g n s ∂(μ : Measure S) := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · obtain ⟨g, hg⟩ := (hT.insert fun _ : S ↦ (0 : ℝ≥0)).exists_eq_range (insert_nonempty _ _)
    refine ⟨g, fun n ↦ ?_, (subset_insert _ _).trans hg.subset, ?_⟩
    · rcases hg.symm.subset (mem_range_self n) with h | h
      · rw [h]
        exact isVagueTestFunction_zero
      · exact hTf _ h
    · have : Subsingleton (BoundedlyFiniteMeasure S) := ⟨fun μ ν ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      exact Topology.IsEmbedding.of_subsingleton _
  · have : Nonempty S := ⟨x₀⟩
    obtain ⟨g, hg⟩ := ((hT.union (countable_range fun J ↦ rationalBumpMax (S := S) J)).union
      (countable_range (radialCutoff x₀))).exists_eq_range ⟨_, Or.inr (mem_range_self 0)⟩
    refine ⟨g, fun n ↦ ?_, fun f hf ↦ hg.subset (Or.inl (Or.inl hf)), ?_⟩
    · rcases hg.symm.subset (mem_range_self n) with (h | ⟨J, h⟩) | ⟨N, h⟩
      · exact hTf _ h
      · rw [← h]
        exact isVagueTestFunction_rationalBumpMax J
      · rw [← h]
        exact isVagueTestFunction_radialCutoff x₀ N
    · refine isEmbedding_lintegral_of_forall_mem_range (x₀ := x₀) (fun n ↦ ?_) (fun J ↦ hg.subset (Or.inl (Or.inr ⟨J, rfl⟩)))
        fun N ↦ hg.subset (Or.inr ⟨N, rfl⟩)
      rcases hg.symm.subset (mem_range_self n) with (h | ⟨J, h⟩) | ⟨N, h⟩
      · exact hTf _ h
      · rw [← h]
        exact isVagueTestFunction_rationalBumpMax J
      · rw [← h]
        exact isVagueTestFunction_radialCutoff x₀ N

/-- The vague topology of a separable metric space has a countable base. The space need not be
complete. -/
theorem secondCountableTopology_boundedlyFiniteMeasure : SecondCountableTopology (BoundedlyFiniteMeasure S) := by
  obtain ⟨g, -, -, hg⟩ := exists_seq_isEmbedding_lintegral (S := S) countable_empty (by simp)
  exact hg.isInducing.secondCountableTopology

/-- The vague topology of a separable metric space is metrizable. The space need not be complete. -/
theorem metrizableSpace_boundedlyFiniteMeasure : TopologicalSpace.MetrizableSpace (BoundedlyFiniteMeasure S) := by
  obtain ⟨g, -, -, hg⟩ := exists_seq_isEmbedding_lintegral (S := S) countable_empty (by simp)
  exact hg.metrizableSpace

/-- [kallenberg2021], Lemma A5.5 (iii): the Borel σ-field of the vague topology is the existing
σ-field of `𝓜_S`, which is generated by the maps `μ ↦ μ B`. The space need not be complete. -/
theorem borelSpace_boundedlyFiniteMeasure : BorelSpace (BoundedlyFiniteMeasure S) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · rw [measurableSpace_boundedlyFiniteMeasure_eq_iSup_comap]
    refine iSup_le fun f ↦ ?_
    have h := (continuous_lintegral_of_isVagueTestFunction f.2).borel_measurable
    rw [← BorelSpace.measurable_eq (α := ℝ≥0∞)] at h
    exact h.comap_le
  · obtain ⟨g, hg, -, hemb⟩ := exists_seq_isEmbedding_lintegral (S := S) countable_empty (by simp)
    rw [hemb.eq_induced, borel_comap, ← BorelSpace.measurable_eq (α := ℕ → ℝ≥0∞)]
    refine Measurable.comap_le (Measurable.of_eval fun n ↦ ?_)
    exact (Measure.measurable_lintegral (hg n).continuous.measurable.coe_nnreal_ennreal).comp measurable_subtype_coe

end Embedding

end Kallenberg.Internal.VagueConvergence
