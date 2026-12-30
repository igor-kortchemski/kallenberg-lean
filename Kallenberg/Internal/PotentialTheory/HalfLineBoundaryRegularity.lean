/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Kallenberg.Internal.BrownianCalculus.BrownianPaths
public import Kallenberg.Internal.BrownianCalculus.BrownianPointAvoidance
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.ConeBoundaryRegularity

/-! # Auxiliary results: Half-lines: regular in dimension at most 2, not regular in dimension 3

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DirichletProblem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

section Immediate

/-- The exit time `ζ_D` of a path is `0` iff the path is outside `D` at arbitrarily small positive
times. -/
theorem domainExitTime_eq_zero_iff {E : Type*} [TopologicalSpace E] {D : Set E} {ω : ContinuousPath E} :
    domainExitTime D ω = 0 ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ s : ℝ≥0, 0 < s ∧ s < ε ∧ ω.1 s ∉ D := by
  constructor
  · intro h ε hε
    have hlt : hittingPos (fun t (ω : ContinuousPath E) ↦ ω.1 t) Dᶜ ω < (ε : WithTop ℝ≥0) := by
      change domainExitTime D ω < _
      rw [h]
      exact WithTop.coe_pos.2 hε
    obtain ⟨s, hs0, hsD, hsε⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 hlt
    exact ⟨s, hs0, WithTop.coe_lt_coe.1 hsε, hsD⟩
  · intro h
    by_contra hne
    have hpos : 0 < domainExitTime D ω := pos_iff_ne_zero.2 hne
    obtain ⟨ε, hε, hεD⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ (ε : WithTop ℝ≥0) ≤ domainExitTime D ω := by
      cases hζ : domainExitTime D ω with
      | top => exact ⟨1, zero_lt_one, le_top⟩
      | coe r =>
        rw [hζ] at hpos
        exact ⟨r, WithTop.coe_pos.1 hpos, le_rfl⟩
    obtain ⟨s, hs0, hsε, hsD⟩ := h ε hε
    have hlt : domainExitTime D ω < (ε : WithTop ℝ≥0) :=
      Kallenberg.Internal.Martingale.hittingPos_lt_iff.2 ⟨s, hs0, hsD, WithTop.coe_lt_coe.2 hsε⟩
    exact absurd hlt (not_lt.2 hεD)

/-- If a path leaves `U` immediately, and near its starting point the complement of `U` is contained
in that of `D`, then the path leaves `D` immediately. -/
private lemma domainExitTime_eq_zero_of_eventually {E : Type*} [TopologicalSpace E] {D U : Set E} {ω : ContinuousPath E}
    (h : domainExitTime U ω = 0) (hloc : ∀ᶠ y in 𝓝 (ω.1 0), y ∉ U → y ∉ D) : domainExitTime D ω = 0 := by
  rw [domainExitTime_eq_zero_iff] at h ⊢
  intro ε hε
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ≥0), ω.1 s ∉ U → ω.1 s ∉ D := ω.2.continuousAt.eventually hloc
  obtain ⟨δ, hδ, hδs⟩ := (nhds_bot_basis (α := ℝ≥0)).eventually_iff.1 hev
  obtain ⟨s, hs0, hsmin, hsU⟩ := h (min ε δ) (lt_min hε hδ)
  exact ⟨s, hs0, hsmin.trans_le (min_le_left _ _), hδs (hsmin.trans_le (min_le_right _ _)) hsU⟩

/-- If a path leaves `U ∩ V` immediately, then it leaves `U` immediately or `V` immediately. -/
private lemma domainExitTime_eq_zero_or_of_inter {E : Type*} [TopologicalSpace E] {U V : Set E} {ω : ContinuousPath E}
    (h : domainExitTime (U ∩ V) ω = 0) : domainExitTime U ω = 0 ∨ domainExitTime V ω = 0 := by
  by_contra hne
  rw [not_or, domainExitTime_eq_zero_iff, domainExitTime_eq_zero_iff] at hne
  push Not at hne
  obtain ⟨⟨ε, hε, hU⟩, ⟨δ, hδ, hV⟩⟩ := hne
  obtain ⟨s, hs0, hsmin, hs⟩ := domainExitTime_eq_zero_iff.1 h (min ε δ) (lt_min hε hδ)
  exact hs ⟨hU s hs0 (hsmin.trans_le (min_le_left _ _)), hV s hs0 (hsmin.trans_le (min_le_right _ _))⟩

end Immediate

section Rays

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

private lemma isOpen_compl_sphericalCone (x a : EuclideanSpace ℝ (Fin d)) (c : ℝ) : IsOpen (sphericalCone x a c)ᶜ := by
  unfold sphericalCone
  exact (isClosed_le (by fun_prop) (by fun_prop)).isOpen_compl

/-- Under the law of Brownian motion started at `x`, the cones with vertex `x` and axes `a` and `-a`
are hit immediately with the same probability. -/
private lemma measure_domainExitTime_compl_sphericalCone_neg (hQ : IsBrownianFamily Q) (x a : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    Q x {ω | domainExitTime (sphericalCone x (-a) c)ᶜ ω = 0} = Q x {ω | domainExitTime (sphericalCone x a c)ᶜ ω = 0} := by
  let Φ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ContinuousPath (EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ ⟨fun t ↦ x + LinearIsometryEquiv.neg ℝ (ω.1 t - x),
      continuous_const.add ((LinearIsometryEquiv.neg ℝ).continuous.comp (ω.2.sub continuous_const))⟩
  have hΦ : Measurable Φ := Kallenberg.Internal.LocalTime.measurable_continuousPath_of_eval fun t ↦
    measurable_const.add ((LinearIsometryEquiv.neg ℝ).continuous.measurable.comp
      ((Kallenberg.Internal.LocalTime.measurable_continuousPath_eval t).sub_const x))
  have hmap : (Q x).map Φ = Q x := map_brownianFamily_add_isometryEquiv hQ (LinearIsometryEquiv.neg ℝ) x x
  have hA : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime (sphericalCone x a c)ᶜ ω = 0} :=
    measurable_domainExitTime (isOpen_compl_sphericalCone x a c) (measurableSet_singleton 0)
  have hpre : Φ ⁻¹' {ω | domainExitTime (sphericalCone x a c)ᶜ ω = 0} = {ω | domainExitTime (sphericalCone x (-a) c)ᶜ ω = 0} := by
    ext ω
    have hmem (s : ℝ≥0) : (Φ ω).1 s ∈ sphericalCone x a c ↔ ω.1 s ∈ sphericalCone x (-a) c := by
      simp [Φ, sphericalCone, norm_sub_rev x, ← inner_neg_left]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, domainExitTime_eq_zero_iff, Set.mem_compl_iff, hmem]
  rw [← hpre, ← Measure.map_apply hΦ hA, hmap]

/-- If Brownian motion started at `x` almost surely hits immediately the union of the two half-lines
`x + ℝ₊ a` and `x - ℝ₊ a`, then it almost surely hits the first one immediately: by symmetry this
has probability at least `1/2`, hence `1` by the zero-one law. -/
private lemma ae_domainExitTime_compl_sphericalCone_eq_zero (hQ : IsBrownianFamily Q) (x a : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (h : ∀ᵐ ω ∂Q x, domainExitTime ((sphericalCone x a c)ᶜ ∩ (sphericalCone x (-a) c)ᶜ) ω = 0) :
    ∀ᵐ ω ∂Q x, domainExitTime (sphericalCone x a c)ᶜ ω = 0 := by
  have hP : IsProbabilityMeasure (Q x) := (hQ x).iIndepFun.isProbabilityMeasure
  have hA : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime (sphericalCone x a c)ᶜ ω = 0} :=
    measurable_domainExitTime (isOpen_compl_sphericalCone x a c) (measurableSet_singleton 0)
  rcases measure_domainExitTime_eq_zero_eq_zero_or_one hQ (isOpen_compl_sphericalCone x a c) x with h0 | h1
  · have h0' := (measure_domainExitTime_compl_sphericalCone_neg hQ x a c).trans h0
    have hn : ∀ᵐ ω ∂Q x, ¬ domainExitTime (sphericalCone x a c)ᶜ ω = 0 := by
      rw [ae_iff]
      simpa only [not_not] using h0
    have hn' : ∀ᵐ ω ∂Q x, ¬ domainExitTime (sphericalCone x (-a) c)ᶜ ω = 0 := by
      rw [ae_iff]
      simpa only [not_not] using h0'
    obtain ⟨ω, hω, hω1, hω2⟩ := (h.and (hn.and hn')).exists
    exact ((domainExitTime_eq_zero_or_of_inter hω).elim hω1 hω2).elim
  · exact (mem_ae_iff_prob_eq_one hA).2 h1

/-- If `|⟨y - x, a⟩| = ‖y - x‖ ‖a‖`, then `y` is on one of the half-lines `x + ℝ₊ a` and `x - ℝ₊ a`.
-/
private lemma mem_sphericalCone_or_neg {x a y : EuclideanSpace ℝ (Fin d)} (h : inner ℝ (y - x) a ^ 2 = ‖y - x‖ ^ 2 * ‖a‖ ^ 2) :
    y ∈ sphericalCone x a ‖a‖ ∨ y ∈ sphericalCone x (-a) ‖a‖ := by
  have h' : inner ℝ (y - x) a ^ 2 = (‖a‖ * ‖y - x‖) ^ 2 := by rw [h]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h1 | h1
  · exact Or.inl h1.ge
  · refine Or.inr ?_
    change ‖a‖ * ‖y - x‖ ≤ inner ℝ (y - x) (-a)
    rw [inner_neg_right, h1, neg_neg]

/-- Brownian motion in dimension `1` or `2` started at `x` is on the line `x + ℝ a` at arbitrarily
small positive times. -/
private lemma ae_domainExitTime_line_eq_zero (hd : d ≤ 2) (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d))
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) :
    ∀ᵐ ω ∂Q x, domainExitTime ((sphericalCone x a ‖a‖)ᶜ ∩ (sphericalCone x (-a) ‖a‖)ᶜ) ω = 0 := by
  have hout {y : EuclideanSpace ℝ (Fin d)} (h : inner ℝ (y - x) a ^ 2 = ‖y - x‖ ^ 2 * ‖a‖ ^ 2) :
      y ∉ (sphericalCone x a ‖a‖)ᶜ ∩ (sphericalCone x (-a) ‖a‖)ᶜ :=
    fun hy ↦ (mem_sphericalCone_or_neg h).elim hy.1 hy.2
  interval_cases d
  · exact (ha (Subsingleton.elim _ _)).elim
  · refine Eventually.of_forall fun ω ↦ domainExitTime_eq_zero_iff.2 fun ε hε ↦ ?_
    refine ⟨ε / 2, half_pos hε, half_lt_self hε, hout ?_⟩
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton, RCLike.inner_apply, conj_trivial]
    ring
  · have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
    have hnsq : a 0 ^ 2 + a 1 ^ 2 = ‖a‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[-a 1, a 0]
    have hb : ‖b‖ = ‖a‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← hnsq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [b]
      ring
    have he : ‖‖a‖⁻¹ • b‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, hb, inv_mul_cancel₀ hna]
    filter_upwards [ae_forall_exists_inner_eval_sub_eq_zero hQ x (‖a‖⁻¹ • b) he] with ω hω
    refine domainExitTime_eq_zero_iff.2 fun ε hε ↦ ?_
    obtain ⟨s, hs0, hsε, hs⟩ := hω ε hε
    refine ⟨s, hs0, hsε, hout ?_⟩
    rw [inner_smul_right, mul_eq_zero, or_iff_right (inv_ne_zero hna)] at hs
    generalize ω.1 s - x = v at hs ⊢
    have hs' : v 1 * a 0 - v 0 * a 1 = 0 := by
      rw [← hs]
      simp [b, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have hi : inner ℝ v a = v 0 * a 0 + v 1 * a 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [hi, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    linear_combination -(v 1 * a 0 - v 0 * a 1) * hs'

/-- [kallenberg2021], Lemma 34.4 (Zaremba), the case of a half-line in dimension `d ≤ 2`: if near
the boundary point `x` a half-line with end point `x` is in the complement of `D`, then `x` is
regular. In dimension `2` this says that planar Brownian motion hits a half-line immediately from
its end point. -/
theorem isRegularBoundaryPoint_of_ray_of_le_two (hd : d ≤ 2) (hQ : IsBrownianFamily Q) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier D)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) (hcone : ∀ᶠ y in 𝓝 x, y ∈ sphericalCone x a ‖a‖ → y ∉ D) :
    IsRegularBoundaryPoint Q D x := by
  refine ⟨hx, ?_⟩
  filter_upwards [ae_domainExitTime_compl_sphericalCone_eq_zero hQ x a ‖a‖ (ae_domainExitTime_line_eq_zero hd hQ x ha),
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω hω0
  refine domainExitTime_eq_zero_of_eventually hω ?_
  rw [hω0]
  filter_upwards [hcone] with y hy hyc
  exact hy (Set.notMem_compl_iff.1 hyc)

end Rays

section Space

/-- The first two coordinates of a point of the space. -/
private noncomputable def planeProjection (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ y (Fin.castLE (by norm_num) i)

private lemma isBrownianVec_planeProjection {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hB : IsBrownianVec B P) : IsBrownianVec (fun t ω ↦ planeProjection (B t ω)) P := by
  refine ⟨fun i ↦ hB.isBrownianReal (Fin.castLE (by norm_num) i), ?_⟩
  have h := hB.iIndepFun.precomp (g := Fin.castLE (by norm_num : 2 ≤ 3)) (Fin.castLE_injective _)
  simpa [planeProjection] using h

/-- The half-line from `0` in the direction of the third axis, in coordinates. -/
private lemma mem_sphericalCone_single_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ sphericalCone 0 (EuclideanSpace.single 2 (1 : ℝ)) ‖(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ ↔
      y 0 = 0 ∧ y 1 = 0 ∧ 0 ≤ y 2 := by
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hmem : y ∈ sphericalCone 0 (EuclideanSpace.single 2 (1 : ℝ)) ‖(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ ↔
      ‖y‖ ≤ y 2 := by
    simp [sphericalCone, EuclideanSpace.inner_single_right]
  rw [hmem]
  constructor
  · intro h
    have h2 : 0 ≤ y 2 := (norm_nonneg y).trans h
    have hsq : ‖y‖ ^ 2 ≤ y 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg y) h 2
    refine ⟨?_, ?_, h2⟩ <;> refine pow_eq_zero_iff two_ne_zero |>.1 ?_ <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  · rintro ⟨h0, h1, h2⟩
    refine le_of_sq_le_sq ?_ h2
    rw [hn, h0, h1]
    simp

/-- [kallenberg2021], Lemma 34.4, does not extend to half-lines in dimension `3`: the complement `D`
of a half-line is a domain, and the end point of the half-line is not regular. The projection of the
path on the plane orthogonal to the half-line is a planar Brownian motion, which never returns to
its starting point. -/
theorem exists_not_isRegularBoundaryPoint_of_ray {Q : Kernel (EuclideanSpace ℝ (Fin 3)) (ContinuousPath (EuclideanSpace ℝ (Fin 3)))}
    (hQ : IsBrownianFamily Q) :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 3))) (a : EuclideanSpace ℝ (Fin 3)), IsOpen D ∧ IsConnected D ∧ a ≠ 0 ∧ 0 ∈ frontier D ∧
      (∀ y ∈ sphericalCone 0 a ‖a‖, y ∉ D) ∧ ¬ IsRegularBoundaryPoint Q D 0 := by
  let a : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let D : Set (EuclideanSpace ℝ (Fin 3)) := (sphericalCone 0 a ‖a‖)ᶜ
  have hD {y : EuclideanSpace ℝ (Fin 3)} : y ∈ D ↔ ¬ (y 0 = 0 ∧ y 1 = 0 ∧ 0 ≤ y 2) := not_congr mem_sphericalCone_single_iff
  have hopen : IsOpen D := isOpen_compl_sphericalCone 0 a ‖a‖
  have hneg {r : ℝ} (hr : 0 < r) : -(r • a) ∈ D := by
    rw [hD]
    simp [a, hr]
  have hstar : StarConvex ℝ (-a) D := by
    intro y hy s t hs ht hst
    rw [hD] at hy ⊢
    rintro ⟨h0, h1, h2⟩
    simp [a] at h0 h1 h2
    have ht0 : 0 < t := by
      rcases ht.eq_or_lt with h | h
      · subst h
        linarith
      · exact h
    refine hy ⟨h0.resolve_left ht0.ne', h1.resolve_left ht0.ne', ?_⟩
    exact nonneg_of_mul_nonneg_right (hs.trans h2) ht0
  have hmem : -a ∈ D := by simpa using hneg one_pos
  refine ⟨D, a, hopen, (hstar.isPathConnected hmem).isConnected, ?_, ?_, fun y hy hyD ↦ hyD hy, ?_⟩
  · simp [a]
  · rw [hopen.frontier_eq]
    refine ⟨Metric.mem_closure_iff.2 fun ε hε ↦ ⟨-((ε / 2) • a), hneg (half_pos hε), ?_⟩, ?_⟩
    · rw [dist_eq_norm, zero_sub, neg_neg, norm_smul, Real.norm_of_nonneg (half_pos hε).le]
      simpa [a] using half_lt_self hε
    · simp [hD]
  · rintro ⟨-, hreg⟩
    have hP : IsProbabilityMeasure (Q 0) := (hQ 0).iIndepFun.isProbabilityMeasure
    obtain ⟨ω, hω, hω0⟩ := ((Kallenberg.Internal.BrownianCalculus.ae_hittingPos_singleton_eq_top le_rfl
      (isBrownianVec_planeProjection (hQ 0)) 0).and hreg).exists
    obtain ⟨s, hs0, -, hsD⟩ := domainExitTime_eq_zero_iff.1 hω0 1 one_pos
    rw [hD, not_not] at hsD
    refine Kallenberg.Internal.BrownianCalculus.hittingPos_eq_top_iff.1 hω s hs0 ?_
    rw [Set.mem_singleton_iff]
    ext i
    fin_cases i
    · simpa [planeProjection] using hsD.1
    · simpa [planeProjection] using hsD.2.1

end Space

end Kallenberg.Internal.PotentialTheory
