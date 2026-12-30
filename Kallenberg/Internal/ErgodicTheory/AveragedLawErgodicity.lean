/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.SamplingUnitInterval
public import Kallenberg.Internal.ErgodicTheory.FlowInvariantSigmaFields
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.Measure.TotalVariation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Auxiliary results

Agreement of two laws on the invariant σ-field and convergence of the averaged laws; weak mixing.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeakErgodicity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Convex combinations of a bounded sequence in a Hilbert space -/

/-- A bounded sequence in a real Hilbert space has convex combinations `h n` of finitely many terms
of index at least `n` that converge in norm. -/
theorem exists_seq_mem_convexHull_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {x : ℕ → E} {C : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ (h : ℕ → E) (y : E), (∀ n, h n ∈ convexHull ℝ (x '' Set.Ici n)) ∧ Tendsto h atTop (𝓝 y) := by
  set K : ℕ → Set E := fun n ↦ convexHull ℝ (x '' Set.Ici n) with hK
  have hKanti : ∀ N n, N ≤ n → K n ⊆ K N := fun N n hn ↦ convexHull_mono (Set.image_mono (Set.Ici_subset_Ici.2 hn))
  have hxK : ∀ n, x n ∈ K n := fun n ↦ subset_convexHull ℝ _ ⟨n, Set.mem_Ici.2 le_rfl, rfl⟩
  have hbdd : ∀ n, BddBelow ((fun z : E ↦ ‖z‖) '' K n) := fun n ↦ ⟨0, by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z⟩
  have hne : ∀ n, ((fun z : E ↦ ‖z‖) '' K n).Nonempty := fun n ↦ ⟨_, x n, hxK n, rfl⟩
  set d : ℕ → ℝ := fun n ↦ sInf ((fun z : E ↦ ‖z‖) '' K n) with hd
  have hdle : ∀ n z, z ∈ K n → d n ≤ ‖z‖ := fun n z hz ↦ csInf_le (hbdd n) ⟨z, hz, rfl⟩
  have hd0 : ∀ n, 0 ≤ d n := fun n ↦ le_csInf (hne n) (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z)
  have hdmono : Monotone d := fun N n hn ↦ csInf_le_csInf (hbdd N) (hne n) (Set.image_mono (hKanti N n hn))
  have hdbdd : BddAbove (Set.range d) := ⟨C, by rintro _ ⟨n, rfl⟩; exact (hdle n _ (hxK n)).trans (hx n)⟩
  have hdlim : Tendsto d atTop (𝓝 (⨆ n, d n)) := tendsto_atTop_ciSup hdmono hdbdd
  set D : ℝ := ⨆ n, d n with hD
  have hdD : ∀ n, d n ≤ D := fun n ↦ le_ciSup hdbdd n
  have hex : ∀ n : ℕ, ∃ z ∈ K n, ‖z‖ < d n + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos (hne n) (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    exact ⟨z, hz, hlt⟩
  choose h hhK hhlt using hex
  have hcauchy : CauchySeq h := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ ↦ √(4 * ((D + 1 / ((N : ℝ) + 1)) ^ 2 - d N ^ 2))) ?_ ?_
    · intro n m N hn hm
      have hmid : (1 / 2 : ℝ) • h n + (1 / 2 : ℝ) • h m ∈ K N :=
        convex_convexHull ℝ _ (hKanti N n hn (hhK n)) (hKanti N m hm (hhK m)) (by norm_num) (by norm_num) (by norm_num)
      have h1 := hdle N _ hmid
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
      have hbd : ∀ k, N ≤ k → ‖h k‖ ≤ D + 1 / ((N : ℝ) + 1) := fun k hk ↦
        (hhlt k).le.trans (add_le_add (hdD k) (one_div_le_one_div_of_le (by positivity) (by gcongr)))
      have h2 := parallelogram_law_with_norm ℝ (h n) (h m)
      have h3 : ‖h n‖ ^ 2 ≤ (D + 1 / ((N : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd n hn) 2
      have h4 : ‖h m‖ ^ 2 ≤ (D + 1 / ((N : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd m hm) 2
      have h5 : d N ^ 2 ≤ (1 / 2 * ‖h n + h m‖) ^ 2 := pow_le_pow_left₀ (hd0 N) h1 2
      rw [dist_eq_norm]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    · have h1 : Tendsto (fun N : ℕ ↦ √(4 * ((D + 1 / ((N : ℝ) + 1)) ^ 2 - d N ^ 2))) atTop (𝓝 √(4 * ((D + 0) ^ 2 - D ^ 2))) :=
        ((((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow 2).sub (hdlim.pow 2)).const_mul 4).sqrt
      simpa using h1
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨h, y, hhK, hy⟩

/-- A sequence of measurable functions with values in `[0, 1]` has convex combinations `H i` of
terms of index at least `i` that converge almost everywhere, for a finite measure. The combinations
are taken at every point. -/
theorem exists_seq_mem_convexHull_ae_tendsto {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ] {g : ℕ → Ω → ℝ}
    (hg : ∀ n, Measurable (g n)) (hg01 : ∀ n x, g n x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (H : ℕ → Ω → ℝ) (y : Ω → ℝ), (∀ i, H i ∈ convexHull ℝ (g '' Set.Ici i)) ∧ ∀ᵐ x ∂μ, Tendsto (fun i ↦ H i x) atTop (𝓝 (y x)) := by
  have hbd : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ 1 := fun n ↦ ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (hg01 n x).1]; exact (hg01 n x).2
  have hmem : ∀ n, MemLp (g n) 2 μ := fun n ↦ MemLp.of_bound (hg n).aestronglyMeasurable 1 (hbd n)
  have hnorm : ∀ n, ‖(hmem n).toLp (g n)‖ ≤ measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹ * 1 := fun n ↦
    Lp.norm_le_of_ae_bound zero_le_one (by filter_upwards [(hmem n).coeFn_toLp, hbd n] with x h1 h2; rwa [h1])
  obtain ⟨h, y, hh, hy⟩ := exists_seq_mem_convexHull_tendsto hnorm
  have hrep : ∀ n, ∃ G ∈ convexHull ℝ (g '' Set.Ici n), h n =ᵐ[μ] G := by
    intro n
    have hconv : Convex ℝ {z : Lp ℝ 2 μ | ∃ G ∈ convexHull ℝ (g '' Set.Ici n), z =ᵐ[μ] G} := by
      rintro z ⟨G, hG, hz⟩ z' ⟨G', hG', hz'⟩ a b ha hb hab
      refine ⟨a • G + b • G', convex_convexHull ℝ _ hG hG' ha hb hab, ?_⟩
      filter_upwards [Lp.coeFn_add (a • z) (b • z'), Lp.coeFn_smul a z, Lp.coeFn_smul b z', hz, hz'] with x h1 h2 h3 h4 h5
      simp only [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, h5]
    refine convexHull_min ?_ hconv (hh n)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨g k, subset_convexHull ℝ _ ⟨k, hk, rfl⟩, (hmem k).coeFn_toLp⟩
  choose G hG hGe using hrep
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
  refine ⟨fun i ↦ G (ns i), y, fun i ↦ convexHull_mono (Set.image_mono (Set.Ici_subset_Ici.2 hns.le_apply)) (hG (ns i)), ?_⟩
  filter_upwards [hlim, ae_all_iff.2 hGe] with x h1 h2
  exact h1.congr fun i ↦ h2 (ns i)

/-! ### The averaged laws -/

section Average

variable {Ω : Type*} {m : MeasurableSpace Ω} {θ : ℝ≥0 → Ω → Ω}

/-- The law of `θ (s * t)` under `P` depends measurably on `s`, for maps that are jointly
measurable. -/
theorem measurable_map_mul_right (hθ : Measurable fun p : Ω × ℝ≥0 ↦ θ p.2 p.1) (P : Measure Ω) [SFinite P] (t : ℝ≥0) :
    Measurable fun s : ℝ≥0 ↦ P.map (θ (s * t)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hθs : ∀ s : ℝ≥0, Measurable (θ (s * t)) := fun s ↦ hθ.comp (measurable_id.prodMk measurable_const)
  simp only [fun s ↦ Measure.map_apply (μ := P) (hθs s) hA]
  have hm : Measurable fun q : ℝ≥0 × Ω ↦ θ (q.1 * t) q.2 := hθ.comp (measurable_snd.prodMk (measurable_fst.mul_const t))
  exact measurable_measure_prodMk_left (ν := P) (hm hA)

/-- The averaged law of a measurable set is the average of its masses under the laws of `θ (s * t)`,
for maps that are jointly measurable. -/
theorem timeAveragedMap_apply_of_measurable (hθ : Measurable fun p : Ω × ℝ≥0 ↦ θ p.2 p.1) (P : Measure Ω) [SFinite P] (t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet A) :
    P.timeAveragedMap θ t A = ∫⁻ s in Set.Icc 0 1, P (θ (s * t) ⁻¹' A) ∂lebesgueNNReal := by
  rw [Measure.timeAveragedMap, Measure.bind_apply hA (measurable_map_mul_right hθ P t).aemeasurable]
  exact lintegral_congr fun s ↦ Measure.map_apply (hθ.comp (measurable_id.prodMk measurable_const)) hA

/-- The averaged law of a measurable set is the mean under `P` of the proportion of the times
`s ∈ [0, 1]` with `θ (s * t) x ∈ A`. -/
theorem timeAveragedMap_apply_eq_lintegral (hθ : Measurable fun p : Ω × ℝ≥0 ↦ θ p.2 p.1) (P : Measure Ω) [SFinite P] (t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet A) :
    P.timeAveragedMap θ t A = ∫⁻ x, lebesgueNNReal.restrict (Set.Icc 0 1) {s | θ (s * t) x ∈ A} ∂P := by
  have := isProbabilityMeasure_lebesgueNNReal_restrict_Icc
  have hm : Measurable fun q : ℝ≥0 × Ω ↦ θ (q.1 * t) q.2 := hθ.comp (measurable_snd.prodMk (measurable_fst.mul_const t))
  rw [timeAveragedMap_apply_of_measurable hθ P t hA]
  exact (Measure.prod_apply (μ := lebesgueNNReal.restrict (Set.Icc 0 1)) (ν := P) (hm hA)).symm.trans (Measure.prod_apply_symm (hm hA))

/-- The averaged laws of a probability measure are probability measures, for maps that are jointly
measurable. -/
theorem isProbabilityMeasure_timeAveragedMap_of_measurable (hθ : Measurable fun p : Ω × ℝ≥0 ↦ θ p.2 p.1) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : ℝ≥0) : IsProbabilityMeasure (P.timeAveragedMap θ t) :=
  ⟨by simp [timeAveragedMap_apply_of_measurable hθ P t MeasurableSet.univ, lebesgueNNReal_Icc_zero_one]⟩

/-- A set that is invariant under all the maps has the same mass under `P` and under its averaged
laws. -/
theorem timeAveragedMap_apply_of_forall_preimage_eq (hθ : Measurable fun p : Ω × ℝ≥0 ↦ θ p.2 p.1) (P : Measure Ω) [SFinite P] (t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet A) (hinv : ∀ u, θ u ⁻¹' A = A) : P.timeAveragedMap θ t A = P A := by
  simp [timeAveragedMap_apply_of_measurable hθ P t hA, hinv, lebesgueNNReal_Icc_zero_one]

/-- The proportion of the times `s ∈ [0, 1]` in a set changes by at most `h` if the set is
translated by `h`. -/
private theorem abs_measureReal_preimage_add_sub_le (E : Set ℝ≥0) (h : ℝ≥0) :
    |(lebesgueNNReal.restrict (Set.Icc 0 1)).real {s | s + h ∈ E} - (lebesgueNNReal.restrict (Set.Icc 0 1)).real E| ≤ h := by
  have := isProbabilityMeasure_lebesgueNNReal_restrict_Icc
  have hI : MeasurableSet (Set.Icc (0 : ℝ≥0) 1) := measurableSet_Icc
  have h1 : lebesgueNNReal.restrict (Set.Icc 0 1) {s | s + h ∈ E} = lebesgueNNReal (E ∩ Set.Icc h (1 + h)) := by
    have hset : {s : ℝ≥0 | s + h ∈ E} ∩ Set.Icc 0 1 = {s | s + h ∈ E ∩ Set.Icc h (1 + h)} := by
      ext s; simp
    rw [Measure.restrict_apply' hI, hset, lebesgueNNReal_preimage_add]
    congr 1
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    tauto
  have h2 : lebesgueNNReal.restrict (Set.Icc 0 1) E = lebesgueNNReal (E ∩ Set.Icc 0 1) := Measure.restrict_apply' hI
  have h3 : lebesgueNNReal (E ∩ Set.Icc h (1 + h)) ≤ lebesgueNNReal (E ∩ Set.Icc 0 1) + h := by
    have hsub : E ∩ Set.Icc h (1 + h) ⊆ (E ∩ Set.Icc 0 1) ∪ Set.Ioc 1 (1 + h) := by
      rintro s ⟨hs, -, hs2⟩
      rcases le_or_gt s 1 with h1 | h1
      · exact Or.inl ⟨hs, zero_le, h1⟩
      · exact Or.inr ⟨h1, hs2⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl (le_of_eq ?_)))
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ← ENNReal.coe_sub, add_tsub_cancel_left]
  have h4 : lebesgueNNReal (E ∩ Set.Icc 0 1) ≤ lebesgueNNReal (E ∩ Set.Icc h (1 + h)) + h := by
    have hsub : E ∩ Set.Icc 0 1 ⊆ (E ∩ Set.Icc h (1 + h)) ∪ Set.Ico 0 h := by
      rintro s ⟨hs, -, hs2⟩
      rcases le_or_gt h s with h1 | h1
      · exact Or.inl ⟨hs, h1, hs2.trans le_self_add⟩
      · exact Or.inr ⟨zero_le, h1⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl (le_of_eq ?_)))
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico, ENNReal.coe_zero, tsub_zero]
  rw [← h1, ← h2] at h3 h4
  have h5 := ENNReal.toReal_mono (by finiteness) h3
  have h6 := ENNReal.toReal_mono (by finiteness) h4
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.coe_toReal] at h5 h6
  rw [abs_le]
  simp only [measureReal_def]
  constructor <;> linarith

end Average

/-! ### The criterion -/

section Criterion

variable {Ω : Type*} {m : MeasurableSpace Ω} {A : Type*} [Add A] [MeasurableSpace A] {T : A → Ω → Ω} {π : ℝ≥0 → A} {ρ : A → ℝ≥0}

/-- A one-sided bound on all measurable sets bounds the total variation distance of two probability
measures. -/
private theorem etvDist_le_two_mul_of_forall_apply_le {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ≥0∞}
    (h : ∀ s, MeasurableSet s → μ s ≤ ν s + c) : etvDist μ ν ≤ 2 * c := by
  refine Kallenberg.Internal.Measure.etvDist_le_two_mul_of_forall_le h fun s hs ↦ ?_
  refine (ENNReal.add_le_add_iff_right (measure_ne_top ν sᶜ)).1 ?_
  calc ν s + ν sᶜ = μ s + μ sᶜ := by rw [prob_add_prob_compl hs, prob_add_prob_compl hs]
    _ ≤ μ s + (ν sᶜ + c) := by gcongr; exact h _ hs.compl
    _ = μ s + c + ν sᶜ := by ring

/-- Two finite measures that agree on a sub-σ-field give the same integral to the functions that are
measurable for it. -/
private theorem integral_eq_of_forall_measurableSet_eq {Ω : Type*} {𝓘 m : MeasurableSpace Ω} (h𝓘 : 𝓘 ≤ m) {P Q : Measure Ω}
    (h : ∀ B, MeasurableSet[𝓘] B → P B = Q B) {g : Ω → ℝ} (hg : Measurable[𝓘] g) : ∫ x, g x ∂P = ∫ x, g x ∂Q := by
  have htrim : P.trim h𝓘 = Q.trim h𝓘 := by
    refine @Measure.ext _ 𝓘 _ _ fun B hB ↦ ?_
    rw [trim_measurableSet_eq h𝓘 hB, trim_measurableSet_eq h𝓘 hB, h B hB]
  rw [integral_trim h𝓘 hg.stronglyMeasurable, integral_trim h𝓘 hg.stronglyMeasurable, htrim]

omit [Add A] [MeasurableSpace A] in
/-- If two laws agree on the invariant σ-field, there is no sequence of functions with values in
`[0, 1]` that are more and more invariant and whose means under the two laws stay at a distance `ε`.
-/
private theorem false_of_asymptotically_invariant {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ B, MeasurableSet[MeasurableSpace.jointInvariants T] B → P B = Q B) {g : ℕ → Ω → ℝ} (hg : ∀ n, Measurable (g n))
    (hg01 : ∀ n x, g n x ∈ Set.Icc (0 : ℝ) 1) {r : A → ℝ} (hr : ∀ a, 0 ≤ r a) (hinv : ∀ n a x, |g n (T a x) - g n x| ≤ r a / ((n : ℝ) + 1))
    {ε : ℝ} (hε : 0 < ε) (hgε : ∀ n, ε ≤ ∫ x, g n x ∂P - ∫ x, g n x ∂Q) : False := by
  obtain ⟨H, y, hH, hlim⟩ := exists_seq_mem_convexHull_ae_tendsto (P + Q) hg hg01
  have hint : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ), Measurable f → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) → Integrable f μ :=
    fun μ _ f hf hf01 ↦ Integrable.of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hf01 x).1]; exact (hf01 x).2)
  have hprop : ∀ i, Measurable (H i) ∧ (∀ x, H i x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ a x, |H i (T a x) - H i x| ≤ r a / ((i : ℝ) + 1)) ∧
      ε ≤ ∫ x, H i x ∂P - ∫ x, H i x ∂Q := by
    intro i
    have hconv : Convex ℝ {f : Ω → ℝ | Measurable f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ a x, |f (T a x) - f x| ≤ r a / ((i : ℝ) + 1)) ∧
        ε ≤ ∫ x, f x ∂P - ∫ x, f x ∂Q} := by
      rintro f ⟨hf1, hf2, hf3, hf4⟩ f' ⟨hf1', hf2', hf3', hf4'⟩ a b ha hb hab
      refine ⟨(hf1.const_smul a).add (hf1'.const_smul b), fun x ↦ convex_Icc (0 : ℝ) 1 (hf2 x) (hf2' x) ha hb hab, fun c x ↦ ?_, ?_⟩
      · have e : (a • f + b • f') (T c x) - (a • f + b • f') x = a * (f (T c x) - f x) + b * (f' (T c x) - f' x) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [e]
        calc |a * (f (T c x) - f x) + b * (f' (T c x) - f' x)| ≤ |a * (f (T c x) - f x)| + |b * (f' (T c x) - f' x)| := abs_add_le _ _
          _ = a * |f (T c x) - f x| + b * |f' (T c x) - f' x| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * (r c / ((i : ℝ) + 1)) + b * (r c / ((i : ℝ) + 1)) := by gcongr <;> [exact hf3 c x; exact hf3' c x]
          _ = r c / ((i : ℝ) + 1) := by rw [← add_mul, hab, one_mul]
      · have e : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ], ∫ x, (a • f + b • f') x ∂μ = a * ∫ x, f x ∂μ + b * ∫ x, f' x ∂μ := by
          intro μ _
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [integral_add ((hint μ f hf1 hf2).const_mul a) ((hint μ f' hf1' hf2').const_mul b), integral_const_mul, integral_const_mul]
        rw [e P, e Q]
        have h1 := mul_le_mul_of_nonneg_left hf4 ha
        have h2 := mul_le_mul_of_nonneg_left hf4' hb
        have h3 : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
        linarith
    refine convexHull_min ?_ hconv (hH i)
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨hg k, hg01 k, fun a x ↦ (hinv k a x).trans ?_, hgε k⟩
    have hk' : (i : ℝ) ≤ k := by exact_mod_cast hk
    have := hr a
    gcongr
  -- the limit, defined at every point, is exactly invariant
  set G : Ω → ℝ := fun x ↦ limUnder atTop fun i ↦ H i x with hG
  have hGm : Measurable G := (StronglyMeasurable.limUnder fun i ↦ (hprop i).1.stronglyMeasurable).measurable
  have hGinv : ∀ a x, G (T a x) = G x := by
    intro a x
    have hdiff : Tendsto (fun i ↦ H i (T a x) - H i x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i ↦ (hprop i).2.2.1 a x) ?_
      simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r a)
    have hiff : ∀ l : ℝ, Tendsto (fun i ↦ H i (T a x)) atTop (𝓝 l) ↔ Tendsto (fun i ↦ H i x) atTop (𝓝 l) := fun l ↦
      ⟨fun h1 ↦ by simpa using h1.sub hdiff, fun h1 ↦ by simpa using h1.add hdiff⟩
    simp only [hG, limUnder, lim]
    congr 1
    funext l
    exact propext (hiff l)
  have hGI : Measurable[MeasurableSpace.jointInvariants T] G := fun s hs ↦
    measurableSet_jointInvariants_iff.2 ⟨hGm hs, fun a ↦ by ext x; simp only [Set.mem_preimage, hGinv a x]⟩
  have hlimint : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ], μ ≤ P + Q → Tendsto (fun i ↦ ∫ x, H i x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) := by
    intro μ _ hμ
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun i ↦ (hprop i).1.aestronglyMeasurable) (integrable_const _)
      (fun i ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [Real.norm_of_nonneg ((hprop i).2.1 x).1]; exact ((hprop i).2.1 x).2
    · filter_upwards [(Measure.absolutelyContinuous_of_le hμ).ae_le hlim] with x hx
      have hGx : G x = y x := hx.limUnder_eq
      rwa [hGx]
  have hfin := ge_of_tendsto' ((hlimint P (Measure.le_add_right le_rfl)).sub (hlimint Q (Measure.le_add_left le_rfl))) fun i ↦ (hprop i).2.2.2
  rw [integral_eq_of_forall_measurableSet_eq (jointInvariants_le T) h hGI, sub_self] at hfin
  exact absurd hfin (not_le.2 hε)

/-- Used for [kallenberg2021], Theorem 26.11, in continuous and in discrete time: two laws agree on
the invariant σ-field of a measurable flow `T` iff the distance in total variation between their
averaged laws tends to `0`. The time `π u` of the flow is read on the half-line, with
`π (u + ρ a) = π u + a`. In continuous time `π` and `ρ` are identities, in discrete time they are
the integer part and the inclusion of `ℕ`. -/
theorem forall_jointInvariants_eq_iff_tendsto_etvDist (hT : IsMeasurableFlow T) (hπ : Measurable π) (hρ : ∀ u a, π (u + ρ a) = π u + a)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (∀ B, MeasurableSet[MeasurableSpace.jointInvariants T] B → P B = Q B) ↔
      Tendsto (fun t : ℝ≥0 ↦ etvDist (P.timeAveragedMap (fun u ↦ T (π u)) t) (Q.timeAveragedMap (fun u ↦ T (π u)) t)) atTop (𝓝 0) := by
  have hθ : Measurable fun p : Ω × ℝ≥0 ↦ T (π p.2) p.1 := hT.measurable_uncurry.comp (measurable_fst.prodMk (hπ.comp measurable_snd))
  have hprob := fun (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (t : ℝ≥0) ↦
    isProbabilityMeasure_timeAveragedMap_of_measurable (θ := fun u ↦ T (π u)) hθ μ t
  constructor
  · intro h
    by_contra hnot
    rw [ENNReal.tendsto_nhds_zero] at hnot
    push Not at hnot
    obtain ⟨δ, hδ, hfreq⟩ := hnot
    have hδtop : δ ≠ ∞ := by
      obtain ⟨t, ht⟩ := hfreq.exists
      exact ht.ne_top
    have hex : ∀ n : ℕ, ∃ (t : ℝ≥0) (C : Set Ω), (n : ℝ≥0) + 1 ≤ t ∧ MeasurableSet C ∧
        Q.timeAveragedMap (fun u ↦ T (π u)) t C + δ / 2 < P.timeAveragedMap (fun u ↦ T (π u)) t C := by
      intro n
      obtain ⟨t, ht, htn⟩ := (hfreq.and_eventually (eventually_ge_atTop ((n : ℝ≥0) + 1))).exists
      have := hprob P inferInstance t
      have := hprob Q inferInstance t
      by_contra! hcon
      refine absurd (etvDist_le_two_mul_of_forall_apply_le (c := δ / 2) fun s hs ↦ hcon t s htn hs) (not_le.2 ?_)
      rwa [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
    choose t C htn hC hlt using hex
    have := isProbabilityMeasure_lebesgueNNReal_restrict_Icc
    have hmeas : ∀ n, Measurable fun x ↦ lebesgueNNReal.restrict (Set.Icc 0 1) {s | T (π (s * t n)) x ∈ C n} := fun n ↦
      measurable_measure_prodMk_right (μ := lebesgueNNReal.restrict (Set.Icc 0 1))
        ((hθ.comp (measurable_snd.prodMk (measurable_fst.mul_const (t n)))) (hC n))
    have hmean : ∀ n (μ : Measure Ω) [IsProbabilityMeasure μ],
        ∫ x, (lebesgueNNReal.restrict (Set.Icc 0 1)).real {s | T (π (s * t n)) x ∈ C n} ∂μ =
          (μ.timeAveragedMap (fun u ↦ T (π u)) (t n) (C n)).toReal := by
      intro n μ _
      rw [timeAveragedMap_apply_eq_lintegral hθ μ (t n) (hC n)]
      exact integral_toReal (hmeas n).aemeasurable (ae_of_all _ fun x ↦ measure_lt_top _ _)
    refine false_of_asymptotically_invariant (T := T) (r := fun a ↦ (ρ a : ℝ)) (ε := (δ / 2).toReal) h (fun n ↦ (hmeas n).ennreal_toReal)
      (fun n x ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) (fun a ↦ NNReal.coe_nonneg _) (fun n a x ↦ ?_)
      (ENNReal.toReal_pos (ENNReal.half_pos hδ.ne').ne' (ENNReal.div_ne_top hδtop two_ne_zero)) fun n ↦ ?_
    · have htpos : 0 < t n := lt_of_lt_of_le (by positivity) (htn n)
      have hset : {s : ℝ≥0 | T (π (s * t n)) (T a x) ∈ C n} = {s | s + ρ a / t n ∈ {s : ℝ≥0 | T (π (s * t n)) x ∈ C n}} := by
        ext s
        simp only [Set.mem_ofPred_eq]
        rw [add_mul, div_mul_cancel₀ _ htpos.ne', hρ, hT.add, Function.comp_apply]
      have h1 := abs_measureReal_preimage_add_sub_le {s : ℝ≥0 | T (π (s * t n)) x ∈ C n} (ρ a / t n)
      rw [← hset] at h1
      refine h1.trans ?_
      rw [NNReal.coe_div]
      have h2 : (n : ℝ) + 1 ≤ t n := by exact_mod_cast htn n
      gcongr
    · have hP := hprob P inferInstance (t n)
      have hQ := hprob Q inferInstance (t n)
      refine le_trans ?_ (le_of_eq (congrArg₂ (· - ·) (hmean n P) (hmean n Q)).symm)
      have h1 := ENNReal.toReal_mono (measure_ne_top _ _) (hlt n).le
      rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.div_ne_top hδtop two_ne_zero)] at h1
      linarith
  · intro h
    have key : ∀ (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Tendsto (fun t : ℝ≥0 ↦ etvDist (μ.timeAveragedMap (fun u ↦ T (π u)) t) (ν.timeAveragedMap (fun u ↦ T (π u)) t)) atTop (𝓝 0) →
        ∀ B, MeasurableSet[MeasurableSpace.jointInvariants T] B → μ B ≤ ν B := by
      intro μ ν _ _ hlim B hB
      obtain ⟨hBm, hBinv⟩ := measurableSet_jointInvariants_iff.1 hB
      have h1 := (tendsto_const_nhds (x := ν B)).add hlim
      rw [add_zero] at h1
      refine ge_of_tendsto' h1 fun t ↦ ?_
      have := hprob μ inferInstance t
      have := hprob ν inferInstance t
      have h2 := Kallenberg.Internal.Measure.apply_le_add_etvDist (μ := μ.timeAveragedMap (fun u ↦ T (π u)) t)
        (ν := ν.timeAveragedMap (fun u ↦ T (π u)) t) hBm
      rwa [timeAveragedMap_apply_of_forall_preimage_eq hθ μ t hBm fun u ↦ hBinv (π u),
        timeAveragedMap_apply_of_forall_preimage_eq hθ ν t hBm fun u ↦ hBinv (π u)] at h2
    exact fun B hB ↦ le_antisymm (key P Q h B hB) (key Q P (by simpa only [etvDist_comm] using h) B hB)

/-- A law is weakly mixing iff the invariant σ-field is trivial under it, for a measurable flow
whose time is read on the half-line as in `forall_jointInvariants_eq_iff_tendsto_etvDist`. -/
theorem isWeaklyShiftMixing_comp_iff (hT : IsMeasurableFlow T) (hπ : Measurable π) (hρ : ∀ u a, π (u + ρ a) = π u + a) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsWeaklyShiftMixing (fun u ↦ T (π u)) P ↔ ∀ B, MeasurableSet[MeasurableSpace.jointInvariants T] B → P B = 0 ∨ P B = 1 := by
  constructor
  · intro h B hB
    refine or_iff_not_imp_left.2 fun hB0 ↦ ?_
    have hBm := (measurableSet_jointInvariants_iff.1 hB).1
    have := cond_isProbabilityMeasure (μ := P) hB0
    rw [(forall_jointInvariants_eq_iff_tendsto_etvDist hT hπ hρ P P[|B]).2 (h hBm hB0) B hB, cond_apply_self hB0 (measure_ne_top P B)]
  · intro h B hBm hB0
    have := cond_isProbabilityMeasure (μ := P) hB0
    refine (forall_jointInvariants_eq_iff_tendsto_etvDist hT hπ hρ P P[|B]).1 fun D hD ↦ ?_
    have hDm := (measurableSet_jointInvariants_iff.1 hD).1
    rcases h D hD with h0 | h1
    · rw [h0]
      exact (cond_absolutelyContinuous h0).symm
    · have h2 : P Dᶜ = 0 := (prob_compl_eq_zero_iff hDm).2 h1
      rw [h1]
      exact ((prob_compl_eq_zero_iff hDm).1 (cond_absolutelyContinuous h2)).symm

end Criterion

/-! ### Continuous and discrete time -/

section Times

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The criterion `forall_jointInvariants_eq_iff_tendsto_etvDist` in continuous time. -/
theorem forall_jointInvariants_eq_iff_tendsto_etvDist_nnreal {θ : ℝ≥0 → Ω → Ω} (hθ : IsMeasurableFlow θ) (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    (∀ B, MeasurableSet[MeasurableSpace.jointInvariants θ] B → P B = Q B) ↔
      Tendsto (fun t : ℝ≥0 ↦ etvDist (P.timeAveragedMap θ t) (Q.timeAveragedMap θ t)) atTop (𝓝 0) :=
  forall_jointInvariants_eq_iff_tendsto_etvDist (π := fun u ↦ u) (ρ := fun a ↦ a) hθ measurable_id (fun _ _ ↦ rfl) P Q

/-- The criterion `forall_jointInvariants_eq_iff_tendsto_etvDist` in discrete time. -/
theorem forall_jointInvariants_eq_iff_tendsto_etvDist_nat {θ : ℕ → Ω → Ω} (hθ : IsMeasurableFlow θ) (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    (∀ B, MeasurableSet[MeasurableSpace.jointInvariants θ] B → P B = Q B) ↔
      Tendsto (fun t : ℝ≥0 ↦ etvDist (P.timeAveragedMap (fun s ↦ θ ⌊s⌋₊) t) (Q.timeAveragedMap (fun s ↦ θ ⌊s⌋₊) t)) atTop (𝓝 0) :=
  forall_jointInvariants_eq_iff_tendsto_etvDist (π := fun u ↦ ⌊u⌋₊) (ρ := fun a ↦ (a : ℝ≥0)) hθ Nat.measurable_floor
    (fun _ _ ↦ Nat.floor_add_natCast zero_le _) P Q

/-- Check of `IsWeaklyShiftMixing`, and the equivalence of (i) and (ii) in [kallenberg2021], Theorem
26.11, for a single law: a law `P` is weakly mixing iff the invariant σ-field is trivial under `P`.
The shifts are jointly measurable. -/
theorem isWeaklyShiftMixing_iff_jointInvariants_trivial {Ω : Type*} {m : MeasurableSpace Ω} {θ : ℝ≥0 → Ω → Ω} (hθ : IsMeasurableFlow θ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsWeaklyShiftMixing θ P ↔ ∀ A, MeasurableSet[MeasurableSpace.jointInvariants θ] A → P A = 0 ∨ P A = 1 :=
  isWeaklyShiftMixing_comp_iff (π := fun u ↦ u) (ρ := fun a ↦ a) hθ measurable_id (fun _ _ ↦ rfl) P

/-- The version of `isWeaklyShiftMixing_iff_jointInvariants_trivial` in discrete time. -/
theorem isWeaklyShiftMixing_iff_jointInvariants_trivial_nat {Ω : Type*} {m : MeasurableSpace Ω} {θ : ℕ → Ω → Ω} (hθ : IsMeasurableFlow θ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsWeaklyShiftMixing (fun s ↦ θ ⌊s⌋₊) P ↔ ∀ A, MeasurableSet[MeasurableSpace.jointInvariants θ] A → P A = 0 ∨ P A = 1 :=
  isWeaklyShiftMixing_comp_iff (π := fun u ↦ ⌊u⌋₊) (ρ := fun a ↦ (a : ℝ≥0)) hθ Nat.measurable_floor
    (fun _ _ ↦ Nat.floor_add_natCast zero_le _) P

end Times

end Kallenberg.Internal.ErgodicTheory
