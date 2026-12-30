/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.ModulusContinuityChecks
public import Mathlib.Topology.UniformSpace.Ascoli

/-! # Auxiliary results: tightness in C(T,S) by the modulus of continuity

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.ContinuousPathTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Compact sets of continuous maps -/

/-- A set of continuous maps whose moduli of continuity on compact sets are uniformly small is
equicontinuous at every point. -/
private theorem exists_dist_lt_of_modulus_le {T S : Type*} [PseudoMetricSpace T] [WeaklyLocallyCompactSpace T]
    [PseudoMetricSpace S] {B : Set C(T, S)}
    (hmod : ∀ K : Set T, IsCompact K → ∀ ε : ℝ≥0∞, 0 < ε → ∃ h : ℝ, 0 < h ∧ ∀ x ∈ B, modulusOfContinuityOn K x h ≤ ε)
    (t : T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s, dist s t < δ → ∀ x ∈ B, dist (x t) (x s) < ε := by
  obtain ⟨K, hK, hKt⟩ := exists_compact_mem_nhds t
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 hKt
  obtain ⟨h, hh, hB⟩ := hmod K hK (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε))
  refine ⟨min r h, lt_min hr hh, fun s hs x hx ↦ ?_⟩
  have hsK : s ∈ K := hrK (Metric.mem_ball.2 (hs.trans_le (min_le_left _ _)))
  have hst : dist t s ≤ h := by
    rw [dist_comm]
    exact (hs.trans_le (min_le_right _ _)).le
  have h1 : edist (x t) (x s) ≤ ENNReal.ofReal (ε / 2) :=
    (edist_le_modulusOfContinuityOn (mem_of_mem_nhds hKt) hsK hst).trans (hB x hx)
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at h1
  exact h1.trans_lt (half_lt_self hε)

/-- Step for [kallenberg2021], Theorem 23.4, from the Arzelà-Ascoli theorem, a sufficient condition
in terms of the modulus of continuity: let `T` be locally compact, `S` complete and `D` dense in
`T`. A closed set `B` of `C(T, S)` is compact if the values at each `t ∈ D` of the paths in `B` stay
in a compact set, and if the moduli `w_K (x, h)`, for `x ∈ B`, are uniformly small for small `h`,
for every compact `K`. -/
theorem isCompact_of_modulus_le {T S : Type*} [PseudoMetricSpace T] [WeaklyLocallyCompactSpace T] [MetricSpace S] [CompleteSpace S]
    {D : Set T} (hD : Dense D) {B : Set C(T, S)} (hB : IsClosed B)
    (hval : ∀ t ∈ D, ∃ C : Set S, IsCompact C ∧ ∀ x ∈ B, x t ∈ C)
    (hmod : ∀ K : Set T, IsCompact K → ∀ ε : ℝ≥0∞, 0 < ε → ∃ h : ℝ, 0 < h ∧ ∀ x ∈ B, modulusOfContinuityOn K x h ≤ ε) :
    IsCompact B := by
  have hemb : Topology.IsClosedEmbedding (UniformOnFun.ofFun {K : Set T | IsCompact K} ∘ (DFunLike.coe : C(T, S) → T → S)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    have hrange := ContinuousMap.range_toUniformOnFunIsCompact (α := T) (β := S)
    change IsClosed (Set.range (ContinuousMap.toUniformOnFunIsCompact (α := T) (β := S)))
    rw [hrange]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  rw [← hB.closure_eq]
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun K hK ↦ hK) hemb ?_ ?_
  · intro K _
    refine Equicontinuous.equicontinuousOn (fun t ↦ ?_) K
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := exists_dist_lt_of_modulus_le hmod t hε
    exact ⟨δ, hδ, fun s hs x ↦ h s hs x x.2⟩
  · intro K _ t _
    have htb : TotallyBounded ((fun x : C(T, S) ↦ x t) '' B) := by
      rw [Metric.totallyBounded_iff]
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := exists_dist_lt_of_modulus_le hmod t (half_pos hε)
      obtain ⟨s, hsD, hs⟩ := hD.exists_dist_lt t hδ
      obtain ⟨C, hC, hCB⟩ := hval s hsD
      obtain ⟨F, hF, hCF⟩ := Metric.totallyBounded_iff.1 hC.totallyBounded (ε / 2) (half_pos hε)
      refine ⟨F, hF, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hCF (hCB x hx))
      refine Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩
      have h1 := h s (by rwa [dist_comm]) x hx
      have h2 := Metric.mem_ball.1 hxy
      exact Metric.mem_ball.2 ((dist_triangle _ (x s) _).trans_lt (by linarith))
    exact ⟨closure ((fun x : C(T, S) ↦ x t) '' B), htb.closure.isCompact_of_isClosed isClosed_closure,
      fun x hx ↦ subset_closure ⟨x, hx, rfl⟩⟩

/-- Step for [kallenberg2021], Theorem 23.4, a necessary condition of compactness in terms of the
modulus of continuity: on a compact set `B` of `C(T, S)`, the moduli `w_K (x, h)`, for `x ∈ B`, are
uniformly small for small `h`, for every compact `K`. -/
theorem exists_modulus_le_of_isCompact {T S : Type*} [PseudoMetricSpace T] [PseudoMetricSpace S] {B : Set C(T, S)} (hB : IsCompact B)
    {K : Set T} (hK : IsCompact K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ x ∈ B, modulusOfContinuityOn K x h ≤ ε := by
  refine hB.induction_on (p := fun s ↦ ∃ h : ℝ, 0 < h ∧ ∀ x ∈ s, modulusOfContinuityOn K x h ≤ ε) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨h, hh, ht⟩
    exact ⟨h, hh, fun x hx ↦ ht x (hst hx)⟩
  · rintro s t ⟨h, hh, hs⟩ ⟨h', hh', ht⟩
    refine ⟨min h h', lt_min hh hh', ?_⟩
    rintro x (hx | hx)
    · exact (modulusOfContinuityOn_mono subset_rfl (min_le_left _ _)).trans (hs x hx)
    · exact (modulusOfContinuityOn_mono subset_rfl (min_le_right _ _)).trans (ht x hx)
  · intro x _
    obtain ⟨h, hlt, hh⟩ := (((tendsto_modulusOfContinuityOn hK x.continuous.continuousOn).eventually
      (Iio_mem_nhds hε)).and self_mem_nhdsWithin).exists
    refine ⟨{y | modulusOfContinuityOn K y h < ε}, mem_nhdsWithin_of_mem_nhds ?_, h, hh, fun y hy ↦ le_of_lt hy⟩
    exact (isOpen_Iio.preimage (continuous_modulusOfContinuityOn hK h)).mem_nhds hlt

/-! ### Tightness -/

section Tightness

variable {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}

/-- [kallenberg2021], Theorem 23.4 (iii): if the continuous processes `X i` are tight in `C(T, S)`,
then for every compact `K` the variables `X i t`, for all `i` and all `t ∈ K` together, are tight in
`S`. -/
theorem isTightMeasureSet_biUnion_eval_of_isTightMeasureSet {T : Type*} [MetricSpace T] [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {X : ∀ i, Ω i → C(T, S)} (hX : ∀ i, AEMeasurable (X i) (P i))
    (h : IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i))) {K : Set T} (hK : IsCompact K) :
    IsTightMeasureSet (⋃ t ∈ K, Set.range fun i ↦ (P i).map fun ω ↦ X i ω t) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h ⊢
  intro ε hε
  obtain ⟨B, hB, hBε⟩ := h ε hε
  have hKc : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let Q : Set S := (fun p : C(K, S) × K ↦ p.1 p.2) '' (((fun x : C(T, S) ↦ x.restrict K) '' B) ×ˢ Set.univ)
  have hQ : IsCompact Q :=
    ((hB.image (ContinuousMap.continuous_restrict K)).prod isCompact_univ).image continuous_eval
  refine ⟨Q, hQ, fun μ hμ ↦ ?_⟩
  obtain ⟨t, ht, i, rfl⟩ := Set.mem_iUnion₂.1 hμ
  have hmeas : AEMeasurable (fun ω ↦ X i ω t) (P i) :=
    (ContinuousMap.measurable_eval t).comp_aemeasurable (hX i)
  change (P i).map (fun ω ↦ X i ω t) Qᶜ ≤ ε
  rw [Measure.map_apply_of_aemeasurable hmeas hQ.isClosed.measurableSet.compl]
  have hsub : (fun ω ↦ X i ω t) ⁻¹' Qᶜ ⊆ X i ⁻¹' Bᶜ := fun ω hω hωB ↦
    hω ⟨((X i ω).restrict K, ⟨t, ht⟩), ⟨⟨X i ω, hωB, rfl⟩, Set.mem_univ _⟩, rfl⟩
  exact (measure_mono hsub).trans
    ((Measure.map_apply_of_aemeasurable (hX i) hB.isClosed.measurableSet.compl).symm.le.trans (hBε _ ⟨i, rfl⟩))

/-- The moduli of continuity of a tight family of continuous processes tend to `0` in mean,
uniformly over the family. -/
private theorem tendsto_iSup_lintegral_modulus_of_isTightMeasureSet {T : Type*} [MetricSpace T] [MetricSpace S]
    [∀ i, IsProbabilityMeasure (P i)] {X : ∀ i, Ω i → C(T, S)} (hX : ∀ i, AEMeasurable (X i) (P i))
    (h : IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i))) {K : Set T} (hK : IsCompact K) :
    Tendsto (fun h ↦ ⨆ i, ∫⁻ ω, min (modulusOfContinuityOn K (X i ω) h) 1 ∂P i) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨B, hB, hBε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h (ε / 2) hε2
  obtain ⟨h₀, hh₀, hmod⟩ := exists_modulus_le_of_isCompact hB hK hε2
  filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
  refine iSup_le fun i ↦ ?_
  have hPi : P i (X i ⁻¹' Bᶜ) ≤ ε / 2 :=
    (Measure.map_apply_of_aemeasurable (hX i) hB.isClosed.measurableSet.compl).symm.le.trans (hBε _ ⟨i, rfl⟩)
  calc ∫⁻ ω, min (modulusOfContinuityOn K (X i ω) h) 1 ∂P i
      ≤ ∫⁻ ω, (ε / 2 + (X i ⁻¹' Bᶜ).indicator 1 ω) ∂P i := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases hω : X i ω ∈ B
        · exact (min_le_left _ _).trans (((modulusOfContinuityOn_mono subset_rfl hh.2.le).trans (hmod _ hω)).trans le_self_add)
        · have hω' : ω ∈ X i ⁻¹' Bᶜ := hω
          rw [Set.indicator_of_mem hω']
          exact (min_le_right _ _).trans le_add_self
    _ = ε / 2 + ∫⁻ ω, (X i ⁻¹' Bᶜ).indicator 1 ω ∂P i := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        exact (lintegral_indicator_one_le _).trans hPi
    _ = ε := ENNReal.add_halves ε

/-- Markov's inequality for the modulus of continuity: if the truncated moduli of the processes tend
to `0` in mean, uniformly over the family, then at a suitable scale they are at most `a`, outside
events of probability at most `δ`. -/
private theorem exists_measure_modulus_gt_le {T : Type*} [MetricSpace T] [MetricSpace S]
    {X : ∀ i, Ω i → C(T, S)} (hX : ∀ i, AEMeasurable (X i) (P i)) {K : Set T} (hK : IsCompact K)
    (h : Tendsto (fun h ↦ ⨆ i, ∫⁻ ω, min (modulusOfContinuityOn K (X i ω) h) 1 ∂P i) (𝓝[>] 0) (𝓝 0))
    {a δ : ℝ≥0∞} (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ ∀ i, P i {ω | ¬ modulusOfContinuityOn K (X i ω) h ≤ a} ≤ δ := by
  have ha' : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
  obtain ⟨r, hr, hr0⟩ := ((ENNReal.tendsto_nhds_zero.1 h (a * δ) (ENNReal.mul_pos ha.ne' hδ.ne')).and
    self_mem_nhdsWithin).exists
  refine ⟨r, hr0, fun i ↦ ?_⟩
  have hmeas : AEMeasurable (fun ω ↦ min (modulusOfContinuityOn K (X i ω) r) 1) (P i) :=
    ((continuous_modulusOfContinuityOn hK r).measurable.comp_aemeasurable (hX i)).min aemeasurable_const
  have h1 : a * P i {ω | a ≤ min (modulusOfContinuityOn K (X i ω) r) 1} ≤ a * δ :=
    ((mul_meas_ge_le_lintegral₀ hmeas a).trans
      (le_iSup (fun i ↦ ∫⁻ ω, min (modulusOfContinuityOn K (X i ω) r) 1 ∂P i) i)).trans hr
  refine (measure_mono fun ω hω ↦ ?_).trans ((ENNReal.mul_le_mul_iff_right ha.ne' ha').1 h1)
  exact le_min (not_le.1 hω).le ha1

/-- [kallenberg2021], Theorem 23.4 (Prohorov): let `X i` be continuous processes on `T` with values
in `S`, and `A` dense in `T`. The family is tight in `C(T, S)` iff (i) the variables `X i t` are
tight in `S`, for every `t ∈ A`, and (ii) `sup_i E (w_K (X i, h) ∧ 1) → 0` as `h → 0`, for every
compact `K`. The space `T` need not be complete. -/
theorem isTightMeasureSet_continuousMap_iff [∀ i, IsProbabilityMeasure (P i)] {T : Type*} [MetricSpace T] [LocallyCompactSpace T]
    [SecondCountableTopology T] [MetricSpace S] [CompleteSpace S] [MeasurableSpace S] [BorelSpace S]
    {A : Set T} (hA : Dense A) {X : ∀ i, Ω i → C(T, S)} (hX : ∀ i, AEMeasurable (X i) (P i)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) ↔
      (∀ t ∈ A, IsTightMeasureSet (Set.range fun i ↦ (P i).map fun ω ↦ X i ω t)) ∧
        ∀ K : Set T, IsCompact K →
          Tendsto (fun h ↦ ⨆ i, ∫⁻ ω, min (modulusOfContinuityOn K (X i ω) h) 1 ∂P i) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun h ↦ ⟨fun t _ ↦ ?_, fun K hK ↦ tendsto_iSup_lintegral_modulus_of_isTightMeasureSet hX h hK⟩, ?_⟩
  · exact (isTightMeasureSet_biUnion_eval_of_isTightMeasureSet hX h (isCompact_singleton (x := t))).subset
      (Set.subset_biUnion_of_mem (u := fun t ↦ Set.range fun i ↦ (P i).map fun ω ↦ X i ω t) (Set.mem_singleton t))
  rintro ⟨hval, hmod⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨D, hDA, hDc, hD⟩ := hA.exists_countable_dense_subset
  have hDc' : Countable D := hDc.to_subtype
  let E : CompactExhaustion T := CompactExhaustion.choice T
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε2 D
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_pos_sum_of_countable' hε2 (ℕ × ℕ)
  choose C hC hCδ using fun t : D ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (hval t (hDA t.2)) (δ t) (hδ t)
  choose r hr hrη using fun p : ℕ × ℕ ↦ exists_measure_modulus_gt_le hX (E.isCompact p.1) (hmod _ (E.isCompact p.1))
    (a := ((p.2 + 1 : ℕ) : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _))
    (ENNReal.inv_le_one.2 (by exact_mod_cast Nat.le_add_left 1 p.2)) (hη p)
  let B : Set C(T, S) := (⋂ t : D, {x | x t ∈ C t}) ∩
    ⋂ p : ℕ × ℕ, {x | modulusOfContinuityOn (E p.1) x (r p) ≤ ((p.2 + 1 : ℕ) : ℝ≥0∞)⁻¹}
  have hBclosed : IsClosed B :=
    (isClosed_iInter fun t ↦ (hC t).isClosed.preimage (continuous_eval_const (t : T))).inter
      (isClosed_iInter fun p ↦ isClosed_Iic.preimage (continuous_modulusOfContinuityOn (E.isCompact p.1) (r p)))
  have hBcompact : IsCompact B := by
    refine isCompact_of_modulus_le hD hBclosed
      (fun t ht ↦ ⟨C ⟨t, ht⟩, hC _, fun x hx ↦ Set.mem_iInter.1 hx.1 ⟨t, ht⟩⟩) fun K hK a ha ↦ ?_
    obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hK
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt ha.ne'
    refine ⟨r (n, k), hr _, fun x hx ↦ (modulusOfContinuityOn_mono hn le_rfl).trans
      ((Set.mem_iInter.1 hx.2 (n, k)).trans (le_trans ?_ hk.le))⟩
    exact ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ k)
  refine ⟨B, hBcompact, ?_⟩
  rintro _ ⟨i, rfl⟩
  change (P i).map (X i) Bᶜ ≤ ε
  rw [Measure.map_apply_of_aemeasurable (hX i) hBclosed.measurableSet.compl]
  have hsub : X i ⁻¹' Bᶜ ⊆ (⋃ t : D, (fun ω ↦ X i ω t) ⁻¹' (C t)ᶜ) ∪
      ⋃ p : ℕ × ℕ, {ω | ¬ modulusOfContinuityOn (E p.1) (X i ω) (r p) ≤ ((p.2 + 1 : ℕ) : ℝ≥0∞)⁻¹} := by
    intro ω hω
    by_contra hcon
    rw [Set.mem_union, not_or, Set.mem_iUnion, Set.mem_iUnion, not_exists, not_exists] at hcon
    exact hω ⟨Set.mem_iInter.2 fun t ↦ not_not.1 (hcon.1 t), Set.mem_iInter.2 fun p ↦ not_not.1 (hcon.2 p)⟩
  have hvalε (t : D) : P i ((fun ω ↦ X i ω t) ⁻¹' (C t)ᶜ) ≤ δ t :=
    (Measure.map_apply_of_aemeasurable ((ContinuousMap.measurable_eval (t : T)).comp_aemeasurable (hX i))
      (hC t).isClosed.measurableSet.compl).symm.le.trans (hCδ t _ ⟨i, rfl⟩)
  calc P i (X i ⁻¹' Bᶜ)
      ≤ ∑' t : D, δ t + ∑' p : ℕ × ℕ, η p :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
          ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hvalε))
          ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun p ↦ hrη p i))))
    _ ≤ ε / 2 + ε / 2 := add_le_add hδε.le hηε.le
    _ = ε := ENNReal.add_halves ε

end Tightness

end Kallenberg.Internal.FunctionalConvergence
