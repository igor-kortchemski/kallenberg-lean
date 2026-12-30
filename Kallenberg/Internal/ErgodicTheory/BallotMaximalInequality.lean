/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.Extension
public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.MaximalErgodicInequality
public import Kallenberg.Internal.ErgodicTheory.StationarySequenceChecks
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Auxiliary results

The ballot inequality for stationary sequences, and uniform variables from conditional tails.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.BallotTheorems`.

* `exists_extension_uniform_mul_le_of_tail_le`: if `r P(A ∩ {M > r}) ≤ E[Y ; A]` for all `A ∈ 𝓖` and
  `r > 0`, where `Y` is `𝓖`-measurable, then `σ M ≤ Y` for a uniform variable `σ` that is
  independent of `𝓖`. The variable `M` is written as a decreasing function of `σ`, given `𝓖`.
* `mul_measure_inter_iSup_average_gt_le`: the maximal inequality on an invariant event, from Hopf's
  lemma. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Decreasing quantiles of a kernel -/

section Quantile

variable {E : Type*} [MeasurableSpace E]

/-- The decreasing quantile function of the kernel `κ`: the infimum of the rational `r ≥ 0` with
`κ x (r, ∞] < u`. -/
private noncomputable def tailQuantile (κ : Kernel E ℝ≥0∞) (p : E × unitInterval) : ℝ≥0∞ :=
  ⨅ (r : ℚ) (_ : κ p.1 (Set.Ioi (Real.toNNReal r : ℝ≥0∞)) < ENNReal.ofReal p.2), (Real.toNNReal r : ℝ≥0∞)

private lemma tailQuantile_lt_iff {κ : Kernel E ℝ≥0∞} {p : E × unitInterval} {t : ℝ≥0∞} :
    tailQuantile κ p < t ↔ ∃ r : {r : ℚ // (Real.toNNReal r : ℝ≥0∞) < t},
      κ p.1 (Set.Ioi (Real.toNNReal r.1 : ℝ≥0∞)) < ENNReal.ofReal p.2 := by
  simp only [tailQuantile, iInf_lt_iff]
  constructor
  · rintro ⟨r, h1, h2⟩
    exact ⟨⟨r, h2⟩, h1⟩
  · rintro ⟨⟨r, h2⟩, h1⟩
    exact ⟨r, h1, h2⟩

private lemma measurable_tailQuantile (κ : Kernel E ℝ≥0∞) : Measurable (tailQuantile κ) := by
  refine measurable_of_Iio fun t ↦ ?_
  have h : tailQuantile κ ⁻¹' Set.Iio t = ⋃ r : {r : ℚ // (Real.toNNReal r : ℝ≥0∞) < t},
      {p : E × unitInterval | κ p.1 (Set.Ioi (Real.toNNReal r.1 : ℝ≥0∞)) < ENNReal.ofReal p.2} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iio, tailQuantile_lt_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [h]
  refine MeasurableSet.iUnion fun r ↦ measurableSet_lt ?_ ?_
  · exact (Kernel.measurable_coe κ measurableSet_Ioi).comp measurable_fst
  · exact (measurable_subtype_coe.comp measurable_snd).ennreal_ofReal

/-- The set of the `u` with `a < u` has volume `1 - a`. -/
private lemma volume_lt_ofReal {a : ℝ≥0∞} (ha : a ≤ 1) : volume {u : unitInterval | a < ENNReal.ofReal u} = 1 - a := by
  have ha' : a ≠ ∞ := (ha.trans_lt ENNReal.one_lt_top).ne
  have h1 : a.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have h : {u : unitInterval | a < ENNReal.ofReal u} = Set.Ioi (⟨a.toReal, ENNReal.toReal_nonneg, h1⟩ : unitInterval) := by
    ext u
    rw [Set.mem_ofPred_eq, Set.mem_Ioi, ← Subtype.coe_lt_coe, ENNReal.lt_ofReal_iff_toReal_lt ha']
  rw [h, unitInterval.volume_Ioi, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal ha']

/-- For a uniform variable `u`, the quantile function at `u` has the law `κ x`. -/
private lemma map_tailQuantile (κ : Kernel E ℝ≥0∞) [IsMarkovKernel κ] (x : E) :
    (volume : Measure unitInterval).map (fun u ↦ tailQuantile κ (x, u)) = κ x := by
  have hm : Measurable fun u : unitInterval ↦ tailQuantile κ (x, u) := (measurable_tailQuantile κ).comp measurable_prodMk_left
  have : IsProbabilityMeasure ((volume : Measure unitInterval).map fun u ↦ tailQuantile κ (x, u)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have key : ∀ t, (volume : Measure unitInterval).map (fun u ↦ tailQuantile κ (x, u)) (Set.Iio t) = κ x (Set.Iio t) := by
    intro t
    have hmono : ∀ r s : {r : ℚ // (Real.toNNReal r : ℝ≥0∞) < t}, r ≤ s →
        (Real.toNNReal r.1 : ℝ≥0∞) ≤ (Real.toNNReal s.1 : ℝ≥0∞) := fun r s h ↦
      ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (Rat.cast_le.2 h))
    have h1 : (fun u : unitInterval ↦ tailQuantile κ (x, u)) ⁻¹' Set.Iio t =
        ⋃ r : {r : ℚ // (Real.toNNReal r : ℝ≥0∞) < t},
          {u : unitInterval | κ x (Set.Ioi (Real.toNNReal r.1 : ℝ≥0∞)) < ENNReal.ofReal u} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iio, tailQuantile_lt_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    have h2 : Set.Iio t = ⋃ r : {r : ℚ // (Real.toNNReal r : ℝ≥0∞) < t}, Set.Iic (Real.toNNReal r.1 : ℝ≥0∞) := by
      ext y
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hy
        obtain ⟨q, _, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hy
        exact ⟨⟨q, hq2⟩, hq1.le⟩
      · rintro ⟨r, hr⟩
        exact hr.trans_lt r.2
    have hmon1 : Monotone fun r : {r : ℚ // (Real.toNNReal r : ℝ≥0∞) < t} ↦
        {u : unitInterval | κ x (Set.Ioi (Real.toNNReal r.1 : ℝ≥0∞)) < ENNReal.ofReal u} := fun r s h u hu ↦
      lt_of_le_of_lt (measure_mono (Set.Ioi_subset_Ioi (hmono r s h))) hu
    have hmon2 : Monotone fun r : {r : ℚ // (Real.toNNReal r : ℝ≥0∞) < t} ↦ Set.Iic (Real.toNNReal r.1 : ℝ≥0∞) :=
      fun r s h ↦ Set.Iic_subset_Iic.2 (hmono r s h)
    rw [Measure.map_apply hm measurableSet_Iio, h1, h2, hmon1.directed_le.measure_iUnion, hmon2.directed_le.measure_iUnion]
    refine iSup_congr fun r ↦ ?_
    rw [volume_lt_ofReal prob_le_one, ← prob_compl_eq_one_sub measurableSet_Ioi, Set.compl_Ioi]
  refine Measure.ext_of_Ici _ _ fun t ↦ ?_
  rw [← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, prob_compl_eq_one_sub measurableSet_Iio, key t]

/-- If the tails of `κ x` are at most `y / r`, then `u` times the quantile function at `u` is at
most `y`. -/
private lemma ofReal_mul_tailQuantile_le {κ : Kernel E ℝ≥0∞} {x : E} {y : ℝ≥0∞}
    (h : ∀ r : ℚ, (Real.toNNReal r : ℝ≥0∞) * κ x (Set.Ioi (Real.toNNReal r : ℝ≥0∞)) ≤ y) (u : unitInterval) :
    ENNReal.ofReal u * tailQuantile κ (x, u) ≤ y := by
  by_contra! hlt
  have hu0 : ENNReal.ofReal (u : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlt
    exact not_lt_zero hlt
  have h1 : y / ENNReal.ofReal u < tailQuantile κ (x, u) :=
    ENNReal.div_lt_of_lt_mul' hlt
  obtain ⟨r, _, hr1, hr2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h1
  have h2 : ENNReal.ofReal (u : ℝ) ≤ κ x (Set.Ioi (Real.toNNReal r : ℝ≥0∞)) := by
    by_contra! h3
    exact hr2.not_ge (iInf₂_le (f := fun (r : ℚ) (_ : κ x (Set.Ioi (Real.toNNReal r : ℝ≥0∞)) < ENNReal.ofReal u) ↦
      (Real.toNNReal r : ℝ≥0∞)) r h3)
  have h4 : y < Real.toNNReal r * ENNReal.ofReal u :=
    (ENNReal.div_lt_iff (Or.inl hu0) (Or.inl ENNReal.ofReal_ne_top)).1 hr1
  exact (h4.trans_le (mul_le_mul_right h2 _)).not_ge (h r)

end Quantile

/-! ### Uniform variables from conditional tails -/

section Uniform

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The version of `exists_extension_uniform_mul_le_of_tail_le` for the σ-field that is generated by
a random element `X`. -/
private lemma exists_extension_uniform_mul_le_of_tail_le_comap {E : Type v} [MeasurableSpace E] {X : Ω → E} (hX : Measurable X)
    {Y : E → ℝ≥0∞} (hY : Measurable Y) {M : Ω → ℝ≥0∞} (hM : Measurable M)
    (h : ∀ A, MeasurableSet A → ∀ r : ℝ≥0, 0 < r → r * P (X ⁻¹' A ∩ {ω | (r : ℝ≥0∞) < M ω}) ≤ ∫⁻ ω in X ⁻¹' A, Y (X ω) ∂P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        IndepFun σ (fun ω ↦ X (π ω)) P' ∧ ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) * M (π ω) ≤ Y (X (π ω)) := by
  let κ : Kernel E ℝ≥0∞ := condDistrib M X P
  let μ : Measure E := P.map X
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hdis : μ ⊗ₘ κ = P.map fun ω ↦ (X ω, M ω) := compProd_map_condDistrib hX.aemeasurable hM.aemeasurable
  -- the tails of the conditional law
  have htail : ∀ᵐ x ∂μ, ∀ r : ℚ, (Real.toNNReal r : ℝ≥0∞) * κ x (Set.Ioi (Real.toNNReal r : ℝ≥0∞)) ≤ Y x := by
    refine ae_all_iff.2 fun r ↦ ?_
    rcases eq_or_ne (Real.toNNReal r) 0 with h0 | h0
    · refine .of_forall fun x ↦ ?_
      simp [h0]
    have hκm : Measurable fun x ↦ κ x (Set.Ioi (Real.toNNReal r : ℝ≥0∞)) := Kernel.measurable_coe κ measurableSet_Ioi
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hκm.const_mul _) fun A hA _ ↦ ?_
    rw [lintegral_const_mul _ hκm, ← Measure.compProd_apply_prod hA measurableSet_Ioi, hdis,
      Measure.map_apply (hX.prodMk hM) (hA.prod measurableSet_Ioi), setLIntegral_map hA hY hX]
    exact h A hA _ (pos_iff_ne_zero.2 h0)
  -- the model `(X, q(X, u), u)`
  let P₀ : Measure (E × unitInterval) := μ.prod volume
  have hq := measurable_tailQuantile κ
  have hlaw : P₀.map (fun p ↦ (p.1, tailQuantile κ p)) = μ ⊗ₘ κ := by
    ext s hs
    have hm1 : Measurable fun p : E × unitInterval ↦ (p.1, tailQuantile κ p) := measurable_fst.prodMk hq
    rw [Measure.map_apply hm1 hs, Measure.prod_apply (hm1 hs), Measure.compProd_apply hs]
    refine lintegral_congr fun x ↦ ?_
    have hqx : Measurable fun u : unitInterval ↦ tailQuantile κ (x, u) := hq.comp measurable_prodMk_left
    rw [← map_tailQuantile κ x, Measure.map_apply hqx (measurable_prodMk_left hs)]
    rfl
  have hid : IdentDistrib (fun ω ↦ (X ω, M ω)) (fun p : E × unitInterval ↦ (p.1, tailQuantile κ p)) P P₀ :=
    ⟨(hX.prodMk hM).aemeasurable, (measurable_fst.prodMk hq).aemeasurable, by rw [hlaw, hdis]⟩
  obtain ⟨Ω', mΩ', P', π, σ, hP', hπ, hsurj, hσ, hident, -⟩ :=
    Kallenberg.Internal.Conditioning.exists_extension_transfer (measurable_fst.prodMk hq) (measurable_snd (α := E) (β := unitInterval))
      (hX.prodMk hM) (measurable_const (a := ())) hid
  have hXπ : Measurable fun ω ↦ X (π ω) := hX.comp hπ.measurable
  have hσlaw : P'.map σ = volume := by
    have h1 := (hident.comp measurable_snd).map_eq
    have h2 : P₀.map Prod.snd = (volume : Measure unitInterval) := measurePreserving_snd.map_eq
    exact h1.trans h2
  have hXlaw : P'.map (fun ω ↦ X (π ω)) = μ := by
    have h1 := Measure.map_map (μ := P') hX hπ.measurable
    rw [hπ.map_eq] at h1
    exact h1.symm
  refine ⟨Ω', mΩ', P', π, σ, hP', hπ, hsurj, hσ, ⟨hσ.aemeasurable, hσlaw⟩, ?_, ?_⟩
  · refine IndepFun.symm ((indepFun_iff_map_prod_eq_prod_map_map hXπ.aemeasurable hσ.aemeasurable).2 ?_)
    rw [hσlaw, hXlaw]
    have h1 := (hident.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).map_eq
    exact h1.trans Measure.map_id
  · have hset : MeasurableSet {p : (E × ℝ≥0∞) × unitInterval | ENNReal.ofReal p.2 * p.1.2 ≤ Y p.1.1} :=
      measurableSet_le ((measurable_subtype_coe.comp measurable_snd).ennreal_ofReal.mul (measurable_snd.comp measurable_fst))
        (hY.comp (measurable_fst.comp measurable_fst))
    refine hident.symm.ae_snd hset ?_
    have h1 : ∀ᵐ p ∂P₀, ∀ r : ℚ, (Real.toNNReal r : ℝ≥0∞) * κ p.1 (Set.Ioi (Real.toNNReal r : ℝ≥0∞)) ≤ Y p.1 :=
      Measure.quasiMeasurePreserving_fst.ae htail
    filter_upwards [h1] with p hp
    exact ofReal_mul_tailQuantile_le hp p.2

/-- Step for [kallenberg2021], Theorem 25.27 and Corollary 25.28: let `Y` be measurable for a
σ-field `𝓖`, and let `M` be a random variable in `[0, ∞]` with `r P(A ∩ {M > r}) ≤ E[Y ; A]` for all
`A ∈ 𝓖` and `r > 0`. On an extension of the probability space there is a uniform variable `σ`,
independent of `𝓖`, with `σ M ≤ Y` almost surely. -/
theorem exists_extension_uniform_mul_le_of_tail_le {Ω : Type u} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (h𝓖 : 𝓖 ≤ m) {Y : Ω → ℝ≥0∞} (hY : Measurable[𝓖] Y) {M : Ω → ℝ≥0∞} (hM : Measurable[m] M)
    (h : ∀ A, MeasurableSet[𝓖] A → ∀ r : ℝ≥0, 0 < r → r * P (A ∩ {ω | (r : ℝ≥0∞) < M ω}) ≤ ∫⁻ ω in A, Y ω ∂P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        Indep (MeasurableSpace.comap σ inferInstance) (𝓖.comap π) P' ∧
        ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) * M (π ω) ≤ Y (π ω) :=
  @exists_extension_uniform_mul_le_of_tail_le_comap Ω m P _ Ω 𝓖 id ((@measurable_id Ω m).mono le_rfl h𝓖) Y hY M hM h

end Uniform

/-! ### The maximal inequality on an invariant event -/

section Maximal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S]

/-- Step for [kallenberg2021], Corollary 25.28: let `T` preserve the law of `ξ`, let `f ≥ 0` be
measurable, and let `M` be the supremum of the averages `n⁻¹ ∑_{k < n} f(T^k ξ)`, `n ≥ 1`. Then
`r P(ξ ∈ J, M > r) ≤ E[f(ξ) ; ξ ∈ J]` for every invariant set `J` and every `r ≥ 0`. -/
theorem mul_measure_inter_iSup_average_gt_le {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S} (hT : MeasurePreserving T (P.map ξ) (P.map ξ))
    {f : S → ℝ≥0} (hf : Measurable f) {J : Set S} (hJ : MeasurableSet[MeasurableSpace.invariants T] J) (r : ℝ≥0) :
    r * P (ξ ⁻¹' J ∩ {ω | (r : ℝ≥0∞) < ⨆ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), (f (T^[k] (ξ ω)) : ℝ≥0∞)}) ≤
      ∫⁻ ω in ξ ⁻¹' J, (f (ξ ω) : ℝ≥0∞) ∂P := by
  classical
  obtain ⟨hJm, hJinv⟩ := hJ
  set M : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), (f (T^[k] (ξ ω)) : ℝ≥0∞) with hMdef
  have hMm : Measurable M := by
    refine Measurable.iSup fun n ↦ Measurable.const_mul ?_ _
    exact Finset.measurable_fun_sum _ fun k _ ↦ (hf.comp ((hT.measurable.iterate k).comp hξ)).coe_nnreal_ennreal
  rcases eq_or_ne (∫⁻ ω in ξ ⁻¹' J, (f (ξ ω) : ℝ≥0∞) ∂P) ∞ with htop | hfin
  · rw [htop]
    exact le_top
  have hJk : ∀ k s, T^[k] s ∈ J ↔ s ∈ J := by
    intro k
    induction k with
    | zero => exact fun s ↦ Iff.rfl
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply, ih (T s)]
      change s ∈ T ⁻¹' J ↔ s ∈ J
      rw [hJinv]
  let g : S → ℝ := J.indicator fun s ↦ (f s : ℝ) - r
  have hg : Measurable g := (hf.coe_nnreal_real.sub_const _).indicator hJm
  have hst : IsStationaryProcess (fun n ω ↦ g (T^[n] (ξ ω))) P :=
    isStationaryProcess_comp_iterate hT.measurable ((measurePreserving_map_iff_identDistrib hξ.aemeasurable hT.measurable).1 hT) hg
  have hfint : IntegrableOn (fun ω ↦ (f (ξ ω) : ℝ)) (ξ ⁻¹' J) P := by
    refine ⟨(hf.comp hξ).coe_nnreal_real.aestronglyMeasurable, ?_⟩
    simpa [hasFiniteIntegral_iff_enorm, NNReal.enorm_eq] using lt_top_iff_ne_top.2 hfin
  have hint : Integrable (fun ω ↦ g (T^[0] (ξ ω))) P := by
    have h1 : (fun ω ↦ g (T^[0] (ξ ω))) = (ξ ⁻¹' J).indicator fun ω ↦ (f (ξ ω) : ℝ) - r := rfl
    rw [h1, integrable_indicator_iff (hξ hJm)]
    exact hfint.sub integrableOn_const
  have hhopf := setIntegral_iSup_sum_pos_nonneg hst hint
  have hE : {ω | (0 : EReal) < ⨆ n : ℕ, ((∑ k ∈ Finset.range (n + 1), g (T^[k] (ξ ω)) : ℝ) : EReal)} =
      ξ ⁻¹' J ∩ {ω | (r : ℝ≥0∞) < M ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, hMdef, lt_iSup_iff]
    by_cases hω : ξ ω ∈ J
    · simp only [hω, true_and]
      refine exists_congr fun n ↦ ?_
      have h1 : ∑ k ∈ Finset.range (n + 1), g (T^[k] (ξ ω)) =
          ((∑ k ∈ Finset.range (n + 1), f (T^[k] (ξ ω)) : ℝ≥0) : ℝ) - ((r * (n + 1) : ℝ≥0) : ℝ) := by
        rw [Finset.sum_congr rfl fun k _ ↦ Set.indicator_of_mem ((hJk k _).2 hω) _, Finset.sum_sub_distrib]
        simp
        ring
      have h2 : ((n : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), (f (T^[k] (ξ ω)) : ℝ≥0∞) =
          (∑ k ∈ Finset.range (n + 1), f (T^[k] (ξ ω)) : ℝ≥0) / ((n + 1 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.div_eq_inv_mul]
        push_cast
        rfl
      rw [h1, h2, ← EReal.coe_zero, EReal.coe_lt_coe_iff, sub_pos, NNReal.coe_lt_coe,
        ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl ENNReal.coe_ne_top), ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
    · simp only [hω, false_and, iff_false, not_exists]
      intro n
      rw [Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun h ↦ hω ((hJk k _).1 h)) _]
      simp
  set A : Set Ω := ξ ⁻¹' J ∩ {ω | (r : ℝ≥0∞) < M ω} with hA
  have hAm : MeasurableSet A := (hξ hJm).inter (measurableSet_lt measurable_const hMm)
  have hfA : IntegrableOn (fun ω ↦ (f (ξ ω) : ℝ)) A P := hfint.mono_set Set.inter_subset_left
  have h3 : ∫ ω in A, g (T^[0] (ξ ω)) ∂P = ∫ ω in A, (f (ξ ω) : ℝ) ∂P - ∫ _ in A, (r : ℝ) ∂P := by
    rw [← integral_sub hfA integrableOn_const]
    exact setIntegral_congr_fun hAm fun ω hω ↦ Set.indicator_of_mem (s := J) hω.1 fun s ↦ (f s : ℝ) - r
  rw [hE, h3, sub_nonneg] at hhopf
  calc (r : ℝ≥0∞) * P A = ∫⁻ _ in A, (r : ℝ≥0∞) ∂P := (setLIntegral_const A _).symm
    _ = ENNReal.ofReal (∫ _ in A, (r : ℝ) ∂P) := lintegral_coe_eq_integral (fun _ ↦ r) integrableOn_const
    _ ≤ ENNReal.ofReal (∫ ω in A, (f (ξ ω) : ℝ) ∂P) := ENNReal.ofReal_le_ofReal hhopf
    _ = ∫⁻ ω in A, (f (ξ ω) : ℝ≥0∞) ∂P := (lintegral_coe_eq_integral (fun ω ↦ f (ξ ω)) hfA).symm
    _ ≤ ∫⁻ ω in ξ ⁻¹' J, (f (ξ ω) : ℝ≥0∞) ∂P := lintegral_mono_set Set.inter_subset_left

end Maximal

/-! ### The ballot inequality for stationary sequences -/

section Ballot

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Corollary 25.28 (i), for infinite sequences: let `ξ` be a stationary sequence
in `[0, ∞)`, with partial sums `S_n`, and `ξ̄ = E(ξ_1 | 𝓘_ξ)`, which may be infinite. On an
extension of the probability space there is a uniform variable `σ`, independent of `𝓘_ξ`, with
`σ sup_{n > 0} S_n / n ≤ ξ̄` almost surely. The book's `ξ_k` is `ξ (k - 1)`. -/
theorem exists_extension_uniform_mul_iSup_average_le {ξ : ℕ → Ω → ℝ≥0} (hξ : ∀ k, Measurable (ξ k)) (hst : IsStationaryProcess ξ P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        Indep (MeasurableSpace.comap σ inferInstance)
          ((MeasurableSpace.invariants (shiftPath 1 : (ℕ → ℝ≥0) → ℕ → ℝ≥0)).comap fun ω k ↦ ξ k (π ω)) P' ∧
        ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) * ⨆ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), (ξ k (π ω) : ℝ≥0∞) ≤
          P⁻[fun ω ↦ (ξ 0 ω : ℝ≥0∞) | (MeasurableSpace.invariants (shiftPath 1 : (ℕ → ℝ≥0) → ℕ → ℝ≥0)).comap fun ω k ↦ ξ k ω]
            (π ω) := by
  have hpath : Measurable fun ω k ↦ ξ k ω := measurable_pi_iff.2 hξ
  have h𝓖 : (MeasurableSpace.invariants (shiftPath 1 : (ℕ → ℝ≥0) → ℕ → ℝ≥0)).comap (fun ω k ↦ ξ k ω) ≤ m := by
    rintro _ ⟨J, hJ, rfl⟩
    exact hpath hJ.1
  have hM : Measurable fun ω ↦ ⨆ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), (ξ k ω : ℝ≥0∞) :=
    Measurable.iSup fun n ↦ (Finset.measurable_fun_sum _ fun k _ ↦ (hξ k).coe_nnreal_ennreal).const_mul _
  obtain ⟨Ω', mΩ', P', π, σ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_extension_uniform_mul_le_of_tail_le h𝓖
    (measurable_condLExp _ P fun ω ↦ (ξ 0 ω : ℝ≥0∞)) hM fun A hA r _ ↦ by
      rw [setLIntegral_condLExp h𝓖 P _ hA]
      obtain ⟨J, hJ, rfl⟩ := hA
      have h := mul_measure_inter_iSup_average_gt_le hpath (IsStationaryProcess.measurePreserving_shiftPath hst)
        (measurable_pi_apply (0 : ℕ)) hJ r
      simpa only [shiftPath_iterate, shiftPath, Nat.zero_add] using h
  refine ⟨Ω', mΩ', P', π, σ, h1, h2, h3, h4, h5, ?_, h7⟩
  rwa [MeasurableSpace.comap_comp] at h6

end Ballot

end Kallenberg.Internal.ErgodicTheory
