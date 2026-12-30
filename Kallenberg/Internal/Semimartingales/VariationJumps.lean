/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.FiniteVariationJumpParts

/-! # Jumps of the variation of a path

For a right-continuous path of locally bounded variation: the variation path jumps by the size of
the jump, the variation measure has these jumps as atoms, it is purely atomic if the path is the sum
of its jumps, and finite sums of jumps are bounded by the variation. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

/-! ### Jumps of the variation path -/

private lemma tendsto_pathVariation_nhdsLT {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (t : ℝ≥0) :
    Tendsto (fun r : ℝ≥0 => pathVariation x r) (𝓝[<] t)
      (𝓝 ((eVariationOn x (Set.Iio t)).toReal)) := by
  have hfinIcc : eVariationOn x (Set.Icc 0 t) ≠ ∞ := by
    simpa only [BoundedVariationOn, Set.univ_inter] using hx 0 t (Set.mem_univ _) (Set.mem_univ _)
  have hfin : eVariationOn x (Set.Iio t) ≠ ∞ := by
    refine ne_top_of_le_ne_top hfinIcc (eVariationOn.mono x ?_)
    intro y hy
    exact ⟨zero_le, hy.le⟩
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    by_cases hb0 : b < 0
    · refine Eventually.of_forall fun r => ?_
      have h0 : 0 ≤ pathVariation x r := ENNReal.toReal_nonneg
      linarith
    · have hb0' : 0 ≤ b := le_of_not_gt hb0
      have hlt : ENNReal.ofReal b < eVariationOn x (Set.Iio t) := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb0').2 hb
      rw [eVariationOn] at hlt
      obtain ⟨p, hp⟩ := lt_iSup_iff.mp hlt
      let n := p.1
      let u := p.2.1
      have hu_mono : Monotone u := p.2.2.1
      have hu_mem : ∀ i, u i < t := fun i => p.2.2.2 i
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have hn' : p.1 = 0 := hn
        rw [hn'] at hp
        exfalso
        simp only [Finset.range_zero, Finset.sum_empty] at hp
        exact not_lt_of_ge (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal b) hp
      · let r0 : ℝ≥0 := u n
        have hr0 : r0 < t := hu_mem n
        have hsum_le : (∑ i ∈ Finset.range n, edist (x (u (i + 1))) (x (u i))) ≤
            ENNReal.ofReal (pathVariation x r0) := by
          let v : ℕ → ℝ≥0 := fun i => if i ≤ n then u i else u n
          have hv_mono : Monotone v := by
            intro i j hij
            dsimp [v]
            by_cases hi : i ≤ n
            · by_cases hj : j ≤ n
              · rw [ite_eq_left hi, ite_eq_left hj]
                exact hu_mono hij
              · rw [ite_eq_left hi, ite_eq_right hj]
                exact hu_mono hi
            · have hj : ¬ j ≤ n := fun h => hi (le_trans hij h)
              rw [ite_eq_right hi, ite_eq_right hj]
          have hv_mem : ∀ i, v i ∈ Set.Icc (0 : ℝ≥0) r0 := by
            intro i
            dsimp [v]
            by_cases hi : i ≤ n
            · rw [ite_eq_left hi]
              exact ⟨zero_le, hu_mono hi⟩
            · rw [ite_eq_right hi]
              exact ⟨zero_le, le_rfl⟩
          have hv_sum : (∑ i ∈ Finset.range n, edist (x (u (i + 1))) (x (u i))) =
              ∑ i ∈ Finset.range n, edist (x (v (i + 1))) (x (v i)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
            have hi0 : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
            simp [v, hi', hi0]
          rw [hv_sum]
          have hle := eVariationOn.sum_le (f := x) (s := Set.Icc (0 : ℝ≥0) r0)
            (n := n) (u := v) hv_mono hv_mem
          rw [← Kallenberg.Internal.StochasticCalculus.ofReal_pathVariation hx r0] at hle
          exact hle
        have hb_lt_r0 : b < pathVariation x r0 := by
          have hsum_gt : ENNReal.ofReal b < ENNReal.ofReal (pathVariation x r0) :=
            lt_of_lt_of_le hp hsum_le
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb0').1 hsum_gt
        have hev : ∀ᶠ r in 𝓝[<] t, r0 < r :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr0)
        filter_upwards [hev] with r hr
        exact lt_of_lt_of_le hb_lt_r0 (Kallenberg.Internal.StochasticCalculus.monotone_pathVariation hx hr.le)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with r hrt
    have hmono : eVariationOn x (Set.Icc 0 r) ≤ eVariationOn x (Set.Iio t) := by
      refine eVariationOn.mono x ?_
      intro y hy
      simp only [Set.mem_Iio]
      exact lt_of_le_of_lt hy.2 hrt
    have hle : pathVariation x r ≤ (eVariationOn x (Set.Iio t)).toReal :=
      ENNReal.toReal_mono hfin hmono
    exact lt_of_le_of_lt hle hb

private lemma leftLim_pathVariation_eq_eVariationOn_Iio {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim (fun r : ℝ≥0 => pathVariation x r) t =
      (eVariationOn x (Set.Iio t)).toReal := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  exact leftLim_eq_of_tendsto (h := hne) (tendsto_pathVariation_nhdsLT hx t)

/-- The jumps of the variation of a càdlàg path are the sizes of its jumps. -/
theorem pathJump_pathVariation {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hcad : IsCadlag x) (t : ℝ≥0) :
    pathJump (fun r : ℝ≥0 => pathVariation x r) t = |pathJump x t| := by
  by_cases ht0 : t = 0
  · subst t
    rw [Kallenberg.Internal.Compensator.pathJump_zero, Kallenberg.Internal.Compensator.pathJump_zero, abs_zero]
  · have ht : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
    have hfinIcc : eVariationOn x (Set.Icc 0 t) ≠ ∞ := by
      simpa only [BoundedVariationOn, Set.univ_inter] using hx 0 t (Set.mem_univ _) (Set.mem_univ _)
    have hfin : eVariationOn x (Set.Iio t) ≠ ∞ := by
      refine ne_top_of_le_ne_top hfinIcc (eVariationOn.mono x ?_)
      intro y hy
      exact ⟨zero_le, hy.le⟩
    have hne : (𝓝[Set.univ ∩ Set.Iio t] t).NeBot := by
      simpa [Set.univ_inter] using nhdsLT_neBot_of_exists_lt (a := t) ⟨0, ht⟩
    have hleft : Tendsto x (𝓝[Set.univ ∩ Set.Iio t] t) (𝓝 (Function.leftLim x t)) := by
      simpa [Set.univ_inter] using hcad.tendsto_nhdsLT_leftLim t
    have hsplit := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist
      (f := x) (s := Set.univ) (a := t) (l := Function.leftLim x t) hne (Set.mem_univ t) hleft
    have hsplit' : eVariationOn x (Set.Iic t) =
        eVariationOn x (Set.Iio t) + edist (x t) (Function.leftLim x t) := by
      simpa [Set.univ_inter] using hsplit
    have hIcc : Set.Icc (0 : ℝ≥0) t = Set.Iic t := by
      ext s; simp
    have hed : edist (x t) (Function.leftLim x t) = ENNReal.ofReal |pathJump x t| := by
      rw [edist_dist, Real.dist_eq, pathJump]
    have hv_eq : pathVariation x t =
        (eVariationOn x (Set.Iio t)).toReal + |pathJump x t| := by
      rw [pathVariation, hIcc, hsplit', ENNReal.toReal_add hfin (by rw [hed]; exact ENNReal.ofReal_ne_top)]
      rw [hed, ENNReal.toReal_ofReal (abs_nonneg _)]
    rw [pathJump, leftLim_pathVariation_eq_eVariationOn_Iio hx ht]
    linarith

/-- The variation measure of a càdlàg path has at each time the mass of the size of the jump. -/
theorem pathVariationMeasure_singleton_eq_ofReal_abs_pathJump {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (hcad : IsCadlag x)
    (t : ℝ≥0) :
    pathVariationMeasure x {t} = ENNReal.ofReal |pathJump x t| := by
  unfold pathVariationMeasure
  rw [(Kallenberg.Internal.Compensator.pathMeasure_spec (Kallenberg.Internal.StochasticCalculus.monotone_pathVariation hx)
      (Kallenberg.Internal.StochasticCalculus.isRightContinuous_pathVariation hx hrc)).2.1 t]
  rw [pathJump_pathVariation hx hcad t]

/-! ### Pure atomicity of the variation measure of a pure jump path -/

private lemma isBoundedlyFinite_pathMeasure {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) : (pathMeasure x).IsBoundedlyFinite := by
  refine (Measure.isBoundedlyFinite_iff_measurable).2 fun B _ hB => ?_
  obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : ℝ≥0)
  obtain ⟨N, hN⟩ := exists_nat_ge r
  have hsub : B ⊆ Set.Iic (N : ℝ≥0) := by
    intro s hs
    have hsr := hr hs
    rw [Metric.mem_closedBall] at hsr
    have hdist : dist s (0 : ℝ≥0) = (s : ℝ) := by
      rw [NNReal.dist_eq]
      simp
    rw [hdist] at hsr
    have : (s : ℝ) ≤ (N : ℝ) := le_trans hsr hN
    exact_mod_cast this
  exact lt_of_le_of_lt (measure_mono hsub) (pathMeasure_Iic_ne_top_of_monotone hmono hrc N).lt_top

private lemma measure_isPurelyAtomic_of_le_of_sigmaFinite {μ ν : Measure ℝ≥0}
    [SigmaFinite ν] (hμν : μ ≤ ν) (hν : ν.IsPurelyAtomic) : μ.IsPurelyAtomic := by
  classical
  obtain ⟨C, hC, hνC⟩ := (Kallenberg.isPurelyAtomic_iff_exists_countable ν).1 hν
  have hμC : μ Cᶜ = 0 := le_antisymm ((hμν Cᶜ).trans_eq hνC) zero_le
  unfold Measure.IsPurelyAtomic
  have hsub : (Measure.atoms μ)ᶜ ⊆ Cᶜ ∪ (C \ Measure.atoms μ) := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact Or.inr ⟨hxC, hx⟩
    · exact Or.inl hxC
  have hCdiff : μ (C \ Measure.atoms μ) = 0 := by
    have hset : C \ Measure.atoms μ =
        ⋃ x ∈ C, (if x ∈ Measure.atoms μ then (∅ : Set ℝ≥0) else {x}) := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_iUnion]
      constructor
      · intro hy
        exact ⟨y, hy.1, by simp [hy.2]⟩
      · rintro ⟨x, hx, h⟩
        by_cases hxa : x ∈ Measure.atoms μ
        · simp [hxa] at h
        · simp only [hxa, ↓reduceIte] at h
          subst h
          exact ⟨hx, hxa⟩
    rw [hset, MeasureTheory.measure_biUnion_null_iff hC]
    intro x _
    by_cases hxa : x ∈ Measure.atoms μ
    · simp [hxa]
    · simp only [hxa, ↓reduceIte]
      unfold Measure.atoms at hxa
      simp only [Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hxa
      exact hxa
  have hle : μ (Measure.atoms μ)ᶜ ≤ μ Cᶜ + μ (C \ Measure.atoms μ) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [hμC, hCdiff, add_zero] at hle
  exact le_antisymm hle zero_le

/-- The variation measure of a path equal to the sum of its jumps is purely atomic. -/
theorem isPurelyAtomic_pathVariationMeasure_of_eq_add_jumpPart {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hpure : ∀ t, x t = x 0 + finiteVariationJumpPart (fun (r : ℝ≥0) (_ : Unit) => x r) t ()) :
    (pathVariationMeasure x).IsPurelyAtomic := by
  let gp : ℝ≥0 → ℝ := fun s => max (pathJump x s) 0
  let gn : ℝ≥0 → ℝ := fun s => max (- pathJump x s) 0
  have hgp0 : gp 0 = 0 := by simp [gp, Kallenberg.Internal.Compensator.pathJump_zero]
  have hgn0 : gn 0 = 0 := by simp [gn, Kallenberg.Internal.Compensator.pathJump_zero]
  have hgp_nonneg : ∀ s, 0 ≤ gp s := fun s => le_max_right _ _
  have hgn_nonneg : ∀ s, 0 ≤ gn s := fun s => le_max_right _ _
  have hgp_le : ∀ s, gp s ≤ |pathJump x s| := by
    intro s
    dsimp [gp]
    by_cases h : 0 ≤ pathJump x s
    · rw [max_eq_left h, abs_of_nonneg h]
    · rw [max_eq_right (le_of_not_ge h)]
      exact abs_nonneg _
  have hgn_le : ∀ s, gn s ≤ |pathJump x s| := by
    intro s
    dsimp [gn]
    by_cases h : 0 ≤ -pathJump x s
    · rw [max_eq_left h, abs_of_nonpos (by linarith)]
    · rw [max_eq_right (le_of_not_ge h)]
      exact abs_nonneg _
  have hsum_abs : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |pathJump x (s : ℝ≥0)| :=
    fun t => summable_abs_pathJump hx hrc t
  have hsum_p : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => gp (s : ℝ≥0) := by
    intro t
    refine Summable.of_nonneg_of_le (fun s => hgp_nonneg (s : ℝ≥0)) ?_ (hsum_abs t)
    intro s
    exact hgp_le (s : ℝ≥0)
  have hsum_n : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => gn (s : ℝ≥0) := by
    intro t
    refine Summable.of_nonneg_of_le (fun s => hgn_nonneg (s : ℝ≥0)) ?_ (hsum_abs t)
    intro s
    exact hgn_le (s : ℝ≥0)
  let p : ℝ≥0 → ℝ := fun t => ∑' s : Set.Iic t, gp (s : ℝ≥0)
  let q : ℝ≥0 → ℝ := fun t => ∑' s : Set.Iic t, gn (s : ℝ≥0)
  have hp_mono : Monotone p := monotone_tsum_Iic_of_nonneg hgp_nonneg hsum_p
  have hq_mono : Monotone q := monotone_tsum_Iic_of_nonneg hgn_nonneg hsum_n
  have hp_rc : IsRightContinuous p := (isCadlag_tsum_Iic fun t ↦ (hsum_p t).abs).isRightContinuous
  have hq_rc : IsRightContinuous q := (isCadlag_tsum_Iic fun t ↦ (hsum_n t).abs).isRightContinuous
  have hp_jump : ∀ t, pathJump p t = gp t := fun t => pathJump_tsum_Iic hgp0 (fun t ↦ (hsum_p t).abs) t
  have hq_jump : ∀ t, pathJump q t = gn t := fun t => pathJump_tsum_Iic hgn0 (fun t ↦ (hsum_n t).abs) t
  have hp_atomic : (pathMeasure p).IsPurelyAtomic := by
    refine isPurelyAtomic_pathMeasure_of_finiteVariationContinuousPart_eq_const hp_mono hp_rc (c := 0) ?_
    intro t
    have hsum_eq : (∑' s : Set.Iic t, pathJump (fun r : ℝ≥0 => p r) (s : ℝ≥0)) =
        ∑' s : Set.Iic t, gp (s : ℝ≥0) := by
      refine tsum_congr fun s => ?_
      exact hp_jump (s : ℝ≥0)
    change p t - (∑' s : Set.Iic t, pathJump (fun r : ℝ≥0 => p r) (s : ℝ≥0)) = 0
    rw [hsum_eq]
    dsimp [p]
    ring
  have hq_atomic : (pathMeasure q).IsPurelyAtomic := by
    refine isPurelyAtomic_pathMeasure_of_finiteVariationContinuousPart_eq_const hq_mono hq_rc (c := 0) ?_
    intro t
    have hsum_eq : (∑' s : Set.Iic t, pathJump (fun r : ℝ≥0 => q r) (s : ℝ≥0)) =
        ∑' s : Set.Iic t, gn (s : ℝ≥0) := by
      refine tsum_congr fun s => ?_
      exact hq_jump (s : ℝ≥0)
    change q t - (∑' s : Set.Iic t, pathJump (fun r : ℝ≥0 => q r) (s : ℝ≥0)) = 0
    rw [hsum_eq]
    dsimp [q]
    ring
  have hdiff : ∀ s : ℝ≥0, gp s - gn s = pathJump x s := by
    intro s
    dsimp [gp, gn]
    rcases le_total 0 (pathJump x s) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have heq : ∀ t, x t - x 0 = p t - q t := by
    intro t
    have hsub : p t - q t = ∑' s : Set.Iic t, (gp (s : ℝ≥0) - gn (s : ℝ≥0)) := by
      dsimp [p, q]
      rw [← (hsum_p t).tsum_sub (hsum_n t)]
    have hjoin : (∑' s : Set.Iic t, (gp (s : ℝ≥0) - gn (s : ℝ≥0))) =
        ∑' s : Set.Iic t, pathJump x (s : ℝ≥0) := by
      refine tsum_congr fun s => hdiff (s : ℝ≥0)
    have hpure_t : x t = x 0 + (∑' s : Set.Iic t, pathJump x (s : ℝ≥0)) := by
      simpa [finiteVariationJumpPart] using hpure t
    rw [hsub, hjoin]
    linarith
  have hvar_le := Kallenberg.Internal.StochasticCalculus.pathVariationMeasure_le_add hrc
    hp_mono hp_rc hq_mono hq_rc heq
  have hpqa : (pathMeasure p + pathMeasure q).IsPurelyAtomic := isPurelyAtomic_add hp_atomic hq_atomic
  have : (pathMeasure p).IsBoundedlyFinite := isBoundedlyFinite_pathMeasure hp_mono hp_rc
  have : (pathMeasure q).IsBoundedlyFinite := isBoundedlyFinite_pathMeasure hq_mono hq_rc
  have : SigmaFinite (pathMeasure p) := Measure.sigmaFinite_of_isBoundedlyFinite _
  have : SigmaFinite (pathMeasure q) := Measure.sigmaFinite_of_isBoundedlyFinite _
  have : SigmaFinite (pathMeasure p + pathMeasure q) := inferInstance
  exact measure_isPurelyAtomic_of_le_of_sigmaFinite hvar_le hpqa

/-! ### Finite sums of jumps -/

private lemma sum_pathJump_le_sub_of_monotone {a : ℝ≥0 → ℝ} (hm : Monotone a)
    (hrc : IsRightContinuous a) {t : ℝ≥0} {F : Finset ℝ≥0} (hF : ∀ s ∈ F, s ≤ t) :
    ∑ s ∈ F, pathJump a s ≤ a t - a 0 := by
  have h := sum_pathJump_Ioc_le_of_monotone hm hrc (zero_le : 0 ≤ t) (F.subtype (· ∈ Set.Ioc 0 t))
  rw [Finset.sum_subtype_eq_sum_filter, Finset.sum_filter_of_ne] at h
  · exact h
  · intro s hs hne
    refine ⟨pos_iff_ne_zero.2 ?_, hF s hs⟩
    rintro rfl
    exact hne (Kallenberg.Internal.Compensator.pathJump_zero a)

/-- The sizes of finitely many jumps up to `t` add up to at most the variation on `[0, t]`. -/
theorem sum_abs_pathJump_le_pathVariation {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (hcad : IsCadlag x)
    {t : ℝ≥0} {F : Finset ℝ≥0} (hF : ∀ s ∈ F, s ≤ t) :
    ∑ s ∈ F, |pathJump x s| ≤ pathVariation x t := by
  have hv_mono : Monotone (fun r : ℝ≥0 => pathVariation x r) :=
    Kallenberg.Internal.StochasticCalculus.monotone_pathVariation hx
  have hv_rc : IsRightContinuous (fun r : ℝ≥0 => pathVariation x r) :=
    Kallenberg.Internal.StochasticCalculus.isRightContinuous_pathVariation hx hrc
  calc ∑ s ∈ F, |pathJump x s|
      = ∑ s ∈ F, pathJump (fun r : ℝ≥0 => pathVariation x r) s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          exact (pathJump_pathVariation hx hcad s).symm
    _ ≤ pathVariation x t - pathVariation x 0 :=
          sum_pathJump_le_sub_of_monotone hv_mono hv_rc hF
    _ = pathVariation x t := by
          rw [Kallenberg.Internal.StochasticCalculus.pathVariation_zero, sub_zero]

end Kallenberg.Internal.Semimartingales
