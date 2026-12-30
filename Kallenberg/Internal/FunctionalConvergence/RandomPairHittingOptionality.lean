/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.Analysis.Real.Cardinality
public import Kallenberg.Internal.Brownian.Reflection
public import Kallenberg.Brownian.PathProperties

/-! # Auxiliary results: optionality of the hitting time of a random pair, and the counterexample

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodEmbedding`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### The deterministic formula for the hitting time of a continuous path -/

/-- For a continuous path `w` and reals `a, b`, the time at which `w` first hits `{a, b}` is at most
`t` iff for every `k` there is a rational time `r` (or `t` itself) at which the distance of `w` to
`{a, b}` is less than `1 / (k + 1)`. -/
private lemma debut_pair_le_iff {w : ℝ≥0 → ℝ} (hw : Continuous w) (a b : ℝ) (t : ℝ≥0) :
    debut (fun p : ℝ≥0 × Unit ↦ w p.1 = a ∨ w p.1 = b) () ≤ (t : WithTop ℝ≥0) ↔
      ∀ k : ℕ,
        (∃ r : ℚ, Real.toNNReal r ≤ t ∧
          min |w (Real.toNNReal r) - a| |w (Real.toNNReal r) - b| < 1 / ((k : ℝ) + 1)) ∨
        min |w t - a| |w t - b| < 1 / ((k : ℝ) + 1) := by
  set S : Set ℝ≥0 := {s | w s = a ∨ w s = b}
  set f : ℝ≥0 → ℝ := fun s ↦ min |w s - a| |w s - b|
  have hS_eq : S = {s | f s = 0} := by
    ext s
    simp only [S, f, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> simp [h]
    · intro h
      rcases le_total |w s - a| |w s - b| with hle | hle
      · left
        rw [min_eq_left hle] at h
        exact sub_eq_zero.mp (abs_eq_zero.mp h)
      · right
        rw [min_eq_right hle] at h
        exact sub_eq_zero.mp (abs_eq_zero.mp h)
  have hf_cont : Continuous f := by
    have h1 : Continuous fun s : ℝ≥0 ↦ |w s - a| := continuous_abs.comp (hw.sub continuous_const)
    have h2 : Continuous fun s : ℝ≥0 ↦ |w s - b| := continuous_abs.comp (hw.sub continuous_const)
    exact h1.min h2
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_singleton.preimage hf_cont
  have hdeb : debut (fun p : ℝ≥0 × Unit ↦ w p.1 = a ∨ w p.1 = b) () =
      sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' S) := rfl
  constructor
  · intro hle k
    have hSne : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have htop : sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' S) = ⊤ := by
        rw [hne, Set.image_empty, sInf_empty]
      rw [hdeb, htop] at hle
      exact (WithTop.coe_lt_top t).not_ge hle
    have hsInf_le : sInf S ≤ t := by
      have h := hle
      rw [hdeb, ← WithTop.coe_sInf' hSne (OrderBot.bddBelow S)] at h
      exact WithTop.coe_le_coe.1 h
    have hsInf_mem : sInf S ∈ S := hS_closed.csInf_mem hSne (OrderBot.bddBelow S)
    have hf0 : f (sInf S) = 0 := by
      have h : w (sInf S) = a ∨ w (sInf S) = b := hsInf_mem
      rcases h with h | h
      · change min |w (sInf S) - a| |w (sInf S) - b| = 0
        rw [h, sub_self, abs_zero, min_eq_left (abs_nonneg _)]
      · change min |w (sInf S) - a| |w (sInf S) - b| = 0
        rw [h, sub_self, abs_zero, min_eq_right (abs_nonneg _)]
    by_cases hst : sInf S = t
    · right
      change f t < 1 / ((k : ℝ) + 1)
      have hft : f t = 0 := by rw [← hst]; exact hf0
      rw [hft]
      exact one_div_pos.mpr (by positivity)
    · left
      have hlt : sInf S < t := lt_of_le_of_ne hsInf_le hst
      have hval : f (sInf S) < 1 / ((k : ℝ) + 1) := by
        rw [hf0]
        exact one_div_pos.mpr (by positivity)
      have hev : ∀ᶠ s in 𝓝 (sInf S), f s < 1 / ((k : ℝ) + 1) :=
        hf_cont.continuousAt.eventually_lt continuousAt_const hval
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hmin_gt : ((sInf S : ℝ≥0) : ℝ) < min (((sInf S : ℝ≥0) : ℝ) + δ) (t : ℝ) := by
        rw [lt_min_iff]
        exact ⟨lt_add_of_pos_right _ hδ, by exact_mod_cast hlt⟩
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hmin_gt
      have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) :=
        le_trans (NNReal.coe_nonneg (sInf S)) hr1.le
      refine ⟨r, ?_, ?_⟩
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr_nonneg]
        exact le_trans hr2.le (min_le_right _ _)
      · have hdist : dist (Real.toNNReal r) (sInf S) < δ := by
          rw [NNReal.dist_eq, Real.coe_toNNReal _ hr_nonneg, abs_of_pos (sub_pos.mpr hr1)]
          have : (r : ℝ) < ((sInf S : ℝ≥0) : ℝ) + δ := lt_of_lt_of_le hr2 (min_le_left _ _)
          linarith
        exact hball hdist
  · intro h
    by_contra hnot
    have hdisj : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, f s ≠ 0 := by
      intro s hs hzero
      have hsS : s ∈ S := by rw [hS_eq]; exact hzero
      have hle : sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' S) ≤ (s : WithTop ℝ≥0) :=
        sInf_le ⟨s, hsS, rfl⟩
      have hle' : sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' S) ≤ (t : WithTop ℝ≥0) :=
        hle.trans (WithTop.coe_le_coe.2 hs.2)
      exact hnot (by rwa [hdeb])
    have hne : (Set.Icc (0 : ℝ≥0) t).Nonempty := ⟨0, le_rfl, zero_le⟩
    obtain ⟨x, hx_mem, hx_min⟩ :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn hne hf_cont.continuousOn
    have hfx_nonneg : 0 ≤ f x := le_min (abs_nonneg _) (abs_nonneg _)
    have hfx_pos : 0 < f x := lt_of_le_of_ne hfx_nonneg (Ne.symm (hdisj x hx_mem))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hfx_pos
    have hk' : 1 / ((k : ℝ) + 1) < f x := by
      simpa [Nat.cast_add, Nat.cast_one] using hk
    rcases h k with ⟨r, hrle, hrlt⟩ | htlt
    · have hqmem : Real.toNNReal r ∈ Set.Icc (0 : ℝ≥0) t := ⟨zero_le, hrle⟩
      have hle := (isMinOn_iff.1 hx_min) _ hqmem
      linarith
    · have hle := (isMinOn_iff.1 hx_min) t ⟨zero_le, le_rfl⟩
      linarith

/-- The countable event expressing that the hitting time of `{a, b}` by the process `X` is at most
`t`, at precision `1 / (k + 1)`. -/
private def pairHitSet {α : Type*} (X : ℝ≥0 → α → ℝ) (a b : α → ℝ) (t : ℝ≥0) (k : ℕ) : Set α :=
  (⋃ r : ℚ, if Real.toNNReal r ≤ t then
      {ω | min |X (Real.toNNReal r) ω - a ω| |X (Real.toNNReal r) ω - b ω| < 1 / ((k : ℝ) + 1)}
    else ∅) ∪
    {ω | min |X t ω - a ω| |X t ω - b ω| < 1 / ((k : ℝ) + 1)}

/-- The event `pairHitSet` is measurable as soon as the evaluations up to `t` and the pair `(a, b)`
are measurable. -/
private lemma measurableSet_pairHitSet {α : Type*} {m : MeasurableSpace α}
    {X : ℝ≥0 → α → ℝ} {a b : α → ℝ} {t : ℝ≥0}
    (hX : ∀ s, s ≤ t → Measurable[m] (X s)) (ha : Measurable[m] a) (hb : Measurable[m] b)
    (k : ℕ) : MeasurableSet[m] (pairHitSet X a b t k) := by
  unfold pairHitSet
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.iUnion fun r : ℚ ↦ ?_
    by_cases hr : Real.toNNReal r ≤ t
    · rw [ite_eq_left hr]
      exact measurableSet_lt
        ((continuous_abs.measurable.comp ((hX _ hr).sub ha)).min
          (continuous_abs.measurable.comp ((hX _ hr).sub hb))) measurable_const
    · rw [ite_eq_right hr]
      exact MeasurableSet.empty
  · exact measurableSet_lt
      ((continuous_abs.measurable.comp (((hX t le_rfl).sub ha))).min
        (continuous_abs.measurable.comp (((hX t le_rfl).sub hb)))) measurable_const

/-- The formula for the event `{pairHittingTime X a b ≤ t}` when the paths of `X` are continuous. -/
private lemma pairHittingTime_le_iff_mem {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {a b : Ω → ℝ}
    {ω : Ω} (hX : Continuous fun t ↦ X t ω) (t : ℝ≥0) :
    pairHittingTime X a b ω ≤ (t : WithTop ℝ≥0) ↔
      ∀ k : ℕ, ω ∈ pairHitSet X a b t k := by
  have hpair : pairHittingTime X a b ω =
      debut (fun p : ℝ≥0 × Unit ↦ X p.1 ω = a ω ∨ X p.1 ω = b ω) () := rfl
  rw [hpair, debut_pair_le_iff hX (a ω) (b ω) t]
  simp [pairHitSet]

/-! ### Optionality of the hitting time -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {B : ℝ≥0 → Ω → ℝ} {α β : Ω → ℝ}

/-- The countable formula `⋂ k, pairHitSet` is measurable in `𝓕 t`. -/
private lemma measurableSet_iInter_pairHitSet
    (h𝓕 : ∀ t, 𝓕 t = MeasurableSpace.comap (fun ω ↦ (α ω, β ω)) inferInstance ⊔
      ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] (⋂ k : ℕ, pairHitSet B α β t k) := by
  refine MeasurableSet.iInter fun k ↦ measurableSet_pairHitSet ?_ ?_ ?_ k
  · intro s hs
    have hle : MeasurableSpace.comap (B s) inferInstance ≤ 𝓕 t := by
      rw [h𝓕 t]
      exact le_trans (le_iSup₂ (f := fun s (_ : s ≤ t) ↦
        MeasurableSpace.comap (B s) inferInstance) s hs) le_sup_right
    exact (comap_measurable (B s)).mono hle le_rfl
  · have hle : MeasurableSpace.comap (fun ω ↦ (α ω, β ω)) inferInstance ≤ 𝓕 t := by
      rw [h𝓕 t]
      exact le_sup_left
    exact measurable_fst.comp ((comap_measurable (fun ω ↦ (α ω, β ω))).mono hle le_rfl)
  · have hle : MeasurableSpace.comap (fun ω ↦ (α ω, β ω)) inferInstance ≤ 𝓕 t := by
      rw [h𝓕 t]
      exact le_sup_left
    exact measurable_snd.comp ((comap_measurable (fun ω ↦ (α ω, β ω))).mono hle le_rfl)

/-- [kallenberg2021], Lemma 22.5, optionality: if every path of `B` is continuous, then
`τ = inf {t ≥ 0 ; B_t ∈ {α, β}}` is optional for the filtration `𝓕_t = σ(α, β ; B_s, s ≤ t)`. -/
theorem isStoppingTime_pairHittingTime (hB : ∀ ω, Continuous fun t ↦ B t ω)
    (h𝓕 : ∀ t, 𝓕 t = MeasurableSpace.comap (fun ω ↦ (α ω, β ω)) inferInstance ⊔
      ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance) :
    IsStoppingTime 𝓕 (pairHittingTime B α β) := by
  intro t
  have hset : {ω | pairHittingTime B α β ω ≤ (t : WithTop ℝ≥0)} =
      ⋂ k : ℕ, pairHitSet B α β t k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact pairHittingTime_le_iff_mem (hB ω) t
  rw [hset]
  exact measurableSet_iInter_pairHitSet h𝓕 t

/-- [kallenberg2021], Lemma 22.5, optionality, for paths that are continuous almost surely: the
time `τ = inf {t ≥ 0 ; B_t ∈ {α, β}}` is optional for the filtration
`𝓕_t = σ(α, β ; B_s, s ≤ t)` completed by the null sets. -/
theorem isStoppingTime_completed_pairHittingTime (hB : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (h𝓕 : ∀ t, 𝓕 t = MeasurableSpace.comap (fun ω ↦ (α ω, β ω)) inferInstance ⊔
      ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance) :
    IsStoppingTime (Ω := NullMeasurableSpace Ω P) (𝓕.completed P) (pairHittingTime B α β) := by
  intro t
  have hF : MeasurableSet[𝓕 t] (⋂ k : ℕ, pairHitSet B α β t k) :=
    measurableSet_iInter_pairHitSet h𝓕 t
  have hEF : {ω : Ω | pairHittingTime B α β ω ≤ (t : WithTop ℝ≥0)} =ᵐ[P]
      ⋂ k : ℕ, pairHitSet B α β t k := by
    filter_upwards [hB] with ω hω
    simp only [Set.mem_iInter]
    exact propext (pairHittingTime_le_iff_mem hω t)
  refine EventuallyMeasurableSet.congr (m := 𝓕 t) (l := ae P) ?_ hEF
  exact hF.eventuallyMeasurableSet

/-! ### Measurability on the space of continuous paths -/

/-- Step for [kallenberg2021], Lemma 22.5: the first hitting time of the pair `(a, b)` by a
continuous path `w`, as a function of `(a, b, w)`, is measurable. -/
theorem measurable_pairHittingTime_path :
    Measurable fun p : ℝ × ℝ × C(ℝ≥0, ℝ) ↦
      pairHittingTime (fun t (q : ℝ × ℝ × C(ℝ≥0, ℝ)) ↦ q.2.2 t)
        (fun q ↦ q.1) (fun q ↦ q.2.1) p := by
  refine measurable_of_Iic fun t ↦ ?_
  cases t with
  | top =>
      rw [Set.Iic_top, Set.preimage_univ]
      exact MeasurableSet.univ
  | coe t =>
      have hset : (fun p : ℝ × ℝ × C(ℝ≥0, ℝ) ↦
          pairHittingTime (fun t (q : ℝ × ℝ × C(ℝ≥0, ℝ)) ↦ q.2.2 t)
            (fun q ↦ q.1) (fun q ↦ q.2.1) p) ⁻¹' Set.Iic (t : WithTop ℝ≥0) =
          ⋂ k : ℕ, pairHitSet (fun t (q : ℝ × ℝ × C(ℝ≥0, ℝ)) ↦ q.2.2 t)
            (fun q ↦ q.1) (fun q ↦ q.2.1) t k := by
        ext p
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter]
        exact pairHittingTime_le_iff_mem
          (X := fun s (q : ℝ × ℝ × C(ℝ≥0, ℝ)) ↦ q.2.2 s)
          (a := fun q ↦ q.1) (b := fun q ↦ q.2.1) (ω := p)
          (by simpa using p.2.2.continuous) t
      rw [hset]
      refine MeasurableSet.iInter fun k ↦ measurableSet_pairHitSet ?_ ?_ ?_ k
      · intro s _
        exact (continuous_eval_const s).measurable.comp
          ((continuous_snd.comp continuous_snd).measurable)
      · exact measurable_fst
      · exact measurable_fst.comp measurable_snd

/-- Step for [kallenberg2021], Lemma 22.5: the value of a continuous path at its hitting time of the
pair `(a, b)`, with value `0` at `⊤`, is jointly measurable in `(a, b, w)`. -/
theorem measurable_eval_pairHittingTime_path :
    Measurable fun p : ℝ × ℝ × C(ℝ≥0, ℝ) ↦
      if pairHittingTime (fun t (q : ℝ × ℝ × C(ℝ≥0, ℝ)) ↦ q.2.2 t)
          (fun q ↦ q.1) (fun q ↦ q.2.1) p = ⊤ then 0
      else p.2.2 ((pairHittingTime (fun t (q : ℝ × ℝ × C(ℝ≥0, ℝ)) ↦ q.2.2 t)
          (fun q ↦ q.1) (fun q ↦ q.2.1) p).untopD 0) := by
  classical
  let τ : ℝ × ℝ × C(ℝ≥0, ℝ) → WithTop ℝ≥0 := fun p ↦
    pairHittingTime (fun t (q : ℝ × ℝ × C(ℝ≥0, ℝ)) ↦ q.2.2 t)
      (fun q ↦ q.1) (fun q ↦ q.2.1) p
  have hτ : Measurable τ := measurable_pairHittingTime_path
  have hval : Measurable fun p : ℝ × ℝ × C(ℝ≥0, ℝ) ↦ p.2.2 ((τ p).untopD 0) := by
    have hpair : Measurable fun p : ℝ × ℝ × C(ℝ≥0, ℝ) ↦ (p.2.2, (τ p).untopD 0) :=
      ((continuous_snd.comp continuous_snd).measurable).prodMk (hτ.untopD 0)
    exact continuous_eval.measurable.comp hpair
  have htop : MeasurableSet {p : ℝ × ℝ × C(ℝ≥0, ℝ) | τ p = ⊤} :=
    hτ (MeasurableSet.singleton (⊤ : WithTop ℝ≥0))
  exact Measurable.ite htop measurable_const hval

/-! ### The counterexample to optionality without continuous paths -/

/-- The σ-field of sets determined by countably many coordinates `X s`, `s ≤ t`. -/
@[instance_reducible]
private def countableDeterminedSpace {Ω β : Type*} [MeasurableSpace β]
    (X : ℝ≥0 → Ω → β) (t : ℝ≥0) : MeasurableSpace Ω where
  MeasurableSet' E := ∃ J : Set ℝ≥0, J.Countable ∧ J ⊆ Set.Iic t ∧
    ∀ ω ω', (∀ s ∈ J, X s ω = X s ω') → (ω ∈ E ↔ ω' ∈ E)
  measurableSet_empty := ⟨∅, Set.countable_empty, Set.empty_subset _, by simp⟩
  measurableSet_compl := by
    rintro E ⟨J, hJc, hJt, hJE⟩
    refine ⟨J, hJc, hJt, fun ω ω' h ↦ ?_⟩
    exact not_congr (hJE ω ω' h)
  measurableSet_iUnion := by
    intro f hf
    choose J hJc hJt hJf using hf
    refine ⟨⋃ n, J n, Set.countable_iUnion hJc, Set.iUnion_subset hJt, fun ω ω' h ↦ ?_⟩
    have h' : ∀ n, ∀ s ∈ J n, X s ω = X s ω' :=
      fun n s hs ↦ h s (Set.mem_iUnion.2 ⟨n, hs⟩)
    simp only [Set.mem_iUnion]
    exact exists_congr fun n ↦ hJf n ω ω' (h' n)

/-- The σ-field generated by a constant and by `X s` for `s ≤ t` consists of sets determined by
countably many coordinates. -/
private lemma measurableSpace_le_countableDeterminedSpace {Ω β γ : Type*}
    [MeasurableSpace β] [MeasurableSpace γ]
    {X : ℝ≥0 → Ω → β} {t : ℝ≥0} (c : γ) :
    MeasurableSpace.comap (fun _ : Ω ↦ c) inferInstance ⊔
        (⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (X s) inferInstance) ≤
      countableDeterminedSpace X t := by
  refine sup_le ?_ ?_
  · rintro E ⟨C, hC, rfl⟩
    refine ⟨∅, Set.countable_empty, Set.empty_subset _, fun ω ω' _ ↦ ?_⟩
    simp
  · refine iSup₂_le fun s hs ↦ ?_
    rintro E ⟨C, hC, rfl⟩
    refine ⟨{s}, Set.countable_singleton s, ?_, fun ω ω' h ↦ ?_⟩
    · simpa using hs
    · have hs_eq : X s ω = X s ω' := h s (Set.mem_singleton s)
      simp [hs_eq]

/-- The optionality in Lemma 22.5 can fail for the filtration `𝓕_t = σ(α, β ; B_s, s ≤ t)` if the
paths are continuous only almost surely: already for `α = -1` and `β = 1`, there is a Brownian
motion for which `τ` is not optional. -/
theorem exists_isBrownianReal_not_isStoppingTime_pairHittingTime :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P ∧
      (∀ t, 𝓕 t = MeasurableSpace.comap (fun _ ↦ ((-1 : ℝ), (1 : ℝ))) inferInstance ⊔
        ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance) ∧
        ¬ IsStoppingTime 𝓕 (pairHittingTime B (fun _ ↦ -1) fun _ ↦ 1) := by
  obtain ⟨Ω₀, m₀, P₀, B₀, hP₀, hB₀m, hB₀0, hstat, hind, hlaw, hholder⟩ :=
    Kallenberg.Internal.Brownian.exists_brownianMotion
  have hB₀real : IsBrownianReal B₀ P₀ :=
    (Kallenberg.Internal.Brownian.isBrownianReal_iff (B := B₀) (P := P₀)).2
      ⟨ae_of_all P₀ hB₀0, hstat, hind, hlaw, hholder⟩
  obtain ⟨Y, hYm, hYc, -, hYB⟩ :=
    Kallenberg.Internal.Brownian.exists_continuous_modification hB₀real
  have hYreal : IsBrownianReal Y P₀ :=
    { toIsPreBrownianReal := hB₀real.toIsPreBrownianReal.congr (fun t ↦ by
        filter_upwards [hYB] with ω hω
        exact (hω t).symm)
      cont := ae_of_all P₀ hYc }
  let ι := Set.Ioo (0 : ℝ) 1
  let optionMeasurableSpace : MeasurableSpace (Option ι) := ⊤
  let Ω := Ω₀ ⊕ Option ι
  let m : MeasurableSpace Ω :=
    @Sum.instMeasurableSpace Ω₀ (Option ι) m₀ optionMeasurableSpace
  let _ : MeasurableSpace Ω := m
  let P : Measure Ω := P₀.map (Sum.inl : Ω₀ → Ω)
  let B : ℝ≥0 → Ω → ℝ := fun t p ↦
    match p with
    | Sum.inl ω => Y t ω
    | Sum.inr none => 0
    | Sum.inr (some u) => if (t : ℝ) = (u : ℝ) then 1 else 0
  have hBm : ∀ t, Measurable (B t) := by
    intro t
    refine measurable_fun_sum ?_ ?_
    · exact hYm t
    · intro s _
      trivial
  have hBpre : IsPreBrownianReal B P := by
    refine ⟨fun F ↦ ?_⟩
    have hm : Measurable fun p : Ω ↦ F.restrict (fun t ↦ B t p) := by
      refine measurable_pi_iff.2 fun i ↦ ?_
      exact hBm i.1
    refine ⟨hm.aemeasurable, ?_⟩
    calc
      P.map (fun p : Ω ↦ F.restrict (fun t ↦ B t p))
          = (P₀.map (Sum.inl : Ω₀ → Ω)).map
              (fun p : Ω ↦ F.restrict (fun t ↦ B t p)) := rfl
      _ = P₀.map ((fun p : Ω ↦ F.restrict (fun t ↦ B t p)) ∘ Sum.inl) :=
            Measure.map_map hm measurable_inl
      _ = P₀.map (fun ω : Ω₀ ↦ F.restrict (fun t ↦ Y t ω)) := rfl
      _ = ProbabilityTheory.BrownianReal.projectiveFamily F :=
            (hYreal.toIsPreBrownianReal.hasLaw F).map_eq
  have hBcont : ∀ᵐ p ∂P, Continuous fun t ↦ B t p := by
    have hrange : MeasurableSet (Set.range (Sum.inl : Ω₀ → Ω)) := by
      rw [measurableSet_sum_iff]
      simp
    have hae : ∀ᵐ p ∂P, p ∈ Set.range (Sum.inl : Ω₀ → Ω) := by
      rw [ae_iff]
      change P (Set.range (Sum.inl : Ω₀ → Ω))ᶜ = 0
      rw [show P = P₀.map (Sum.inl : Ω₀ → Ω) from rfl,
        Measure.map_apply measurable_inl hrange.compl]
      have hpre : (Sum.inl : Ω₀ → Ω) ⁻¹' (Set.range (Sum.inl : Ω₀ → Ω))ᶜ = ∅ := by
        ext ω
        simp
      rw [hpre, measure_empty]
    filter_upwards [hae] with p hp
    rcases hp with ⟨ω, rfl⟩
    exact hYc ω
  have hBreal : IsBrownianReal B P :=
    { toIsPreBrownianReal := hBpre, cont := hBcont }
  let 𝓕 : Filtration ℝ≥0 m :=
    { seq := fun t ↦ MeasurableSpace.comap (fun _ : Ω ↦ ((-1 : ℝ), (1 : ℝ))) inferInstance ⊔
        ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance
      mono' := fun s t hst ↦ by
        refine sup_le_sup_left ?_ _
        refine iSup₂_le (f := fun u (_ : u ≤ s) ↦
          MeasurableSpace.comap (B u) inferInstance) fun u hu ↦ ?_
        exact le_iSup₂_of_le u (hu.trans hst) le_rfl
      le' := fun t ↦ by
        refine sup_le ?_ ?_
        · exact (measurable_const (a := ((-1 : ℝ), (1 : ℝ)))).comap_le
        · refine iSup₂_le fun s _ ↦ ?_
          exact (hBm s).comap_le }
  refine ⟨Ω, m, P, 𝓕, B, hBreal, ?_, ?_⟩
  · intro t
    rfl
  · intro hτ
    have hE : MeasurableSet[𝓕 1]
        {p : Ω | pairHittingTime B (fun _ ↦ -1) (fun _ ↦ 1) p ≤ (1 : WithTop ℝ≥0)} :=
      hτ 1
    have hE' : MeasurableSet[countableDeterminedSpace B 1]
        {p : Ω | pairHittingTime B (fun _ ↦ -1) (fun _ ↦ 1) p ≤ (1 : WithTop ℝ≥0)} :=
      (measurableSpace_le_countableDeterminedSpace (X := B) (t := 1) ((-1 : ℝ), (1 : ℝ)))
        _ hE
    obtain ⟨J, hJc, hJt, hJdet⟩ := hE'
    have hex : ∃ u : ι, Real.toNNReal (u : ℝ) ∉ J := by
      by_contra h
      have hmemJ : ∀ u : ι, Real.toNNReal (u : ℝ) ∈ J := by
        intro u
        by_contra hu
        exact h ⟨u, hu⟩
      have hJr : (((↑) : ℝ≥0 → ℝ) '' J).Countable := hJc.image _
      have hsub : (Set.Ioo (0 : ℝ) 1) ⊆ ((↑) : ℝ≥0 → ℝ) '' J := by
        intro x hx
        refine ⟨Real.toNNReal x, ?_, ?_⟩
        · exact hmemJ ⟨x, hx⟩
        · exact Real.coe_toNNReal x hx.1.le
      have hcnt : (Set.Ioo (0 : ℝ) 1).Countable := hJr.mono hsub
      rw [Cardinal.Real.Ioo_countable_iff] at hcnt
      norm_num at hcnt
    obtain ⟨u, huJ⟩ := hex
    have hu_pos : (0 : ℝ) < (u : ℝ) := u.2.1
    have hu_lt : (u : ℝ) < 1 := u.2.2
    let pnone : Ω := Sum.inr (none : Option ι)
    let pu : Ω := Sum.inr (some u)
    have hagree : ∀ s ∈ J, B s pnone = B s pu := by
      intro s hs
      have hne : (s : ℝ) ≠ (u : ℝ) := by
        intro hsu
        apply huJ
        have hs_eq : s = Real.toNNReal (u : ℝ) := by
          apply NNReal.coe_injective
          rw [Real.coe_toNNReal _ hu_pos.le]
          exact hsu
        exact hs_eq ▸ hs
      simp [B, pnone, pu, hne]
    have hp_u : pu ∈ {p : Ω | pairHittingTime B (fun _ ↦ -1) (fun _ ↦ 1) p ≤
        (1 : WithTop ℝ≥0)} := by
      simp only [Set.mem_ofPred_eq]
      have hmem : (Real.toNNReal (u : ℝ), pu) ∈
          {p : ℝ≥0 × Ω | B p.1 p.2 = (-1 : ℝ) ∨ B p.1 p.2 = (1 : ℝ)} := by
        right
        simp [B, pu, Real.coe_toNNReal _ hu_pos.le]
      have hle : pairHittingTime B (fun _ ↦ -1) (fun _ ↦ 1) pu ≤
          ((Real.toNNReal (u : ℝ) : ℝ≥0) : WithTop ℝ≥0) := by
        refine sInf_le ?_
        exact ⟨Real.toNNReal (u : ℝ), by simpa using hmem, rfl⟩
      have htol : ((Real.toNNReal (u : ℝ) : ℝ≥0) : WithTop ℝ≥0) ≤
          ((1 : ℝ≥0) : WithTop ℝ≥0) := by
        refine WithTop.coe_le_coe.mpr ?_
        simpa using (Real.toNNReal_mono hu_lt.le : Real.toNNReal (u : ℝ) ≤ Real.toNNReal 1)
      exact hle.trans htol
    have hp_none : pnone ∉ {p : Ω | pairHittingTime B (fun _ ↦ -1) (fun _ ↦ 1) p ≤
        (1 : WithTop ℝ≥0)} := by
      intro hle
      simp only [Set.mem_ofPred_eq] at hle
      have hnone : ∀ s : ℝ≥0, B s pnone = 0 := fun s ↦ by simp [B, pnone]
      have hempty : {s : ℝ≥0 | B s pnone = (-1 : ℝ) ∨ B s pnone = (1 : ℝ)} = ∅ := by
        ext s
        simp [hnone s]
      have htop : pairHittingTime B (fun _ ↦ -1) (fun _ ↦ 1) pnone = ⊤ := by
        change sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) ''
          {s : ℝ≥0 | B s pnone = (-1 : ℝ) ∨ B s pnone = (1 : ℝ)}) = ⊤
        rw [hempty, Set.image_empty, sInf_empty]
      rw [htop] at hle
      exact (WithTop.coe_lt_top (1 : ℝ≥0)).not_ge hle
    exact hp_none ((hJdet pnone pu hagree).2 hp_u)

end Kallenberg.Internal.FunctionalConvergence

