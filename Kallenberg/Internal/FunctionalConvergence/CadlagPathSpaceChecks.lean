/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Auxiliary results: checks of the space of càdlàg paths and of the uniform distance

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathSpaceChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.FunctionalConvergence

open CadlagMap

local notation "RatI" => {q : ℚ // (q : ℝ) ∈ I}

/-! ### Rational times, the locally uniform topology and the σ-field of the evaluations -/

/-- Evaluation at a time is measurable for the σ-field of the evaluations. -/
private lemma measurable_eval_cadlagMap {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (t : I) :
    Measurable fun x : CadlagMap I E => x t :=
  (measurable_pi_apply t).comp (comap_measurable (fun x : CadlagMap I E => fun s : I => x s))

/-- On `[0, 1]`, a rational point strictly to the right of `t < 1` can be found in any
right-neighbourhood of `t`. -/
private lemma exists_rat_gt_of_eventually_nhdsGT {P : I → Prop} {t : I} (ht : t < 1)
    (h : ∀ᶠ s in 𝓝[>] t, P s) :
    ∃ q : RatI, t < (⟨q.1, q.2⟩ : I) ∧ P ⟨q.1, q.2⟩ := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h
  have ht1 : (t : ℝ) < 1 := ht
  have hqlt : (t : ℝ) < min 1 ((t : ℝ) + r) := lt_min ht1 (lt_add_of_pos_right _ hr)
  obtain ⟨q, htq, hqmin⟩ := exists_rat_btwn hqlt
  have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le hqmin (min_le_left _ _)
  have hqtr : (q : ℝ) < (t : ℝ) + r := lt_of_lt_of_le hqmin (min_le_right _ _)
  have hq0 : 0 ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt t.2.1 htq)
  have hqle1 : (q : ℝ) ≤ 1 := le_of_lt hq1
  let qR : RatI := ⟨q, hq0, hqle1⟩
  let qI : I := ⟨q, hq0, hqle1⟩
  have htq' : t < qI := htq
  have hmem : qI ∈ Metric.ball t r := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr htq)]
    linarith
  have hP : P qI := hball hmem htq'
  exact ⟨qR, htq', hP⟩

/-- For `t < 1`, there is a sequence of rational points in `(t, 1]` tending to `t` from the right.
-/
private lemma exists_seq_rat_gt_tendsto {t : I} (ht : t < 1) :
    ∃ q : ℕ → RatI, (∀ n, t < (⟨(q n).1, (q n).2⟩ : I)) ∧
      Tendsto (fun n : ℕ => (⟨(q n).1, (q n).2⟩ : I)) atTop (𝓝 t) := by
  have ht1 : (t : ℝ) < 1 := ht
  have hchoose : ∀ n : ℕ, ∃ q : RatI, t < (⟨q.1, q.2⟩ : I) ∧
      ((⟨q.1, q.2⟩ : I) : ℝ) < min 1 ((t : ℝ) + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : (t : ℝ) < min 1 ((t : ℝ) + 1 / ((n : ℝ) + 1)) :=
      lt_min ht1 (lt_add_of_pos_right _ hpos)
    obtain ⟨r, htr, hr⟩ := exists_rat_btwn hlt
    have hr0 : 0 ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt t.2.1 htr)
    have hr1 : (r : ℝ) ≤ 1 := le_of_lt (lt_of_lt_of_le hr (min_le_left _ _))
    exact ⟨⟨r, hr0, hr1⟩, htr, hr⟩
  choose q hqgt hqlt using hchoose
  refine ⟨q, hqgt, ?_⟩
  rw [tendsto_subtype_rng]
  have h1 : Tendsto (fun n : ℕ => (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((t : ℝ) + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  have h1' : Tendsto (fun n : ℕ => (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa using h1
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
  have hmin : Tendsto (fun n : ℕ => min 1 ((t : ℝ) + 1 / ((n : ℝ) + 1))) atTop (𝓝 (min 1 (t : ℝ))) :=
    hc.min h1'
  have hupper : Tendsto (fun n : ℕ => min 1 ((t : ℝ) + 1 / ((n : ℝ) + 1))) atTop (𝓝 (t : ℝ)) := by
    simpa [min_eq_right ht1.le] using hmin
  have hlow : Tendsto (fun n : ℕ => (t : ℝ)) atTop (𝓝 (t : ℝ)) := tendsto_const_nhds
  have hmid : Tendsto (fun n : ℕ => ((⟨(q n).1, (q n).2⟩ : I) : ℝ)) atTop (𝓝 (t : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupper
      (fun n => le_of_lt (hqgt n)) (fun n => (hqlt n).le)
  exact hmid

/-- The topology of uniform convergence on compact subsets of `[0, 1]` agrees with the topology
of the uniform distance: a neighbourhood basis of a path `x` is given by the sup-metric balls. -/
private lemma hasBasis_nhds_locallyUniformTopology {E : Type*} [PseudoMetricSpace E] (x : CadlagMap I E) :
    (@nhds _ (CadlagMap.locallyUniformTopology I E) x).HasBasis (fun δ : ℝ => 0 < δ) fun δ =>
      {y : CadlagMap I E | ∀ t : I, dist (y t) (x t) < δ} := by
  classical
  let 𝔖 : Set (Set I) := {K : Set I | IsCompact K}
  let φ : CadlagMap I E → UniformOnFun I E 𝔖 := fun y => UniformOnFun.ofFun 𝔖 y
  have hne : 𝔖.Nonempty := ⟨Set.univ, isCompact_univ⟩
  have hdir : DirectedOn (· ⊆ ·) 𝔖 := fun s hs t ht => ⟨s ∪ t, hs.union ht, Set.subset_union_left, Set.subset_union_right⟩
  have hb := UniformOnFun.hasBasis_nhds_of_basis I E 𝔖 (φ x) hne hdir Metric.uniformity_basis_dist
  have hb' : (@nhds _ (UniformOnFun.topologicalSpace I E 𝔖) (φ x)).HasBasis
      (fun p : Set I × ℝ => p.1 ∈ 𝔖 ∧ 0 < p.2) fun p =>
        {g : UniformOnFun I E 𝔖 | ∀ t ∈ p.1, dist (g t) (x t) < p.2} := by
    convert hb using 2
    ext g
    simp only [Set.mem_ofPred_eq, UniformOnFun.gen, φ, UniformOnFun.toFun_ofFun]
    rfl
  have hb'' : (@nhds _ (UniformOnFun.topologicalSpace I E 𝔖) (φ x)).HasBasis
      (fun δ : ℝ => 0 < δ) fun δ =>
        {g : UniformOnFun I E 𝔖 | ∀ t : I, dist (g t) (x t) < δ} := by
    refine hb'.to_hasBasis ?_ ?_
    · rintro ⟨S, δ⟩ ⟨hS, hδ⟩
      refine ⟨δ, hδ, ?_⟩
      intro g hg t ht
      exact hg t
    · intro δ hδ
      refine ⟨(Set.univ, δ), ⟨isCompact_univ, hδ⟩, ?_⟩
      intro g hg t
      exact hg t (Set.mem_univ t)
  rw [CadlagMap.locallyUniformTopology, nhds_induced]
  refine (hb''.comap φ).to_hasBasis ?_ ?_
  · intro δ hδ
    refine ⟨δ, hδ, ?_⟩
    intro y hy t
    have hy' : dist (φ y t) (x t) < δ := hy t
    simpa [φ] using hy'
  · intro δ hδ
    refine ⟨δ, hδ, ?_⟩
    intro y hy t
    have hy' : dist (y t) (x t) < δ := hy t
    simpa [φ] using hy'

/-- The σ-field of the evaluations on `CadlagMap I E` is generated by the evaluations at rational
points. -/
private lemma measurableSpace_cadlagMap_eq_comap_rat {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E] :
    (inferInstance : MeasurableSpace (CadlagMap I E)) =
      MeasurableSpace.comap (fun x : CadlagMap I E => fun q : RatI => x ⟨q.1, q.2⟩)
        (inferInstance : MeasurableSpace (RatI → E)) := by
  let r : CadlagMap I E → (RatI → E) := fun x q => x ⟨q.1, q.2⟩
  let e : CadlagMap I E → (I → E) := fun x t => x t
  have hle1 : MeasurableSpace.comap e (inferInstance : MeasurableSpace (I → E)) ≤
      MeasurableSpace.comap r (inferInstance : MeasurableSpace (RatI → E)) := by
    rw [← measurable_iff_comap_le]
    refine (@measurable_pi_iff (CadlagMap I E) I (fun _ => E)
      (MeasurableSpace.comap r (inferInstance : MeasurableSpace (RatI → E)))
      (fun _ => (inferInstance : MeasurableSpace E)) e).2 ?_
    intro t
    by_cases ht : t = 1
    · subst ht
      have hqR : ((1 : ℚ) : ℝ) ∈ I := by simp
      have hq' : (⟨((1 : ℚ) : ℝ), hqR⟩ : I) = (1 : I) := by ext; norm_num
      have heval : Measurable[MeasurableSpace.comap r (inferInstance : MeasurableSpace (RatI → E))]
          (fun x : CadlagMap I E => r x ⟨(1 : ℚ), hqR⟩) :=
        (measurable_pi_apply (⟨(1 : ℚ), hqR⟩ : RatI)).comp (comap_measurable r)
      simpa [r, e, hq'] using heval
    · have htlt : t < 1 := lt_of_le_of_ne t.2.2 ht
      obtain ⟨q, hqgt, hqtend⟩ := exists_seq_rat_gt_tendsto htlt
      have hf (n : ℕ) : Measurable[MeasurableSpace.comap r (inferInstance : MeasurableSpace (RatI → E))]
          (fun x : CadlagMap I E => x (⟨(q n).1, (q n).2⟩ : I)) := by
        have heval : Measurable[MeasurableSpace.comap r (inferInstance : MeasurableSpace (RatI → E))]
            (fun x : CadlagMap I E => r x (q n)) :=
          (measurable_pi_apply (q n)).comp (comap_measurable r)
        simpa [r] using heval
      have hlim : Tendsto (fun n : ℕ => fun x : CadlagMap I E => x (⟨(q n).1, (q n).2⟩ : I))
          atTop (𝓝 (fun x : CadlagMap I E => e x t)) := by
        rw [tendsto_pi_nhds]
        intro x
        have hx : Tendsto (fun s : I => x s) (𝓝[>] t) (𝓝 (x t)) := x.isCadlag.isRightContinuous t
        have hqwithin : Tendsto (fun n : ℕ => (⟨(q n).1, (q n).2⟩ : I)) atTop (𝓝[>] t) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqtend
            (Eventually.of_forall hqgt)
        exact hx.comp hqwithin
      let _ : MeasurableSpace (CadlagMap I E) :=
        MeasurableSpace.comap r (inferInstance : MeasurableSpace (RatI → E))
      exact measurable_of_tendsto_metrizable hf hlim
  have hle2 : MeasurableSpace.comap r (inferInstance : MeasurableSpace (RatI → E)) ≤
      MeasurableSpace.comap e (inferInstance : MeasurableSpace (I → E)) := by
    rw [← measurable_iff_comap_le]
    refine (@measurable_pi_iff (CadlagMap I E) RatI (fun _ => E)
      (MeasurableSpace.comap e (inferInstance : MeasurableSpace (I → E)))
      (fun _ => (inferInstance : MeasurableSpace E)) r).2 ?_
    intro q
    simpa [r, e] using measurable_eval_cadlagMap (E := E) (⟨q.1, q.2⟩ : I)
  have heq : (inferInstance : MeasurableSpace (CadlagMap I E)) =
      MeasurableSpace.comap e (inferInstance : MeasurableSpace (I → E)) := rfl
  rw [heq]
  exact le_antisymm hle1 hle2

/-- A countable product of countably generated measurable spaces is countably generated. -/
private lemma countablyGenerated_pi_of_countable {D E : Type*} [Countable D] [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] :
    MeasurableSpace.CountablyGenerated (D → E) := by
  classical
  obtain ⟨b, hbc, hbgen⟩ := (inferInstance : MeasurableSpace.CountablyGenerated E).isCountablyGenerated
  let C : Set (Set (D → E)) :=
    {B | ∃ (d : D) (s : Set E), s ∈ b ∧ (fun f : D → E => f d) ⁻¹' s = B}
  have hCcount : C.Countable := by
    have hCeq : C = ⋃ d : D, (fun s : Set E => (fun f : D → E => f d) ⁻¹' s) '' b := by
      ext B
      simp only [C, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    rw [hCeq]
    exact Set.countable_iUnion fun d => hbc.image _
  refine ⟨⟨C, hCcount, ?_⟩⟩
  apply le_antisymm
  · rw [MeasurableSpace.pi]
    refine iSup_le fun d => ?_
    rw [hbgen, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨d, s, hs, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro B ⟨d, s, hs, rfl⟩
    have hsE : MeasurableSet s := by
      rw [hbgen]
      exact MeasurableSpace.measurableSet_generateFrom hs
    exact (measurable_pi_apply d) hsE

/-- The σ-field of the evaluations on `CadlagMap I E` is countably generated. -/
private lemma countablyGenerated_cadlagMap {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]
    [MeasurableSpace.CountablyGenerated E] :
    MeasurableSpace.CountablyGenerated (CadlagMap I E) := by
  have hcgPi : MeasurableSpace.CountablyGenerated (RatI → E) :=
    countablyGenerated_pi_of_countable
  show @MeasurableSpace.CountablyGenerated (CadlagMap I E)
    (inferInstance : MeasurableSpace (CadlagMap I E))
  rw [measurableSpace_cadlagMap_eq_comap_rat]
  exact MeasurableSpace.CountablyGenerated.comap
    (fun x : CadlagMap I E => fun q : RatI => x ⟨q.1, q.2⟩)

/-- The finite-dimensional laws determine the law on a product space. -/
private lemma identDistrib_path_finset {T E Ω Ω' : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsFiniteMeasure P'] {X : T → Ω → E} {Y : T → Ω' → E}
    (hX : AEMeasurable (fun ω (t : T) => X t ω) P)
    (hY : AEMeasurable (fun ω (t : T) => Y t ω) P')
    (h : ∀ J : Finset T,
      IdentDistrib (fun ω => J.restrict (X · ω)) (fun ω => J.restrict (Y · ω)) P P') :
    IdentDistrib (fun ω (t : T) => X t ω) (fun ω (t : T) => Y t ω) P P' := by
  refine ⟨hX, hY, ?_⟩
  have hX' := isProjectiveLimit_map hX
  simp_rw [fun J ↦ (h J).map_eq] at hX'
  exact hX'.unique (isProjectiveLimit_map hY)

/-- A real càdlàg path on `[0, 1]` has bounded range. -/
theorem isBounded_range_cadlagMap (x : CadlagMap I ℝ) : Bornology.IsBounded (Set.range x) := by
  have h := isBounded_image_of_isCadlag_of_isCompact (f := fun t : I => x t) x.isCadlag isCompact_univ
  rwa [Set.image_univ] at h

/-- A real càdlàg path on `[0, 1]` has bounded range. -/
private lemma bddAbove_abs_range_cadlagMap (x : CadlagMap I ℝ) :
    BddAbove (Set.range fun t : I => |x t|) := by
  have hb := isBounded_range_cadlagMap x
  rw [isBounded_iff_forall_norm_le] at hb
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, ?_⟩
  rintro y ⟨t, rfl⟩
  simpa [Real.norm_eq_abs] using hC (x t) ⟨t, rfl⟩

/-- For a real càdlàg path on `[0, 1]`, the supremum of `|x t|` is the supremum over rational
times. -/
private lemma iSup_abs_cadlagMap_eq_iSup_rat (x : CadlagMap I ℝ) :
    (⨆ t : I, |x t|) = ⨆ q : RatI, |x ⟨q.1, q.2⟩| := by
  have : Nonempty RatI := ⟨⟨0, by simp⟩⟩
  have hx_bdd : BddAbove (Set.range fun t : I => |x t|) := bddAbove_abs_range_cadlagMap x
  have hrat_bdd : BddAbove (Set.range fun q : RatI => |x ⟨q.1, q.2⟩|) := by
    refine ⟨Classical.choose (isBounded_iff_forall_norm_le.1 (isBounded_range_cadlagMap x)), ?_⟩
    rintro y ⟨q, rfl⟩
    have hC := Classical.choose_spec (isBounded_iff_forall_norm_le.1 (isBounded_range_cadlagMap x))
    simpa [Real.norm_eq_abs] using hC (x ⟨q.1, q.2⟩) ⟨⟨q.1, q.2⟩, rfl⟩
  apply le_antisymm
  · refine ciSup_le fun t => ?_
    by_cases ht : t = 1
    · subst ht
      have h1 : (⟨((1 : ℚ) : ℝ), by simp⟩ : I) = (1 : I) := by ext; norm_num
      have := le_ciSup hrat_bdd ⟨(1 : ℚ), by simp⟩
      simpa [h1] using this
    · have htlt : t < 1 := lt_of_le_of_ne t.2.2 ht
      refine le_of_forall_lt fun c hc => ?_
      have hcont : Tendsto (fun s : I => |x s|) (𝓝[>] t) (𝓝 |x t|) :=
        (continuous_abs.tendsto (x t)).comp (x.isCadlag.isRightContinuous t)
      have h_event : ∀ᶠ s in 𝓝[>] t, c < |x s| :=
        hcont.eventually (isOpen_Ioi.mem_nhds hc)
      obtain ⟨q, -, hqP⟩ := exists_rat_gt_of_eventually_nhdsGT htlt h_event
      exact hqP.trans_le (le_ciSup hrat_bdd q)
  · refine ciSup_le fun q : RatI => ?_
    exact le_ciSup hx_bdd ⟨q.1, q.2⟩

/-! ### Public lemmas -/

/-- The check of the σ-field on `CadlagMap T E` ([kallenberg2021], before Theorem 22.9). -/
theorem measurable_cadlagMap_iff {T E Z : Type*} [TopologicalSpace T] [Preorder T] [TopologicalSpace E] [MeasurableSpace E]
    [MeasurableSpace Z] {g : Z → CadlagMap T E} : Measurable g ↔ ∀ t, Measurable fun z ↦ g z t := by
  rw [measurable_comap_iff, measurable_pi_iff]
  rfl

/-- Check of `CadlagMap.locallyUniformTopology` on `[0, 1]`: continuity at a path `x` is
continuity for the uniform distance ([kallenberg2021], before Theorem 22.9). -/
theorem continuousAt_locallyUniformTopology_iff {E : Type*} [PseudoMetricSpace E] {f : CadlagMap I E → ℝ} {x : CadlagMap I E} :
    @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I E) _ f x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : CadlagMap I E, (∀ t, dist (y t) (x t) < δ) → |f y - f x| < ε := by
  have hb := hasBasis_nhds_locallyUniformTopology (E := E) x
  change Tendsto f (@nhds _ (CadlagMap.locallyUniformTopology I E) x) (𝓝 (f x)) ↔ _
  rw [Metric.tendsto_nhds]
  simp only [Filter.eventually_iff, hb.mem_iff]
  refine forall₂_congr fun ε hε => ?_
  constructor
  · rintro ⟨δ, hδ, hsub⟩
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hdist : dist (f y) (f x) < ε := hsub hy
    simpa [Real.dist_eq] using hdist
  · rintro ⟨δ, hδ, hsub⟩
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hdist : dist (f y) (f x) < ε := by
      simpa [Real.dist_eq] using hsub y hy
    exact hdist

/-- Check of `CadlagMap.locallyUniformTopology` on `ℝ≥0`: convergence is uniform convergence on
compact sets ([kallenberg2021], before Theorem 23.9). -/
theorem tendsto_locallyUniformTopology_iff {ι E : Type*} [UniformSpace E] {l : Filter ι} {x : ι → CadlagMap ℝ≥0 E}
    {y : CadlagMap ℝ≥0 E} :
    Tendsto x l (@nhds _ (CadlagMap.locallyUniformTopology ℝ≥0 E) y) ↔
      ∀ K : Set ℝ≥0, IsCompact K → TendstoUniformlyOn (fun i t ↦ x i t) y l K := by
  rw [CadlagMap.locallyUniformTopology, nhds_induced, tendsto_comap_iff]
  constructor
  · intro h K hK
    exact (UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 h) K hK
  · intro h
    exact UniformOnFun.tendsto_iff_tendstoUniformlyOn.2 h

/-- The reduction of the uniform distance to the countable set of rational times: for two
càdlàg paths on `[0, 1]`, the supremum of `edist` over `[0, 1]` is the supremum over rational
times. -/
theorem iSup_edist_cadlagMap_eq_iSup_rat {E : Type*} [PseudoMetricSpace E] (x y : CadlagMap I E) :
    (⨆ t : I, edist (x t) (y t)) = ⨆ q : RatI, edist (x ⟨q.1, q.2⟩) (y ⟨q.1, q.2⟩) := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    by_cases ht : t = 1
    · subst ht
      refine (le_iSup (fun q : RatI => edist (x ⟨q.1, q.2⟩) (y ⟨q.1, q.2⟩)) ⟨(1 : ℚ), by simp⟩).trans' ?_
      have hq : (⟨((1 : ℚ) : ℝ), by simp⟩ : I) = (1 : I) := by ext; norm_num
      simp
    · have htlt : t < 1 := lt_of_le_of_ne t.2.2 ht
      refine le_of_forall_lt fun c hc => ?_
      have hx : Tendsto (fun s : I => x s) (𝓝[>] t) (𝓝 (x t)) := x.isCadlag.isRightContinuous t
      have hy : Tendsto (fun s : I => y s) (𝓝[>] t) (𝓝 (y t)) := y.isCadlag.isRightContinuous t
      have hed : Tendsto (fun s : I => edist (x s) (y s)) (𝓝[>] t) (𝓝 (edist (x t) (y t))) :=
        (continuous_edist.tendsto (x t, y t)).comp (hx.prodMk_nhds hy)
      have h_event : ∀ᶠ s in 𝓝[>] t, c < edist (x s) (y s) :=
        hed.eventually (isOpen_Ioi.mem_nhds hc)
      obtain ⟨q, -, hqP⟩ := exists_rat_gt_of_eventually_nhdsGT htlt h_event
      exact hqP.trans_le (le_iSup (fun q : RatI => edist (x ⟨q.1, q.2⟩) (y ⟨q.1, q.2⟩)) q)
  · refine iSup_le fun q : RatI => ?_
    exact le_iSup (fun t : I => edist (x t) (y t)) (⟨q.1, q.2⟩ : I)

/-- Continuity at a path for the uniform topology, in terms of the uniform `edist` between paths. -/
theorem continuousAt_iff_iSup_edist {E : Type*} [PseudoMetricSpace E] {f : CadlagMap I E → ℝ} {x : CadlagMap I E} :
    @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I E) _ f x ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : CadlagMap I E, (⨆ t, edist (y t) (x t)) < δ → |f y - f x| < ε := by
  rw [continuousAt_locallyUniformTopology_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hδh⟩ := h ε hε
    refine ⟨ENNReal.ofReal (δ / 2), ENNReal.ofReal_pos.mpr (half_pos hδ), fun y hy => ?_⟩
    refine hδh y fun t => ?_
    have hlt : edist (y t) (x t) < ENNReal.ofReal (δ / 2) :=
      lt_of_le_of_lt (le_iSup (fun t : I => edist (y t) (x t)) t) hy
    rw [edist_dist] at hlt
    have := (ENNReal.ofReal_lt_ofReal_iff (half_pos hδ)).1 hlt
    linarith
  · intro h ε hε
    obtain ⟨δ, hδ, hδh⟩ := h ε hε
    have hrex : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < δ := by
      by_cases htop : δ = ∞
      · exact ⟨1, by norm_num, by simp [htop]⟩
      · have hpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
        refine ⟨δ.toReal / 2, half_pos hpos, ?_⟩
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop]
        linarith [half_lt_self hpos]
    obtain ⟨r, hr, hrδ⟩ := hrex
    refine ⟨r, hr, fun y hy => hδh y ?_⟩
    have hsup : (⨆ t : I, edist (y t) (x t)) ≤ ENNReal.ofReal r := by
      refine iSup_le fun t => ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (le_of_lt (hy t))
    exact lt_of_le_of_lt hsup hrδ

/-- Sequential form of continuity at a path for the uniform topology. -/
theorem continuousAt_iff_tendsto_iSup_edist {E : Type*} [PseudoMetricSpace E] {f : CadlagMap I E → ℝ} {x : CadlagMap I E} :
    @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I E) _ f x ↔
      ∀ y : ℕ → CadlagMap I E,
        Tendsto (fun n => ⨆ t, edist (y n t) (x t)) atTop (𝓝 0) →
          Tendsto (fun n => f (y n)) atTop (𝓝 (f x)) := by
  constructor
  · intro hf y hy
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδh⟩ := (continuousAt_iff_iSup_edist.1 hf) ε hε
    have hev : ∀ᶠ n in atTop, (⨆ t, edist (y n t) (x t)) < δ :=
      hy.eventually (isOpen_Iio.mem_nhds hδ)
    filter_upwards [hev] with n hn
    have := hδh (y n) hn
    simpa [Real.dist_eq] using this
  · intro hseq
    rw [continuousAt_locallyUniformTopology_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    have hchoose : ∀ n : ℕ, ∃ y : CadlagMap I E,
        (∀ t, dist (y t) (x t) < 1 / ((n : ℝ) + 1)) ∧ ε ≤ |f y - f x| := by
      intro n
      have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hbad (1 / ((n : ℝ) + 1)) hδ
    choose y hy hle using hchoose
    have hy0 : Tendsto (fun n : ℕ => ⨆ t, edist (y n t) (x t)) atTop (𝓝 0) := by
      have hcont : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hupper : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h' : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop
            (𝓝 (ENNReal.ofReal 0)) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcont
        simpa using h'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
      · intro n
        exact bot_le
      · intro n
        refine iSup_le fun t => ?_
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (le_of_lt (hy n t))
    have hconv := hseq y hy0
    rw [Metric.tendsto_nhds] at hconv
    obtain ⟨n, hn⟩ := (hconv ε hε).exists
    have hcontra : ε ≤ |f (y n) - f x| := hle n
    rw [Real.dist_eq] at hn
    linarith

/-- A forward form of the sequential criterion for continuity at a path. -/
theorem tendsto_of_continuousAt_of_tendsto_iSup_edist {E : Type*} [PseudoMetricSpace E]
    {f : CadlagMap I E → ℝ} {x : CadlagMap I E}
    (hf : @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I E) _ f x)
    {y : ℕ → CadlagMap I E}
    (hy : Tendsto (fun n => ⨆ t, edist (y n t) (x t)) atTop (𝓝 0)) :
    Tendsto (fun n => f (y n)) atTop (𝓝 (f x)) :=
  (continuousAt_iff_tendsto_iSup_edist.mp hf) y hy

/-- [kallenberg2021], before Theorem 22.9: the uniform distance is measurable for the
evaluations, and so are the open balls. -/
theorem measurable_iSup_edist_and_measurableSet_iSup_edist_lt {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] :
    (Measurable fun p : CadlagMap I E × CadlagMap I E ↦ ⨆ t, edist (p.1 t) (p.2 t)) ∧
      ∀ (x : CadlagMap I E) (r : ℝ≥0∞), MeasurableSet {y : CadlagMap I E | ⨆ t, edist (x t) (y t) < r} := by
  have h1 : Measurable fun p : CadlagMap I E × CadlagMap I E ↦ ⨆ t, edist (p.1 t) (p.2 t) := by
    have hEq : (fun p : CadlagMap I E × CadlagMap I E ↦ ⨆ t, edist (p.1 t) (p.2 t)) =
        fun p : CadlagMap I E × CadlagMap I E ↦ ⨆ q : RatI, edist (p.1 ⟨q.1, q.2⟩) (p.2 ⟨q.1, q.2⟩) := by
      funext p
      exact iSup_edist_cadlagMap_eq_iSup_rat p.1 p.2
    rw [hEq]
    refine Measurable.iSup fun q : RatI => ?_
    exact Measurable.edist ((measurable_eval_cadlagMap ⟨q.1, q.2⟩).comp measurable_fst)
      ((measurable_eval_cadlagMap ⟨q.1, q.2⟩).comp measurable_snd)
  refine ⟨h1, fun x r => ?_⟩
  have hx : Measurable fun y : CadlagMap I E => ⨆ t, edist (x t) (y t) :=
    h1.comp (measurable_prodMk_left (x := x))
  exact hx measurableSet_Iio

/-- [kallenberg2021], after Lemma 22.10: the value at time `1` and the uniform norm are measurable
and continuous functionals, to which Theorem 22.9 applies. -/
theorem measurable_and_continuous_eval_one_and_iSup_abs :
    ((Measurable fun x : CadlagMap I ℝ ↦ x 1) ∧
      Continuous[CadlagMap.locallyUniformTopology I ℝ, inferInstance] fun x : CadlagMap I ℝ ↦ x 1) ∧
      (Measurable fun x : CadlagMap I ℝ ↦ ⨆ t, |x t|) ∧
        Continuous[CadlagMap.locallyUniformTopology I ℝ, inferInstance] fun x : CadlagMap I ℝ ↦ ⨆ t, |x t| := by
  have hmeas_eval : Measurable fun x : CadlagMap I ℝ ↦ x 1 := measurable_eval_cadlagMap 1
  have hcont_eval : Continuous[CadlagMap.locallyUniformTopology I ℝ, inferInstance] fun x : CadlagMap I ℝ ↦ x 1 := by
    rw [@continuous_iff_continuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _]
    intro x
    rw [continuousAt_locallyUniformTopology_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    have h1 : dist (y 1) (x 1) < ε := hy 1
    simpa [Real.dist_eq] using h1
  have hmeas_abs : Measurable fun x : CadlagMap I ℝ ↦ ⨆ t, |x t| := by
    have hEq : (fun x : CadlagMap I ℝ ↦ ⨆ t, |x t|) =
        fun x : CadlagMap I ℝ ↦ ⨆ q : RatI, |x ⟨q.1, q.2⟩| := by
      funext x
      exact iSup_abs_cadlagMap_eq_iSup_rat x
    rw [hEq]
    refine Measurable.iSup fun q : RatI => ?_
    exact continuous_abs.measurable.comp (measurable_eval_cadlagMap ⟨q.1, q.2⟩)
  have hcont_abs : Continuous[CadlagMap.locallyUniformTopology I ℝ, inferInstance] fun x : CadlagMap I ℝ ↦ ⨆ t, |x t| := by
    rw [@continuous_iff_continuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _]
    intro x
    rw [continuousAt_locallyUniformTopology_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun y hy => ?_⟩
    have hx_bdd : BddAbove (Set.range fun t : I => |x t|) := bddAbove_abs_range_cadlagMap x
    have hy_bdd : BddAbove (Set.range fun t : I => |y t|) := bddAbove_abs_range_cadlagMap y
    have hle1 : (⨆ t : I, |y t|) ≤ (⨆ t : I, |x t|) + ε / 2 := by
      refine ciSup_le fun t => ?_
      have hlt : |y t - x t| < ε / 2 := by
        have := hy t
        simpa [Real.dist_eq] using this
      have hxt : |x t| ≤ ⨆ s : I, |x s| := le_ciSup hx_bdd t
      calc |y t| = |(y t - x t) + x t| := by rw [sub_add_cancel]
        _ ≤ |y t - x t| + |x t| := abs_add_le _ _
        _ ≤ ε / 2 + |x t| := by linarith
        _ ≤ ε / 2 + (⨆ s : I, |x s|) := by linarith
        _ = (⨆ s : I, |x s|) + ε / 2 := by ring
    have hle2 : (⨆ t : I, |x t|) ≤ (⨆ t : I, |y t|) + ε / 2 := by
      refine ciSup_le fun t => ?_
      have hlt : |x t - y t| < ε / 2 := by
        rw [abs_sub_comm]
        simpa [Real.dist_eq] using hy t
      have hyt : |y t| ≤ ⨆ s : I, |y s| := le_ciSup hy_bdd t
      calc |x t| = |(x t - y t) + y t| := by rw [sub_add_cancel]
        _ ≤ |x t - y t| + |y t| := abs_add_le _ _
        _ ≤ ε / 2 + |y t| := by linarith
        _ ≤ ε / 2 + (⨆ s : I, |y s|) := by linarith
        _ = (⨆ s : I, |y s|) + ε / 2 := by ring
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  exact ⟨⟨hmeas_eval, hcont_eval⟩, hmeas_abs, hcont_abs⟩

/-- Two random elements of `CadlagMap I E`, almost everywhere measurable, whose
finite-dimensional laws agree, have the same law. -/
theorem identDistrib_cadlagMap {E Ω Ω' : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsFiniteMeasure P'] {X : Ω → CadlagMap I E} {Y : Ω' → CadlagMap I E}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P')
    (h : ∀ J : Finset I,
      IdentDistrib (fun ω (t : J) => X ω t) (fun ω (t : J) => Y ω t) P P') :
    IdentDistrib X Y P P' := by
  let e : CadlagMap I E → (I → E) := fun x t => x t
  have hXe : Measurable e :=
    comap_measurable (fun x : CadlagMap I E => fun t : I => x t)
  have hX' : AEMeasurable (fun ω (t : I) => X ω t) P :=
    hXe.comp_aemeasurable hX
  have hY' : AEMeasurable (fun ω (t : I) => Y ω t) P' :=
    hXe.comp_aemeasurable hY
  have h' : ∀ J : Finset I,
      IdentDistrib (fun ω => J.restrict (fun t : I => X ω t))
        (fun ω => J.restrict (fun t : I => Y ω t)) P P' := by
    intro J
    have hfunX : (fun ω => J.restrict (fun t : I => X ω t)) =
        fun ω (t : J) => X ω t := rfl
    have hfunY : (fun ω => J.restrict (fun t : I => Y ω t)) =
        fun ω (t : J) => Y ω t := rfl
    rw [hfunX, hfunY]
    exact h J
  have hprod : IdentDistrib (fun ω (t : I) => X ω t) (fun ω (t : I) => Y ω t) P P' :=
    identDistrib_path_finset hX' hY' h'
  refine ⟨hX, hY, ?_⟩
  apply Measure.ext
  intro s hs
  obtain ⟨t, ht, rfl⟩ :=
    (MeasurableSpace.measurableSet_comap (f := e)
      (m := (inferInstance : MeasurableSpace (I → E))) (s := s)).1 hs
  have hs' : MeasurableSet (e ⁻¹' t) :=
    MeasurableSet.preimage ht (comap_measurable e)
  rw [Measure.map_apply_of_aemeasurable hX hs', Measure.map_apply_of_aemeasurable hY hs']
  have h1 := Measure.map_apply_of_aemeasurable hprod.aemeasurable_fst ht
  have h2 := Measure.map_apply_of_aemeasurable hprod.aemeasurable_snd ht
  have hXY := congrArg (fun μ : Measure (I → E) => μ t) hprod.map_eq
  rw [h1, h2] at hXY
  simpa [Function.comp_def, e, Set.preimage_preimage] using hXY

/-- Almost everywhere measurability of a random element of `CadlagMap I E` is equivalent to
almost everywhere measurability of all its coordinates. -/
theorem aemeasurable_cadlagMap_iff {E Ω : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → CadlagMap I E} :
    AEMeasurable X μ ↔ ∀ t : I, AEMeasurable (fun ω => X ω t) μ := by
  constructor
  · intro hX t
    exact (measurable_eval_cadlagMap (E := E) t).comp_aemeasurable hX
  · intro h
    have hcg : MeasurableSpace.CountablyGenerated (CadlagMap I E) := countablyGenerated_cadlagMap
    refine MeasureTheory.NullMeasurable.aemeasurable ?_
    show EventuallyMeasurable mΩ (ae μ) X
    let e : CadlagMap I E → (I → E) := fun x t => x t
    change @Measurable Ω (CadlagMap I E) (eventuallyMeasurableSpace mΩ (ae μ))
      (MeasurableSpace.comap e (inferInstance : MeasurableSpace (I → E))) X
    refine (measurable_comap_iff (f := X) (g := e)
      (mα := eventuallyMeasurableSpace mΩ (ae μ))
      (mγ := (inferInstance : MeasurableSpace (I → E)))).2 ?_
    refine (@measurable_pi_iff Ω I (fun _ => E) (eventuallyMeasurableSpace mΩ (ae μ))
      (fun _ => (inferInstance : MeasurableSpace E)) (fun ω t => X ω t)).2 fun t => ?_
    exact (h t).nullMeasurable

end Kallenberg.Internal.FunctionalConvergence
