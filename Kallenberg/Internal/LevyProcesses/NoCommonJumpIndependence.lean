/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Kallenberg.PointProcesses.MarkedPoisson
public import Kallenberg.PointProcesses.IndependentIncrements
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonBoundedness
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Probability.Independence.BoundedContinuousFunction
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Process.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Independence of processes without common jumps

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`.

Let `(X, Y)` have independent increments, where `Y` is of pure jump type and never jumps together
with `X`. The increments of `X` and `Y` over an interval are compared on the partitions of the
interval into equal parts: the characteristic function of the pair differs from the product of the
characteristic functions by at most the mean of a sum over the jumps of `Y`, and this sum tends to
`0` by dominated convergence. The number of the jumps of `Y` in a bounded interval is integrable,
since the jump times of `Y` form an extended Poisson process. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### Jumps of a path of pure jump type -/

section PureJumpPaths

variable {E : Type*} [NormedAddCommGroup E] {y : ℝ≥0 → E}

private lemma pathJump_eq_zero_of_forall_Ioo {b c : ℝ≥0} {l : E} (h : ∀ r ∈ Set.Ioo b c, y r = l) {s : ℝ≥0}
    (hs : s ∈ Set.Ioo b c) : pathJump y s = 0 := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨b, hs.1⟩
  have h1 : Tendsto y (𝓝[<] s) (𝓝 l) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs.1] with r hr
    exact (h r ⟨hr.1, hr.2.trans hs.2⟩).symm
  rw [pathJump, leftLim_eq_of_tendsto h1, h s hs, sub_self]

private lemma eventually_pathJump_eq_zero (hy : IsPureJumpPath y) (a : ℝ≥0) : ∀ᶠ s in 𝓝[≠] a, pathJump y s = 0 := by
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    obtain ⟨l, hl⟩ := hy.eventually_left a
    obtain ⟨b, hb, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (pos_iff_ne_zero.2 ha)).1 hl
    filter_upwards [Ioo_mem_nhdsLT hb] with s hs
    exact pathJump_eq_zero_of_forall_Ioo (fun r hr ↦ hsub hr) hs
  · obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hy.eventually_right a)
    filter_upwards [Ioo_mem_nhdsGT hb] with s hs
    exact pathJump_eq_zero_of_forall_Ioo (fun r hr ↦ hsub hr) hs

/-- A path of pure jump type has finitely many jumps in bounded time. -/
theorem finite_setOf_pathJump_ne_zero_of_isPureJumpPath (hy : IsPureJumpPath y) (t : ℝ≥0) :
    {s : ℝ≥0 | s ≤ t ∧ pathJump y s ≠ 0}.Finite := by
  by_contra hfin
  obtain ⟨a, -, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact (K := Set.Icc 0 t) hfin isCompact_Icc
    fun s hs ↦ ⟨bot_le, hs.1⟩
  rw [accPt_iff_frequently_nhdsNE] at ha
  obtain ⟨s, hs, hs'⟩ := (ha.and_eventually (eventually_pathJump_eq_zero hy a)).exists
  exact hs.2 hs'

/-- A path of pure jump type without jumps in `(a, b]` has the same value at `a` and `b`. -/
theorem eq_of_forall_pathJump_eq_zero_of_isPureJumpPath (hy : IsPureJumpPath y) {a b : ℝ≥0} (hab : a ≤ b)
    (h : ∀ s ∈ Set.Ioc a b, pathJump y s = 0) : y b = y a := by
  have hloc : IsLocallyConstant fun r : Set.Icc a b ↦ y r := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨r, hr⟩
    refine (eventually_nhds_subtype_iff (Set.Icc a b) ⟨r, hr⟩ fun s ↦ y s = y r).2 ?_
    have hright : ∀ᶠ s in 𝓝[≥] r, y s = y r := by
      rw [← Set.Ioi_insert, nhdsWithin_insert, eventually_sup]
      exact ⟨by simp, hy.eventually_right r⟩
    rcases hr.1.eq_or_lt with har | har
    · subst har
      exact nhdsWithin_mono _ (fun s hs ↦ hs.1) hright
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      rw [← nhdsLT_sup_nhdsGE, eventually_sup]
      refine ⟨?_, hright⟩
      obtain ⟨l, hl⟩ := hy.eventually_left r
      have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, har⟩
      have h1 : Function.leftLim y r = l :=
        leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (hl.mono fun _ h ↦ h.symm))
      have h2 := h r ⟨har, hr.2⟩
      rw [pathJump, h1, sub_eq_zero] at h2
      rw [h2]
      exact hl
  have : PreconnectedSpace (Set.Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  exact hloc.apply_eq_of_preconnectedSpace ⟨b, hab, le_rfl⟩ ⟨a, le_rfl, hab⟩

end PureJumpPaths

/-! ### Fixed jump times and the number of jumps -/

section JumpTimes

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- A process with almost surely right-continuous paths with left limits has at most countably many
fixed jump times. -/
theorem countable_setOf_not_ae_pathJump_eq_zero {X : ℝ≥0 → Ω → E} (hX : ∀ t, AEMeasurable (X t) P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    {t : ℝ≥0 | ¬ ∀ᵐ ω ∂P, pathJump (fun s ↦ X s ω) t = 0}.Countable := by
  obtain ⟨η, hη, -, hηX⟩ := exists_isMarkedPointProcess_ae_eq_jumpMeasure hX hcadlag
  refine (Kallenberg.Internal.PointProcesses.countable_fixedSites hη.toIsRandomMeasure).mono fun t ht ↦ ?_
  by_contra hfix
  refine ht ?_
  have hS : MeasurableSet ({t} ×ˢ (Set.univ : Set (JumpVector E))) := (measurableSet_singleton t).prod MeasurableSet.univ
  have h0 : P.bind η ({t} ×ˢ Set.univ) = 0 := by
    simpa [Measure.fixedSites] using hfix
  rw [Measure.bind_apply hS hη.measurable.aemeasurable,
    lintegral_eq_zero_iff (f := fun ω ↦ η ω ({t} ×ˢ Set.univ)) ((Measure.measurable_coe hS).comp hη.measurable)] at h0
  filter_upwards [h0, hηX, hcadlag] with ω h1 h2 h3
  by_contra hne
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 ?_
    rintro rfl
    exact hne (pathJump_zero_eq _)
  have h4 : η ω ({t} ×ˢ Set.univ) = 0 := h1
  rw [h2] at h4
  exact (jumpPointMeasure_ne_zero_iff h3 hS).2 ⟨t, ⟨_, hne⟩, ht0, rfl, rfl, trivial⟩ h4

omit [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private lemma jumpPointMeasure_Iic {y : ℝ≥0 → E} (hy : IsPureJumpPath y) (t : ℝ≥0) :
    jumpPointMeasure y (Set.Iic t ×ˢ Set.univ) < ∞ ∧ ∀ T : Finset ℝ≥0, (∀ r ∈ T, r ∈ Set.Ioc 0 t ∧ pathJump y r ≠ 0) →
      (T.card : ℝ≥0∞) ≤ jumpPointMeasure y (Set.Iic t ×ˢ Set.univ) := by
  rw [jumpPointMeasure_apply (isCadlag_of_isPureJumpPath hy) (measurableSet_Iic.prod MeasurableSet.univ)]
  constructor
  · rw [← ENat.toENNReal_top, ENat.toENNReal_lt, Set.encard_lt_top_iff]
    refine ((finite_setOf_pathJump_ne_zero_of_isPureJumpPath hy t).preimage Subtype.val_injective.injOn).subset ?_
    exact fun s hs ↦ ⟨hs.1, s.2.2⟩
  · intro T hT
    have h1 : ((T.card : ℕ∞) : ℝ≥0∞) = (T.card : ℝ≥0∞) := by simp
    rw [← h1, ENat.toENNReal_le, ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard ?_) (Set.encard_image_le Subtype.val _)
    intro r hr
    exact ⟨⟨r, (hT r hr).1.1, (hT r hr).2⟩, ⟨(hT r hr).1.2, trivial⟩, rfl⟩

/-- The number of the jumps in bounded time of a process of pure jump type with independent
increments is integrable. -/
theorem exists_integrable_card_jumps_le {Y : ℝ≥0 → Ω → E} (hY : ∀ t, AEMeasurable (Y t) P)
    (hjump : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ Y t ω) (hind : HasIndepIncrements Y P) (t : ℝ≥0) :
    ∃ N : Ω → ℝ, Integrable N P ∧ ∀ᵐ ω ∂P, ∀ T : Finset ℝ≥0,
      (∀ r ∈ T, r ∈ Set.Ioc 0 t ∧ pathJump (fun s ↦ Y s ω) r ≠ 0) → (T.card : ℝ) ≤ N ω := by
  have hloc : LocalizedSpace Unit := Kallenberg.Internal.PointProcesses.localizedSpace_unit
  obtain ⟨η, hη, -, hηY⟩ := exists_isExtendedPoissonProcess_ae_eq_jumpMeasure hY
    (hjump.mono fun ω h ↦ isCadlag_of_isPureJumpPath h) hind
  have hηm := hη.isMarkedPointProcess
  let g : ℝ≥0 × JumpVector E → ℝ≥0 × Unit := fun p ↦ (p.1, ())
  have hg : Measurable g := measurable_fst.prodMk measurable_const
  let ζ : Ω → Measure (ℝ≥0 × Unit) := fun ω ↦ (η ω).map g
  have hζm : Measurable ζ := (Measure.measurable_map _ hg).comp hηm.measurable
  have hgpre : ∀ A : Set ℝ≥0, g ⁻¹' (A ×ˢ Set.univ) = A ×ˢ Set.univ := by
    intro A
    ext p
    simp [g]
  have hfin : ∀ᵐ ω ∂P, ∀ r, η ω (Set.Iic r ×ˢ Set.univ) < ∞ := by
    filter_upwards [hηY, hjump] with ω h1 h2 r
    rw [h1]
    exact (jumpPointMeasure_Iic h2 r).1
  have hζfin : ∀ᵐ ω ∂P, (ζ ω).IsBoundedlyFinite := by
    filter_upwards [hfin] with ω h1
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro B hB hb
    obtain ⟨r, hr⟩ := hb.image_fst.bddAbove
    refine (measure_mono (t := Set.Iic r ×ˢ Set.univ) fun p hp ↦ ⟨hr ⟨p, hp, rfl⟩, trivial⟩).trans_lt ?_
    simp only [ζ]
    rw [Measure.map_apply hg (measurableSet_Iic.prod MeasurableSet.univ), hgpre]
    exact h1 r
  have hζmark : IsMarkedPointProcess ζ P :=
    { measurable := hζm
      ae_isBoundedlyFinite := hζfin
      ae_isPointMeasure := by
        filter_upwards [hζfin, hηY, hjump] with ω h1 h2 h3 B hB hb
        have h4 := h1.measure_lt_top_of_isBounded hb
        simp only [ζ] at h4 ⊢
        rw [Measure.map_apply hg hB, h2, jumpMeasure, jumpPointMeasure_apply (isCadlag_of_isPureJumpPath h3) (hg hB)] at h4 ⊢
        rw [← ENat.toENNReal_top, ENat.toENNReal_lt] at h4
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h4.ne
        exact ⟨n, by rw [← hn]; simp⟩
      ae_le_one := by
        filter_upwards [hηm.ae_le_one] with ω h1 s
        simp only [ζ]
        rw [Measure.map_apply hg ((measurableSet_singleton s).prod MeasurableSet.univ), hgpre]
        exact h1 s }
  have hζext : IsExtendedPoissonProcess ζ P := by
    rw [← Kallenberg.hasIndepMarkedMasses_iff_isExtendedPoissonProcess hζmark]
    intro n B hB hb hd
    have h1 := (Kallenberg.hasIndepMarkedMasses_iff_isExtendedPoissonProcess hηm).2 hη n B hB hb hd
    have h2 := h1.comp (fun _ (ρ : Measure (JumpVector E)) ↦ ρ.map fun _ ↦ ()) fun _ ↦ Measure.measurable_map _ measurable_const
    refine (iIndepFun_congr fun i ↦ Eventually.of_forall fun ω ↦ ?_).1 h2
    refine Measure.ext fun C hC ↦ ?_
    simp only [Function.comp, Measure.marksOver, ζ]
    rw [Measure.map_apply measurable_const hC, Measure.snd_apply (measurable_const hC), Measure.snd_apply hC,
      Measure.restrict_apply (measurable_snd (measurable_const hC)), Measure.restrict_apply (measurable_snd hC),
      Measure.map_apply hg ((measurable_snd hC).inter ((hB i).prod MeasurableSet.univ))]
    congr 1
  have hbf := (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hζext).1
  have hS : MeasurableSet (Set.Iic t ×ˢ (Set.univ : Set Unit)) := measurableSet_Iic.prod MeasurableSet.univ
  have hb : Bornology.IsBounded (Set.Iic t ×ˢ (Set.univ : Set Unit)) :=
    ((Metric.isBounded_Icc (0 : ℝ≥0) t).subset fun r hr ↦ ⟨bot_le, hr⟩).prod Set.finite_univ.isBounded
  have h1 := hbf.measure_lt_top_of_isBounded hb
  rw [Measure.bind_apply hS hζm.aemeasurable] at h1
  refine ⟨fun ω ↦ (ζ ω (Set.Iic t ×ˢ Set.univ)).toReal,
    integrable_toReal_of_lintegral_ne_top ((Measure.measurable_coe hS).comp hζm).aemeasurable h1.ne, ?_⟩
  filter_upwards [hηY, hjump] with ω h2 h3 T hT
  have h4 : ζ ω (Set.Iic t ×ˢ Set.univ) = jumpPointMeasure (fun s ↦ Y s ω) (Set.Iic t ×ˢ Set.univ) := by
    simp only [ζ]
    rw [Measure.map_apply hg hS, hgpre, h2, jumpMeasure]
  obtain ⟨h5, h6⟩ := jumpPointMeasure_Iic h3 t
  rw [h4]
  simpa using ENNReal.toReal_mono h5.ne (h6 T hT)

end JumpTimes

/-! ### Independent paths do not jump together at a fixed time -/

section FixedTime

variable {Ω E F : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma pathJump_eq_zero_iff_tendsto {x : ℝ≥0 → E} (hx : IsCadlag x) {t : ℝ≥0} {u : ℕ → ℝ≥0}
    (hu : Tendsto u atTop (𝓝[<] t)) : pathJump x t = 0 ↔ Tendsto (fun n ↦ x (u n)) atTop (𝓝 (x t)) := by
  have h := (hx.tendsto_nhdsLT_leftLim t).comp hu
  rw [pathJump, sub_eq_zero]
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ tendsto_nhds_unique h1 h⟩
  rw [h1]
  exact h

/-- If two independent processes with almost surely right-continuous paths with left limits have
almost surely no common jump, then at each fixed time one of them almost surely does not jump. -/
theorem ae_pathJump_eq_zero_or_of_indepFun {X : ℝ≥0 → Ω → E} {Y : ℝ≥0 → Ω → F}
    (hXcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hYcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω)
    (hcommon : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ X s ω) t = 0 ∨ pathJump (fun s ↦ Y s ω) t = 0)
    (hind : IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P) (t : ℝ≥0) :
    (∀ᵐ ω ∂P, pathJump (fun s ↦ X s ω) t = 0) ∨ ∀ᵐ ω ∂P, pathJump (fun s ↦ Y s ω) t = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact Or.inl (Eventually.of_forall fun ω ↦ pathJump_zero_eq _)
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[<] t)
  let A : Set (ℝ≥0 → E) := {x | Tendsto (fun n ↦ x (u n)) atTop (𝓝 (x t))}
  let B : Set (ℝ≥0 → F) := {x | Tendsto (fun n ↦ x (u n)) atTop (𝓝 (x t))}
  have hA : MeasurableSet A := measurableSet_tendsto_fun (fun n ↦ measurable_pi_apply (u n)) (measurable_pi_apply t)
  have hB : MeasurableSet B := measurableSet_tendsto_fun (fun n ↦ measurable_pi_apply (u n)) (measurable_pi_apply t)
  have h1 := hind.measure_inter_preimage_eq_mul Aᶜ Bᶜ hA.compl hB.compl
  have h2 : P ((fun ω t ↦ X t ω) ⁻¹' Aᶜ ∩ (fun ω t ↦ Y t ω) ⁻¹' Bᶜ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hXcadlag, hYcadlag, hcommon] with ω h3 h4 h5 h6
    rcases h5 t with h | h
    · exact h6.1 ((pathJump_eq_zero_iff_tendsto h3 hu).1 h)
    · exact h6.2 ((pathJump_eq_zero_iff_tendsto h4 hu).1 h)
  rw [h2] at h1
  rcases mul_eq_zero.1 h1.symm with h | h
  · left
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h, hXcadlag] with ω h3 h4
    exact (pathJump_eq_zero_iff_tendsto h4 hu).2 (not_not.1 h3)
  · right
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h, hYcadlag] with ω h3 h4
    exact (pathJump_eq_zero_iff_tendsto h4 hu).2 (not_not.1 h3)

end FixedTime

/-! ### From increments to paths -/

section Paths

variable {Ω E F : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [SecondCountableTopology E] [SecondCountableTopology F] in
/-- If the pairs `(U_i, V_i)` are independent of one another, and `U_i` and `V_i` are independent
for each `i`, then the families `(U_i)` and `(V_i)` are independent. -/
theorem indepFun_pi_of_iIndepFun_prodMk {ι : Type*} [Fintype ι] {U : ι → Ω → E} {V : ι → Ω → F}
    (hU : ∀ i, AEMeasurable (U i) P) (hV : ∀ i, AEMeasurable (V i) P) (h : iIndepFun (fun i ω ↦ (U i ω, V i ω)) P)
    (hi : ∀ i, IndepFun (U i) (V i) P) : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ V i ω) P := by
  refine pi_indepFun_pi_of_prod_bcf hU hV fun f g ↦ ?_
  have hUi : iIndepFun U P := h.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  have hVi : iIndepFun V P := h.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
  have hf : ∀ i, Measurable (f i) := fun i ↦ (f i).continuous.measurable
  have hg : ∀ i, Measurable (g i) := fun i ↦ (g i).continuous.measurable
  have h1 := h.integral_fun_prod_comp (f := fun i (p : E × F) ↦ f i p.1 * g i p.2) (fun i ↦ (hU i).prodMk (hV i))
    fun i ↦ (((hf i).comp measurable_fst).mul ((hg i).comp measurable_snd)).aestronglyMeasurable
  have h2 := hUi.integral_fun_prod_comp (f := fun i ↦ f i) hU fun i ↦ (hf i).aestronglyMeasurable
  have h3 := hVi.integral_fun_prod_comp (f := fun i ↦ g i) hV fun i ↦ (hg i).aestronglyMeasurable
  have h4 : ∀ i, ∫ ω, f i (U i ω) * g i (V i ω) ∂P = (∫ ω, f i (U i ω) ∂P) * ∫ ω, g i (V i ω) ∂P := fun i ↦
    ((hi i).comp (hf i) (hg i)).integral_fun_mul_eq_mul_integral ((hf i).comp_aemeasurable (hU i)).aestronglyMeasurable
      ((hg i).comp_aemeasurable (hV i)).aestronglyMeasurable
  simp only [h4, Finset.prod_mul_distrib] at h1
  rw [← h2, ← h3] at h1
  simpa [Finset.prod_apply] using h1

/-- Let `(X, Y)` have independent increments, with `X_0 = 0` and `Y_0 = 0`. If the increments of `X`
and `Y` over each interval are independent, then the processes `X` and `Y` are independent. -/
theorem indepFun_of_forall_indepFun_increment {X : ℝ≥0 → Ω → E} {Y : ℝ≥0 → Ω → F} (hX : ∀ t, AEMeasurable (X t) P)
    (hY : ∀ t, AEMeasurable (Y t) P) (hindep : HasIndepIncrements (fun t ω ↦ (X t ω, Y t ω)) P)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hinc : ∀ s t, s ≤ t → IndepFun (fun ω ↦ X t ω - X s ω) (fun ω ↦ Y t ω - Y s ω) P) :
    IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P := by
  classical
  refine IndepFun.process_indepFun_process₀ hX hY fun I J ↦ ?_
  let K : Finset ℝ≥0 := insert 0 (I ∪ J)
  obtain ⟨n, hn⟩ : ∃ n, K.card = n + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨0, Finset.mem_insert_self _ _⟩)
  let e := K.orderEmbOfFin hn
  let r : ℕ → ℝ≥0 := fun k ↦ e ⟨min k n, by omega⟩
  have hr : Monotone r := fun a b hab ↦ e.monotone (Fin.mk_le_mk.2 (min_le_min_right n hab))
  have hrK : ∀ q ∈ K, ∃ j ≤ n, r j = q := by
    intro q hq
    have h1 : q ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hq
    obtain ⟨j, hj⟩ := h1
    have hjn : (j : ℕ) ≤ n := by omega
    refine ⟨j, hjn, ?_⟩
    simp only [r, min_eq_left hjn]
    exact hj
  have hr0 : r 0 = 0 := by
    obtain ⟨j, -, hj⟩ := hrK 0 (Finset.mem_insert_self _ _)
    exact le_antisymm ((hr (Nat.zero_le j)).trans hj.le) bot_le
  have h1 : iIndepFun (fun (i : Fin n) ω ↦ (X (r (i + 1)) ω - X (r i) ω, Y (r (i + 1)) ω - Y (r i) ω)) P :=
    (hindep.nat hr).precomp Fin.val_injective
  have h2 : IndepFun (fun ω (i : Fin n) ↦ X (r (i + 1)) ω - X (r i) ω) (fun ω (i : Fin n) ↦ Y (r (i + 1)) ω - Y (r i) ω) P :=
    indepFun_pi_of_iIndepFun_prodMk (fun i : Fin n ↦ (hX (r (i + 1))).sub (hX (r i)))
      (fun i : Fin n ↦ (hY (r (i + 1))).sub (hY (r i))) h1 fun i ↦ hinc _ _ (hr (Nat.le_succ _))
  have hI : ∀ i : I, ∃ j ≤ n, r j = i := fun i ↦ hrK i (Finset.mem_insert_of_mem (Finset.mem_union_left _ i.2))
  have hJ : ∀ i : J, ∃ j ≤ n, r j = i := fun i ↦ hrK i (Finset.mem_insert_of_mem (Finset.mem_union_right _ i.2))
  choose a han ha using hI
  choose b hbn hb using hJ
  let φ : (Fin n → E) → I → E := fun w i ↦ ∑ k ∈ Finset.range (a i), if h : k < n then w ⟨k, h⟩ else 0
  let ψ : (Fin n → F) → J → F := fun w i ↦ ∑ k ∈ Finset.range (b i), if h : k < n then w ⟨k, h⟩ else 0
  have hφ : Measurable φ := by
    refine measurable_pi_iff.2 fun i ↦ Finset.measurable_fun_sum _ fun k _ ↦ ?_
    by_cases h : k < n
    · simp only [h, dite_true]
      exact measurable_pi_apply _
    · simp only [h, dite_false]
      exact measurable_const
  have hψ : Measurable ψ := by
    refine measurable_pi_iff.2 fun i ↦ Finset.measurable_fun_sum _ fun k _ ↦ ?_
    by_cases h : k < n
    · simp only [h, dite_true]
      exact measurable_pi_apply _
    · simp only [h, dite_false]
      exact measurable_const
  refine (h2.comp hφ hψ).congr ?_ ?_
  · filter_upwards [hX0] with ω hω
    funext i
    simp only [Function.comp, φ]
    have h3 : ∀ k ∈ Finset.range (a i), (if _h : k < n then X (r (k + 1)) ω - X (r k) ω else 0) =
        X (r (k + 1)) ω - X (r k) ω := fun k hk ↦ dite_eq_left ((Finset.mem_range.1 hk).trans_le (han i))
    rw [Finset.sum_congr rfl h3, Finset.sum_range_sub (fun k ↦ X (r k) ω), hr0, hω, ha, sub_zero]
  · filter_upwards [hY0] with ω hω
    funext i
    simp only [Function.comp, ψ]
    have h3 : ∀ k ∈ Finset.range (b i), (if _h : k < n then Y (r (k + 1)) ω - Y (r k) ω else 0) =
        Y (r (k + 1)) ω - Y (r k) ω := fun k hk ↦ dite_eq_left ((Finset.mem_range.1 hk).trans_le (hbn i))
    rw [Finset.sum_congr rfl h3, Finset.sum_range_sub (fun k ↦ Y (r k) ω), hr0, hω, hb, sub_zero]

end Paths

/-! ### Partitions of an interval into equal parts -/

section Grid

/-- The points `s + (t - s) k / (n + 1)`, which divide the interval `[s, t]` into `n + 1` equal
parts. -/
private noncomputable def grid (s t : ℝ≥0) (n k : ℕ) : ℝ≥0 := s + (t - s) * (k / (n + 1))

private lemma grid_zero (s t : ℝ≥0) (n : ℕ) : grid s t n 0 = s := by simp [grid]

private lemma grid_last {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) : grid s t n (n + 1) = t := by
  have h : ((n + 1 : ℕ) : ℝ≥0) / (n + 1) = 1 := by
    push_cast
    exact div_self (by positivity)
  rw [grid, h, mul_one, add_tsub_cancel_of_le hst]

private lemma monotone_grid (s t : ℝ≥0) (n : ℕ) : Monotone (grid s t n) := fun a b hab ↦ by
  unfold grid
  gcongr

private lemma grid_succ (s t : ℝ≥0) (n k : ℕ) : grid s t n (k + 1) = grid s t n k + (t - s) / (n + 1) := by
  simp only [grid]
  push_cast
  ring

private lemma exists_mem_Ioc_succ {g : ℕ → ℝ≥0} {r : ℝ≥0} (h0 : g 0 < r) (n : ℕ) (hn : r ≤ g n) :
    ∃ k < n, r ∈ Set.Ioc (g k) (g (k + 1)) := by
  induction n with
  | zero => exact absurd h0 (not_lt.2 hn)
  | succ n ih =>
    rcases le_or_gt r (g n) with h | h
    · obtain ⟨k, hk, hr⟩ := ih h
      exact ⟨k, hk.trans (Nat.lt_succ_self n), hr⟩
    · exact ⟨n, Nat.lt_succ_self n, h, hn⟩

private lemma tendsto_grid {s t r : ℝ≥0} {κ : ℕ → ℕ} (h : ∀ n, r ∈ Set.Ioc (grid s t n (κ n)) (grid s t n (κ n + 1))) :
    Tendsto (fun n ↦ grid s t n (κ n)) atTop (𝓝[<] r) ∧ Tendsto (fun n ↦ grid s t n (κ n + 1)) atTop (𝓝[≥] r) := by
  have h0 : Tendsto (fun n : ℕ ↦ (t - s) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul (t - s)
    simpa [div_eq_mul_inv] using h1
  have h1 : Tendsto (fun n ↦ grid s t n (κ n)) atTop (𝓝 r) := by
    have h2 : Tendsto (fun n : ℕ ↦ r - (t - s) / ((n : ℝ≥0) + 1)) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds (fun n ↦ ?_) fun n ↦ (h n).1.le
    rw [tsub_le_iff_right, ← grid_succ]
    exact (h n).2
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n ↦ (h n).1⟩,
    tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (h n).2⟩⟩
  simp only [grid_succ]
  simpa using h1.add h0

private lemma tendsto_increment {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → E} (hx : IsCadlag x) {r : ℝ≥0} {l h : ℕ → ℝ≥0}
    (hl : Tendsto l atTop (𝓝[<] r)) (hh : Tendsto h atTop (𝓝[≥] r)) :
    Tendsto (fun n ↦ x (h n) - x (l n)) atTop (𝓝 (pathJump x r)) :=
  (Tendsto.comp (continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous r)) hh).sub ((hx.tendsto_nhdsLT_leftLim r).comp hl)

private lemma sum_mul_le_sum_fibres {α : Type*} {T : Finset α} {κ : α → ℕ} {n : ℕ} (hκ : ∀ a ∈ T, κ a ∈ Finset.range n)
    {h c : ℕ → ℝ} (h0 : ∀ k, 0 ≤ h k) (hc2 : ∀ k, c k ≤ 2) (hc : ∀ k ∈ Finset.range n, c k ≠ 0 → ∃ a ∈ T, κ a = k) :
    ∑ k ∈ Finset.range n, h k * c k ≤ ∑ a ∈ T, h (κ a) * 2 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hκ]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  by_cases hck : c k = 0
  · rw [hck, mul_zero]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (h0 _) zero_le_two
  · obtain ⟨a, ha, rfl⟩ := hc k hk hck
    refine (mul_le_mul_of_nonneg_left (hc2 _) (h0 _)).trans ?_
    exact Finset.single_le_sum (f := fun a ↦ h (κ a) * 2) (fun b _ ↦ mul_nonneg (h0 _) zero_le_two)
      (Finset.mem_filter.2 ⟨ha, rfl⟩)

end Grid

/-! ### Characteristic functions of increments -/

section CharFun

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma norm_integral_mul_sub_le {a c : Ω → ℂ} (ha : AEStronglyMeasurable a P) (hc : AEStronglyMeasurable c P)
    (ha1 : ∀ ω, ‖a ω‖ = 1) (hc1 : ∀ ω, ‖c ω‖ = 1) :
    ‖∫ ω, a ω * c ω ∂P - (∫ ω, a ω ∂P) * ∫ ω, c ω ∂P‖ ≤ ∫ ω, ‖a ω - ∫ ω', a ω' ∂P‖ * ‖c ω - 1‖ ∂P := by
  have hai : Integrable a P := .of_bound ha 1 (Eventually.of_forall fun ω ↦ (ha1 ω).le)
  have hci : Integrable c P := .of_bound hc 1 (Eventually.of_forall fun ω ↦ (hc1 ω).le)
  have haci : Integrable (fun ω ↦ a ω * c ω) P :=
    .of_bound (ha.mul hc) 1 (Eventually.of_forall fun ω ↦ by rw [norm_mul, ha1, hc1, one_mul])
  set z := ∫ ω, a ω ∂P with hz
  have h1 : ∫ ω, (a ω - z) * (c ω - 1) ∂P = ∫ ω, a ω * c ω ∂P - z * ∫ ω, c ω ∂P := by
    have h2 : ∀ ω, (a ω - z) * (c ω - 1) = (a ω * c ω - z * c ω) - (a ω - z) := fun ω ↦ by ring
    have h3 : Integrable (fun ω ↦ z * c ω) P := hci.const_mul z
    have h4 : Integrable (fun ω ↦ a ω * c ω - z * c ω) P := haci.sub h3
    have h5 : Integrable (fun ω ↦ a ω - z) P := hai.sub (integrable_const z)
    simp only [h2]
    rw [integral_sub h4 h5, integral_sub haci h3,
      integral_sub hai (integrable_const z), integral_const_mul, ← hz]
    simp
  rw [← h1]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul]

omit [IsProbabilityMeasure P] in
private lemma integral_prod_range{Z : ℕ → Ω → ℂ} (hZ : iIndepFun Z P) (hm : ∀ k, AEStronglyMeasurable (Z k) P) (n : ℕ) :
    ∫ ω, ∏ k ∈ Finset.range n, Z k ω ∂P = ∏ k ∈ Finset.range n, ∫ ω, Z k ω ∂P := by
  have h := (hZ.precomp (g := fun i : Fin n ↦ (i : ℕ)) Fin.val_injective).integral_fun_prod_eq_prod_integral fun i ↦ hm i
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ ∫ ω, Z k ω ∂P) n] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact (Fin.prod_univ_eq_prod_range (fun k ↦ Z k ω) n).symm

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- The character `x ↦ exp (i ⟨x, u⟩)`. -/
private noncomputable def character (u x : E) : ℂ := Complex.exp ((inner ℝ x u : ℝ) * Complex.I)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma norm_character (u x : E) : ‖character u x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma continuous_character (u : E) : Continuous (character u) := by
  unfold character
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma character_zero (u : E) : character u 0 = 1 := by simp [character]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma prod_character (u : E) (x : ℕ → E) (n : ℕ) :
    ∏ k ∈ Finset.range n, character u (x (k + 1) - x k) = character u (x n - x 0) := by
  simp only [character]
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← sum_inner, Finset.sum_range_sub]

variable [CompleteSpace E] [CompleteSpace F]

/-- The characteristic function of the increment of `(X, Y)` over an interval is a product, if
`(X, Y)` has independent increments, `Y` is of pure jump type, `X` and `Y` have no common jump, and
at each fixed time one of them almost surely does not jump. -/
private lemma integral_character_increment {X : ℝ≥0 → Ω → E} {Y : ℝ≥0 → Ω → F}
    (hX : ∀ t, AEMeasurable (X t) P) (hY : ∀ t, AEMeasurable (Y t) P) (hindep : HasIndepIncrements (fun t ω ↦ (X t ω, Y t ω)) P)
    (hXcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hYjump : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ Y t ω)
    (hcommon : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ X s ω) t = 0 ∨ pathJump (fun s ↦ Y s ω) t = 0)
    (hfix : ∀ t, (∀ᵐ ω ∂P, pathJump (fun s ↦ X s ω) t = 0) ∨ ∀ᵐ ω ∂P, pathJump (fun s ↦ Y s ω) t = 0)
    {s t : ℝ≥0} (hst : s ≤ t) (u : E) (v : F) :
    ∫ ω, character u (X t ω - X s ω) * character v (Y t ω - Y s ω) ∂P =
      (∫ ω, character u (X t ω - X s ω) ∂P) * ∫ ω, character v (Y t ω - Y s ω) ∂P := by
  classical
  let a : ℕ → ℕ → Ω → ℂ := fun n k ω ↦ character u (X (grid s t n (k + 1)) ω - X (grid s t n k) ω)
  let c : ℕ → ℕ → Ω → ℂ := fun n k ω ↦ character v (Y (grid s t n (k + 1)) ω - Y (grid s t n k) ω)
  have ham : ∀ n k, AEStronglyMeasurable (a n k) P := fun n k ↦
    ((continuous_character u).measurable.comp_aemeasurable ((hX _).sub (hX _))).aestronglyMeasurable
  have hcm : ∀ n k, AEStronglyMeasurable (c n k) P := fun n k ↦
    ((continuous_character v).measurable.comp_aemeasurable ((hY _).sub (hY _))).aestronglyMeasurable
  have ha1 : ∀ n k ω, ‖a n k ω‖ = 1 := fun n k ω ↦ norm_character _ _
  have hc1 : ∀ n k ω, ‖c n k ω‖ = 1 := fun n k ω ↦ norm_character _ _
  have hma1 : ∀ n k, ‖∫ ω, a n k ω ∂P‖ ≤ 1 := fun n k ↦ by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (Eventually.of_forall fun ω ↦ (ha1 n k ω).le)
  have hmc1 : ∀ n k, ‖∫ ω, c n k ω ∂P‖ ≤ 1 := fun n k ↦ by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (Eventually.of_forall fun ω ↦ (hc1 n k ω).le)
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1), ‖a n k ω - ∫ ω', a n k ω' ∂P‖ * ‖c n k ω - 1‖
  have hTm : ∀ n k, AEStronglyMeasurable (fun ω ↦ ‖a n k ω - ∫ ω', a n k ω' ∂P‖ * ‖c n k ω - 1‖) P := fun n k ↦
    ((ham n k).sub aestronglyMeasurable_const).norm.mul ((hcm n k).sub aestronglyMeasurable_const).norm
  have hh2 : ∀ n k ω, ‖a n k ω - ∫ ω', a n k ω' ∂P‖ ≤ 2 := fun n k ω ↦
    (norm_sub_le _ _).trans (by linarith [ha1 n k ω, hma1 n k])
  have hc2 : ∀ n k ω, ‖c n k ω - 1‖ ≤ 2 := fun n k ω ↦
    (norm_sub_le _ _).trans (by rw [hc1, norm_one]; norm_num)
  have hTi : ∀ n k, Integrable (fun ω ↦ ‖a n k ω - ∫ ω', a n k ω' ∂P‖ * ‖c n k ω - 1‖) P := fun n k ↦ by
    refine .of_bound (hTm n k) (2 * 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (hh2 n k ω) (hc2 n k ω) (norm_nonneg _) zero_le_two
  -- the comparison on a partition
  have hbound : ∀ n, ‖∫ ω, character u (X t ω - X s ω) * character v (Y t ω - Y s ω) ∂P -
      (∫ ω, character u (X t ω - X s ω) ∂P) * ∫ ω, character v (Y t ω - Y s ω) ∂P‖ ≤ ∫ ω, S n ω ∂P := by
    intro n
    have hind := hindep.nat (monotone_grid s t n)
    have hpa : ∀ ω, ∏ k ∈ Finset.range (n + 1), a n k ω = character u (X t ω - X s ω) := fun ω ↦ by
      have h := prod_character u (fun k ↦ X (grid s t n k) ω) (n + 1)
      rwa [grid_last hst, grid_zero] at h
    have hpc : ∀ ω, ∏ k ∈ Finset.range (n + 1), c n k ω = character v (Y t ω - Y s ω) := fun ω ↦ by
      have h := prod_character v (fun k ↦ Y (grid s t n k) ω) (n + 1)
      rwa [grid_last hst, grid_zero] at h
    have hia : iIndepFun (a n) P :=
      hind.comp (fun _ (p : E × F) ↦ character u p.1) fun _ ↦ (continuous_character u).measurable.comp measurable_fst
    have hic : iIndepFun (c n) P :=
      hind.comp (fun _ (p : E × F) ↦ character v p.2) fun _ ↦ (continuous_character v).measurable.comp measurable_snd
    have hiac : iIndepFun (fun k ω ↦ a n k ω * c n k ω) P :=
      hind.comp (fun _ (p : E × F) ↦ character u p.1 * character v p.2) fun _ ↦
        ((continuous_character u).measurable.comp measurable_fst).mul ((continuous_character v).measurable.comp measurable_snd)
    have h1 := integral_prod_range hiac (fun k ↦ (ham n k).mul (hcm n k)) (n + 1)
    have h2 := integral_prod_range hia (ham n) (n + 1)
    have h3 := integral_prod_range hic (hcm n) (n + 1)
    simp only [Finset.prod_mul_distrib, hpa, hpc] at h1 h2 h3
    rw [h1, h2, h3, ← Finset.prod_mul_distrib]
    refine (Kallenberg.norm_prod_sub_prod_le_sum_norm_sub _ _ _ (fun k _ ↦ ?_) fun k _ ↦ ?_).trans ?_
    · refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun ω ↦ ?_)).trans (by simp)
      rw [norm_mul, ha1, hc1, one_mul]
    · rw [norm_mul]
      exact (mul_le_mul (hma1 n k) (hmc1 n k) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · rw [integral_finsetSum _ fun k _ ↦ hTi n k]
      exact Finset.sum_le_sum fun k _ ↦ norm_integral_mul_sub_le (ham n k) (hcm n k) (ha1 n k) (hc1 n k)
  -- the interval of the partition that contains a given time
  have hκ : ∀ (r : ℝ≥0) (n : ℕ), ∃ k, r ∈ Set.Ioc s t → k < n + 1 ∧ r ∈ Set.Ioc (grid s t n k) (grid s t n (k + 1)) := by
    intro r n
    by_cases hr : r ∈ Set.Ioc s t
    · obtain ⟨k, hk, hrk⟩ := exists_mem_Ioc_succ (g := grid s t n) (r := r) (by rw [grid_zero]; exact hr.1) (n + 1)
        (by rw [grid_last hst]; exact hr.2)
      exact ⟨k, fun _ ↦ ⟨hk, hrk⟩⟩
    · exact ⟨0, fun h ↦ absurd h hr⟩
  choose κ hκ using hκ
  have hlim : ∀ r ∈ Set.Ioc s t, ∀ x : ℝ≥0 → E, IsCadlag x → pathJump x r = 0 →
      Tendsto (fun n ↦ character u (x (grid s t n (κ r n + 1)) - x (grid s t n (κ r n)))) atTop (𝓝 1) := by
    intro r hr x hx h0
    obtain ⟨h1, h2⟩ := tendsto_grid fun n ↦ (hκ r n hr).2
    have h3 := tendsto_increment hx h1 h2
    rw [h0] at h3
    have h4 := ((continuous_character u).tendsto 0).comp h3
    rwa [character_zero] at h4
  have hmean : ∀ r ∈ Set.Ioc s t, (∀ᵐ ω ∂P, pathJump (fun s ↦ X s ω) r = 0) →
      Tendsto (fun n ↦ ∫ ω, a n (κ r n) ω ∂P) atTop (𝓝 1) := by
    intro r hr h0
    have h1 := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n ↦ a n (κ r n)) (f := fun _ ↦ (1 : ℂ))
      (fun _ ↦ (1 : ℝ)) (fun n ↦ ham n _) (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ (ha1 n _ ω).le) (by
        filter_upwards [h0, hXcadlag] with ω h2 h3
        exact hlim r hr _ h3 h2)
    simpa using h1
  have hD := (ae_ball_iff (countable_setOf_not_ae_pathJump_eq_zero hX hXcadlag)).2 fun r hr ↦ (hfix r).resolve_left hr
  obtain ⟨N, hNi, hN⟩ := exists_integrable_card_jumps_le hY hYjump
    (hindep.map' (f := AddMonoidHom.snd E F) measurable_snd) t
  -- dominated convergence
  have hS : Tendsto (fun n ↦ ∫ ω, S n ω ∂P) atTop (𝓝 0) := by
    have hpath : ∀ᵐ ω ∂P, (∀ n, S n ω ≤ 4 * N ω) ∧ Tendsto (fun n ↦ S n ω) atTop (𝓝 0) := by
      filter_upwards [hD, hN, hXcadlag, hYjump, hcommon] with ω hDω hNω hXω hYω hcω
      have hfin : {r : ℝ≥0 | r ∈ Set.Ioc s t ∧ pathJump (fun s ↦ Y s ω) r ≠ 0}.Finite :=
        (finite_setOf_pathJump_ne_zero_of_isPureJumpPath hYω t).subset fun r hr ↦ ⟨hr.1.2, hr.2⟩
      let T : Finset ℝ≥0 := hfin.toFinset
      have hT : ∀ r ∈ T, r ∈ Set.Ioc s t ∧ pathJump (fun s ↦ Y s ω) r ≠ 0 := fun r hr ↦ hfin.mem_toFinset.1 hr
      have h1 : ∀ n, S n ω ≤ ∑ r ∈ T, ‖a n (κ r n) ω - ∫ ω', a n (κ r n) ω' ∂P‖ * 2 := by
        intro n
        refine sum_mul_le_sum_fibres (h := fun k ↦ ‖a n k ω - ∫ ω', a n k ω' ∂P‖) (c := fun k ↦ ‖c n k ω - 1‖)
          (κ := fun r ↦ κ r n) (fun r hr ↦ Finset.mem_range.2 (hκ r n (hT r hr).1).1) (fun k ↦ norm_nonneg _)
          (fun k ↦ hc2 n k ω) fun k hk hck ↦ ?_
        have h2 : ∃ r ∈ Set.Ioc (grid s t n k) (grid s t n (k + 1)), pathJump (fun s ↦ Y s ω) r ≠ 0 := by
          by_contra hno
          push Not at hno
          have h3 := eq_of_forall_pathJump_eq_zero_of_isPureJumpPath hYω (monotone_grid s t n (Nat.le_succ k)) hno
          refine hck ?_
          simp only [c]
          rw [h3, sub_self, character_zero, sub_self, norm_zero]
        obtain ⟨r, hr, hrj⟩ := h2
        have hrst : r ∈ Set.Ioc s t := by
          refine ⟨lt_of_le_of_lt ?_ hr.1, hr.2.trans ?_⟩
          · exact (grid_zero s t n).symm.le.trans (monotone_grid s t n (Nat.zero_le k))
          · exact (monotone_grid s t n (Finset.mem_range.1 hk)).trans (grid_last hst n).le
        refine ⟨r, hfin.mem_toFinset.2 ⟨hrst, hrj⟩, ?_⟩
        by_contra hne
        exact Set.disjoint_left.1 (Monotone.pairwise_disjoint_on_Ioc_succ (monotone_grid s t n) hne) (hκ r n hrst).2 hr
      have hTN := hNω T fun r hr ↦ ⟨⟨bot_le.trans_lt (hT r hr).1.1, (hT r hr).1.2⟩, (hT r hr).2⟩
      refine ⟨fun n ↦ (h1 n).trans ?_, ?_⟩
      · refine (Finset.sum_le_card_nsmul T _ 4 fun r _ ↦ by linarith [hh2 n (κ r n) ω]).trans ?_
        rw [nsmul_eq_mul]
        linarith
      · have h2 : Tendsto (fun n ↦ ∑ r ∈ T, ‖a n (κ r n) ω - ∫ ω', a n (κ r n) ω' ∂P‖ * 2) atTop (𝓝 0) := by
          have h0 : 𝓝 (0 : ℝ) = 𝓝 (∑ _r ∈ T, (0 : ℝ)) := by rw [Finset.sum_const_zero]
          refine h0 ▸ tendsto_finsetSum T fun r hr ↦ ?_
          obtain ⟨hr1, hr2⟩ := hT r hr
          have hrD : ∀ᵐ ω ∂P, pathJump (fun s ↦ X s ω) r = 0 := by
            by_contra hcon
            exact hr2 (hDω r hcon)
          have h3 := (hlim r hr1 _ hXω ((hcω r).resolve_right hr2)).sub (hmean r hr1 hrD)
          simpa using h3.norm.mul_const 2
        exact squeeze_zero (fun n ↦ Finset.sum_nonneg fun k _ ↦ by positivity) h1 h2
    have h1 := tendsto_integral_of_dominated_convergence (μ := P) (F := S) (f := fun _ ↦ (0 : ℝ)) (fun ω ↦ 4 * N ω)
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hTm n k) (hNi.const_mul 4) (fun n ↦ by
        filter_upwards [hpath] with ω h2
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)]
        exact h2.1 n) (hpath.mono fun ω h2 ↦ h2.2)
    simpa using h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' hS hbound))

/-- Let `(X, Y)` have independent increments, where almost surely `X` is right-continuous with left
limits, `Y` is of pure jump type, and `X` and `Y` have no common jump. If at each fixed time one of
`X` and `Y` almost surely does not jump, then the increments of `X` and `Y` over each interval are
independent. -/
theorem indepFun_increment_of_pathJump_eq_zero_or {X : ℝ≥0 → Ω → E} {Y : ℝ≥0 → Ω → F}
    (hX : ∀ t, AEMeasurable (X t) P) (hY : ∀ t, AEMeasurable (Y t) P) (hindep : HasIndepIncrements (fun t ω ↦ (X t ω, Y t ω)) P)
    (hXcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hYjump : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ Y t ω)
    (hcommon : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ X s ω) t = 0 ∨ pathJump (fun s ↦ Y s ω) t = 0)
    (hfix : ∀ t, (∀ᵐ ω ∂P, pathJump (fun s ↦ X s ω) t = 0) ∨ ∀ᵐ ω ∂P, pathJump (fun s ↦ Y s ω) t = 0)
    {s t : ℝ≥0} (hst : s ≤ t) : IndepFun (fun ω ↦ X t ω - X s ω) (fun ω ↦ Y t ω - Y s ω) P := by
  have hU : AEMeasurable (fun ω ↦ X t ω - X s ω) P := (hX t).sub (hX s)
  have hV : AEMeasurable (fun ω ↦ Y t ω - Y s ω) P := (hY t).sub (hY s)
  rw [indepFun_iff_charFun_prod hU hV]
  intro w
  have h := integral_character_increment hX hY hindep hXcadlag hYjump hcommon hfix hst w.ofLp.1 w.ofLp.2
  have hW : AEMeasurable (fun ω ↦ WithLp.toLp 2 (X t ω - X s ω, Y t ω - Y s ω)) P := by fun_prop
  rw [charFun_apply, charFun_apply, charFun_apply, integral_map hW (by fun_prop), integral_map hU (by fun_prop),
    integral_map hV (by fun_prop)]
  simp only [character] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [WithLp.prod_inner_apply]
  rw [← Complex.exp_add, Complex.ofReal_add, add_mul]

end CharFun

/-! ### Independence of processes without common jumps -/

section Orthogonality

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d d' : ℕ}

/-- [kallenberg2021], Lemma 16.8: let `(X, Y)` be a process with independent increments, with almost
surely right-continuous paths with left limits, and with `X_0 = 0` and `Y_0 = 0`, such that the
paths of `Y` are almost surely of pure jump type. Suppose that almost surely `X` and `Y` have no
common jump time. Then `X` and `Y` are independent processes iff, at each fixed time `t`, one of
them almost surely does not jump. Without this condition the independence can fail, see
`exists_pathJump_eq_zero_or_and_not_indepFun`. The condition holds if one of the two processes is
continuous in probability. -/
theorem indepFun_iff_of_pathJump_eq_zero_or {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d')}
    (hX : ∀ t, AEMeasurable (X t) P) (hY : ∀ t, AEMeasurable (Y t) P) (hindep : HasIndepIncrements (fun t ω ↦ (X t ω, Y t ω)) P)
    (hXcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hYjump : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ Y t ω)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hcommon : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ X s ω) t = 0 ∨ pathJump (fun s ↦ Y s ω) t = 0) :
    IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P ↔
      ∀ t, (∀ᵐ ω ∂P, pathJump (fun s ↦ X s ω) t = 0) ∨ ∀ᵐ ω ∂P, pathJump (fun s ↦ Y s ω) t = 0 :=
  ⟨ae_pathJump_eq_zero_or_of_indepFun hXcadlag (hYjump.mono fun _ h ↦ isCadlag_of_isPureJumpPath h) hcommon,
    fun hfix ↦ indepFun_of_forall_indepFun_increment hX hY hindep hX0 hY0 fun _ _ hst ↦
      indepFun_increment_of_pathJump_eq_zero_or hX hY hindep hXcadlag hYjump hcommon hfix hst⟩

end Orthogonality

end Kallenberg.Internal.LevyProcesses
