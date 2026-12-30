/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Order.IntermediateValue
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Brownian.PathProperties
public import Kallenberg.Brownian.StrongMarkov
public import Kallenberg.Brownian.ArcsineLaws
public import Kallenberg.Internal.Brownian.Reflection
public import Kallenberg.Internal.FunctionalConvergence.BrownianIntervalExitLaw
public import Kallenberg.Internal.FunctionalConvergence.RandomPairHittingOptionality
public import Kallenberg.Internal.FunctionalConvergence.CenteredLawMixture
public import Kallenberg.Internal.FunctionalConvergence.Independence
public import Kallenberg.Internal.FunctionalConvergence.IteratedLogarithm

/-! # Auxiliary results: embedding of a random walk in a Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodEmbedding`.

The space is the product of the space of continuous paths from `0` that are unbounded above and
below, and of the space of sequences of pairs `(a, b)` with `a ≤ 0 ≤ b`. The map `restart` replaces
the path by its increments after the first time it hits the first pair, and drops this pair. It
preserves the measure, and is independent of the first time and the first value: so the successive
times and values are i.i.d.

The main result is `exists_isBrownianWithOptionalTimes_identDistrib_sum_range`, the embedding of a
random walk. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Brownian motion: unbounded paths and the strong Markov property -/

section Brownian

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Almost surely, a Brownian motion exceeds every level. -/
private lemma ae_forall_exists_gt [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, ∃ t : ℝ≥0, c < B t ω := by
  filter_upwards [Kallenberg.ae_limsup_div_sqrt_log_log_eq_one hB] with ω hω c
  by_contra! hno
  have hev : ∀ᶠ t : ℝ≥0 in atTop, ((B t ω / √(2 * t * Real.log (Real.log t)) : ℝ) : EReal) ≤ ((1 / 2 : ℝ) : EReal) := by
    filter_upwards [tendsto_lilNorm_coe_atTop.eventually (eventually_ge_atTop (max (2 * c) 1))] with t ht
    rw [lilNorm] at ht
    have hpos : 0 < √(2 * (t : ℝ) * Real.log (Real.log (t : ℝ))) := zero_lt_one.trans_le ((le_max_right _ _).trans ht)
    refine EReal.coe_le_coe_iff.2 ((div_le_iff₀ hpos).2 ?_)
    linarith [hno t, (le_max_left _ _).trans ht]
  have hle := limsup_le_of_le (h := hev)
  rw [hω.2] at hle
  have h := EReal.coe_le_coe_iff.1 hle
  norm_num at h

private lemma toEuclideanOne_apply (x : ℝ) : toEuclideanOne x 0 = x := by
  simp [toEuclideanOne]

private lemma toEuclideanOne_sub (x y : ℝ) : toEuclideanOne x - toEuclideanOne y = toEuclideanOne (x - y) := by
  ext i
  fin_cases i
  simp [toEuclideanOne_apply]

private lemma continuous_toEuclideanOne : Continuous toEuclideanOne := by
  change Continuous fun x : ℝ ↦ WithLp.toLp 2 (Pi.single (0 : Fin 1) x : Fin 1 → ℝ)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_single (A := fun _ : Fin 1 ↦ ℝ) 0)

private lemma isBrownianVec_toEuclideanOne [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hY : IsBrownianReal Y P) :
    IsBrownianVec (fun t ω ↦ toEuclideanOne (Y t ω)) P := by
  refine ⟨fun i ↦ ?_, iIndepFun.of_subsingleton⟩
  have hcoord : (fun t ω ↦ (toEuclideanOne (Y t ω)) i) = Y := by
    funext t ω
    fin_cases i
    simp [toEuclideanOne_apply]
  rw [hcoord]
  exact hY

/-- The strong Markov property of a real Brownian motion. -/
private lemma strongMarkov_real [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {𝓕 : Filtration ℝ≥0 m}
    (hF : HasIndepFutureIncrements W 𝓕 P) {τ : Ω → ℝ≥0} (hτ : IsWeaklyOptional 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ W t ω) (fun ω (t : ℝ≥0) ↦ W (τ ω + t) ω - W (τ ω) ω) P P ∧
      Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ W (τ ω + t) ω - W (τ ω) ω) inferInstance)
        hτ.rightSpace P := by
  have hm := continuous_toEuclideanOne.measurable
  let Ψ : (ℝ≥0 → ℝ) → ℝ≥0 → EuclideanSpace ℝ (Fin 1) := fun y t ↦ toEuclideanOne (y t)
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun t ↦ hm.comp (measurable_pi_apply t)
  let Φ : (ℝ≥0 → EuclideanSpace ℝ (Fin 1)) → ℝ≥0 → ℝ := fun y t ↦ y t 0
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun t ↦
    (show Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 by fun_prop).comp (measurable_pi_apply t)
  have hF' : HasIndepFutureIncrements (fun t ω ↦ toEuclideanOne (W t ω)) 𝓕 P := by
    refine ⟨fun t ↦ hm.comp (hF.adapted t), fun s ↦ indep_of_indep_of_le_left (hF.indep s) ?_⟩
    have e : (fun ω (t : ℝ≥0) ↦ toEuclideanOne (W (s + t) ω) - toEuclideanOne (W s ω)) =
        Ψ ∘ fun ω (t : ℝ≥0) ↦ W (s + t) ω - W s ω := by
      funext ω t
      exact toEuclideanOne_sub _ _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hΨ.comap_le
  obtain ⟨-, h1, h2⟩ := Kallenberg.hasStrongMarkovAt_and_identDistrib_and_indep (isBrownianVec_toEuclideanOne hW) hF' hτ
  have e1 : (fun ω (t : ℝ≥0) ↦ W t ω) = Φ ∘ fun ω (t : ℝ≥0) ↦ toEuclideanOne (W t ω) := by
    funext ω t
    exact (toEuclideanOne_apply _).symm
  have e2 : (fun ω (t : ℝ≥0) ↦ W (τ ω + t) ω - W (τ ω) ω) =
      Φ ∘ fun ω (t : ℝ≥0) ↦ toEuclideanOne (W (τ ω + t) ω) - toEuclideanOne (W (τ ω) ω) := by
    funext ω t
    simp only [Function.comp_apply, Φ, toEuclideanOne_sub, toEuclideanOne_apply]
  rw [e2]
  refine ⟨e1 ▸ h1.comp hΦ, indep_of_indep_of_le_left h2 ?_⟩
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hΦ.comap_le

end Brownian

/-! ### The path space, the first hitting time and the restarted path -/

section PathSpace

/-- A continuous path from `0` that is unbounded above and below. -/
private structure IsGoodPath (w : C(ℝ≥0, ℝ)) : Prop where
  zero : w 0 = 0
  above : ∀ c : ℝ, ∃ t, c < w t
  below : ∀ c : ℝ, ∃ t, w t < c

private abbrev GoodPath : Type := {w : C(ℝ≥0, ℝ) // IsGoodPath w}

private abbrev CenteredPair : Type := {p : ℝ × ℝ // p.1 ≤ 0 ∧ 0 ≤ p.2}

/-- The first time at which the path hits one of the two points. -/
private noncomputable def hitTop (q : ℝ × ℝ × C(ℝ≥0, ℝ)) : WithTop ℝ≥0 :=
  pairHittingTime (fun t (q : ℝ × ℝ × C(ℝ≥0, ℝ)) ↦ q.2.2 t) (fun q ↦ q.1) (fun q ↦ q.2.1) q

private lemma hitTop_le_iff (a b : ℝ) (w : C(ℝ≥0, ℝ)) (u : ℝ≥0) :
    hitTop (a, b, w) ≤ u ↔ ∃ s ≤ u, w s = a ∨ w s = b := by
  let S : Set ℝ≥0 := {s | w s = a ∨ w s = b}
  have hS : IsClosed S := (isClosed_eq w.continuous continuous_const).union (isClosed_eq w.continuous continuous_const)
  have e : hitTop (a, b, w) = sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' S) := rfl
  constructor
  · intro h
    have hne : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [e, hne, Set.image_empty, sInf_empty] at h
      exact (WithTop.coe_lt_top u).not_ge h
    rw [e, ← WithTop.coe_sInf' hne (OrderBot.bddBelow S)] at h
    exact ⟨sInf S, WithTop.coe_le_coe.1 h, hS.csInf_mem hne (OrderBot.bddBelow S)⟩
  · rintro ⟨s, hs, h⟩
    exact (sInf_le ⟨s, h, rfl⟩ : hitTop (a, b, w) ≤ s).trans (WithTop.coe_le_coe.2 hs)

private lemma hitTop_ne_top (p : CenteredPair) (w : GoodPath) : hitTop (p.1.1, p.1.2, w.1) ≠ ⊤ := by
  obtain ⟨t, ht⟩ := w.2.below p.1.1
  have hz : (0 : ℝ≥0) ≤ t := zero_le
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc' hz w.1.continuous.continuousOn
    (show p.1.1 ∈ Set.Icc (w.1 t) (w.1 0) from ⟨ht.le, by rw [w.2.zero]; exact p.2.1⟩)
  exact ne_top_of_le_ne_top WithTop.coe_ne_top ((hitTop_le_iff _ _ _ u).2 ⟨u, le_rfl, Or.inl hu⟩)

/-- The first time at which the path hits one of the two points, as a finite time. -/
@[irreducible] private noncomputable def hit (p : CenteredPair) (w : GoodPath) : ℝ≥0 := (hitTop (p.1.1, p.1.2, w.1)).untopD 0

private lemma coe_hit (p : CenteredPair) (w : GoodPath) : (hit p w : WithTop ℝ≥0) = hitTop (p.1.1, p.1.2, w.1) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hitTop_ne_top p w)
  rw [hit, ← hr]
  rfl

private lemma measurable_hit : Measurable fun q : CenteredPair × GoodPath ↦ hit q.1 q.2 := by
  have h : Measurable fun q : CenteredPair × GoodPath ↦ (q.1.1.1, q.1.1.2, q.2.1) := by fun_prop
  unfold hit
  exact (measurable_pairHittingTime_path.comp h).untopD 0

/-- The increments of the path after the time `u`. -/
private def shiftGood (u : ℝ≥0) (w : GoodPath) : GoodPath :=
  ⟨⟨fun s ↦ w.1 (u + s) - w.1 u, by fun_prop⟩, by
    have hbdd := isCompact_Icc (a := (0 : ℝ≥0)) (b := u) |>.image w.1.continuous
    refine ⟨by simp, fun c ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨M, hM⟩ := hbdd.bddAbove
      obtain ⟨t, ht⟩ := w.2.above (max M (c + w.1 u))
      have hut : u ≤ t := by
        by_contra! h
        exact (((le_max_left _ _).trans_lt ht).trans_le (hM ⟨t, ⟨zero_le, h.le⟩, rfl⟩)).false
      refine ⟨t - u, ?_⟩
      change c < w.1 (u + (t - u)) - w.1 u
      rw [add_tsub_cancel_of_le hut]
      linarith [(le_max_right _ _).trans_lt ht]
    · obtain ⟨M, hM⟩ := hbdd.bddBelow
      obtain ⟨t, ht⟩ := w.2.below (min M (c + w.1 u))
      have hut : u ≤ t := by
        by_contra! h
        exact ((ht.trans_le (min_le_left _ _)).trans_le (hM ⟨t, ⟨zero_le, h.le⟩, rfl⟩)).false
      refine ⟨t - u, ?_⟩
      change w.1 (u + (t - u)) - w.1 u < c
      rw [add_tsub_cancel_of_le hut]
      linarith [ht.trans_le (min_le_right _ _)]⟩

private lemma measurable_eval_path {α : Type*} {𝓖 : MeasurableSpace α} {f : α → C(ℝ≥0, ℝ)} {g : α → ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x ↦ f x (g x) :=
  continuous_eval.measurable.comp (hf.prodMk hg)

private lemma measurable_shiftGood : Measurable fun q : ℝ≥0 × GoodPath ↦ shiftGood q.1 q.2 := by
  refine Measurable.subtype_mk (ContinuousMap.measurable_iff_eval.2 fun t ↦ ?_)
  have h : Measurable fun q : ℝ≥0 × GoodPath ↦ q.2.1 := by fun_prop
  exact (measurable_eval_path h (measurable_fst.add_const t)).sub (measurable_eval_path h measurable_fst)

/-- The σ-field of the good paths is generated by the evaluations. -/
private lemma comap_path_eq : MeasurableSpace.comap (fun (w : GoodPath) (t : ℝ≥0) ↦ w.1 t) inferInstance =
    (inferInstance : MeasurableSpace GoodPath) := by
  refine le_antisymm (Measurable.comap_le ?_) ?_
  · exact measurable_pi_iff.2 fun t ↦ (ContinuousMap.measurable_eval t).comp measurable_subtype_coe
  · have h : Measurable[MeasurableSpace.comap (fun (w : GoodPath) (t : ℝ≥0) ↦ w.1 t) inferInstance]
        (Subtype.val : GoodPath → C(ℝ≥0, ℝ)) :=
      measurable_continuousMap_of_eval (𝓖 := MeasurableSpace.comap (fun (w : GoodPath) (t : ℝ≥0) ↦ w.1 t) inferInstance) fun t ↦
        (measurable_pi_apply t).comp (comap_measurable fun (w : GoodPath) (t : ℝ≥0) ↦ w.1 t)
    exact measurable_iff_comap_le.1 h

private lemma measurable_pathEval : Measurable fun (w : GoodPath) (t : ℝ≥0) ↦ w.1 t :=
  measurable_pi_iff.2 fun t ↦ (ContinuousMap.measurable_eval t).comp measurable_subtype_coe

private lemma goodPath_measure_ext {ν₁ ν₂ : Measure GoodPath}
    (h : ν₁.map (fun (w : GoodPath) (t : ℝ≥0) ↦ w.1 t) = ν₂.map fun (w : GoodPath) (t : ℝ≥0) ↦ w.1 t) : ν₁ = ν₂ := by
  refine Measure.ext fun A hA ↦ ?_
  have hA' : MeasurableSet[MeasurableSpace.comap (fun (w : GoodPath) (t : ℝ≥0) ↦ w.1 t) inferInstance] A := by
    rw [comap_path_eq]
    exact hA
  obtain ⟨C, hC, rfl⟩ := hA'
  rw [← Measure.map_apply measurable_pathEval hC, h, Measure.map_apply measurable_pathEval hC]

/-- A process with continuous paths is a Brownian motion for an image measure iff the composed
process is one. -/
private lemma isBrownianReal_map_iff {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {W : Ω → Ω'}
    (hW : Measurable W) {B : ℝ≥0 → Ω' → ℝ} (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω) :
    IsBrownianReal B (P.map W) ↔ IsBrownianReal (fun t ω ↦ B t (W ω)) P := by
  have hr (I : Finset ℝ≥0) : Measurable fun ω ↦ I.restrict (B · ω) := measurable_pi_iff.2 fun i ↦ hBm i.1
  constructor
  · intro h
    refine ⟨⟨fun I ↦ ⟨((hr I).comp hW).aemeasurable, ?_⟩⟩, ae_of_all _ fun ω ↦ hBc _⟩
    rw [← (h.toIsPreBrownianReal.hasLaw I).map_eq, Measure.map_map (hr I) hW]
    rfl
  · intro h
    refine ⟨⟨fun I ↦ ⟨(hr I).aemeasurable, ?_⟩⟩, ae_of_all _ hBc⟩
    rw [Measure.map_map (hr I) hW]
    exact (h.toIsPreBrownianReal.hasLaw I).map_eq

/-- There is a Brownian motion all of whose paths are good. -/
private lemma exists_measure_goodPath :
    ∃ ν : Measure GoodPath, IsProbabilityMeasure ν ∧ IsBrownianReal (fun t (w : GoodPath) ↦ w.1 t) ν := by
  classical
  obtain ⟨Ω, m, P, B, hP, -, hB0, hstat, hind, hlaw, hholder⟩ := Kallenberg.Internal.Brownian.exists_brownianMotion
  have hB : IsBrownianReal B P :=
    (Kallenberg.Internal.Brownian.isBrownianReal_iff (B := B) (P := P)).2 ⟨ae_of_all P hB0, hstat, hind, hlaw, hholder⟩
  obtain ⟨Y, hYm, hYc, hY0, hYB⟩ := Kallenberg.Internal.Brownian.exists_continuous_modification hB
  let V : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ Y t ω, hYc ω⟩
  have hV : Measurable V := ContinuousMap.measurable_iff_eval.2 hYm
  have hgood : ∀ᵐ ω ∂P, IsGoodPath (V ω) := by
    filter_upwards [hYB, ae_forall_exists_gt hB, ae_forall_exists_gt hB.neg] with ω h1 h2 h3
    refine ⟨hY0 ω, fun c ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨t, ht⟩ := h2 c
      exact ⟨t, ht.trans_eq (h1 t).symm⟩
    · obtain ⟨t, ht⟩ := h3 (-c)
      refine ⟨t, (h1 t).trans_lt ?_⟩
      have ht' : -c < -B t ω := ht
      linarith
  obtain ⟨ω₀, hω₀⟩ := hgood.exists
  let N := toMeasurable P {ω | ¬ IsGoodPath (V ω)}
  have hN : P N = 0 := (measure_toMeasurable _).trans (ae_iff.1 hgood)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  let W : Ω → GoodPath := fun ω ↦ ⟨if ω ∈ N then V ω₀ else V ω, by
    by_cases h : ω ∈ N
    · rw [ite_eq_left h]
      exact hω₀
    · rw [ite_eq_right h]
      by_contra h'
      exact h (subset_toMeasurable _ _ h')⟩
  have hW : Measurable W := (Measurable.ite hNm measurable_const hV).subtype_mk
  refine ⟨P.map W, (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 hP, ?_⟩
  refine (isBrownianReal_map_iff hW (fun t ↦ (ContinuousMap.measurable_eval t).comp measurable_subtype_coe)
    fun w ↦ w.1.continuous).2 ?_
  refine ⟨hB.toIsPreBrownianReal.congr fun t ↦ ?_, ae_of_all _ fun ω ↦ (W ω).1.continuous⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN, hYB] with ω h1 h2
  have e : (W ω).1 = V ω := ite_eq_right h1
  change B t ω = (W ω).1 t
  rw [e]
  exact (h2 t).symm

end PathSpace

/-! ### One step of the embedding -/

section Step

private abbrev Stage : Type := GoodPath × (ℕ → CenteredPair)

/-- The first time at which the path hits the first pair. -/
private noncomputable def firstTime (x : Stage) : ℝ≥0 := hit (x.2 0) x.1

/-- The first hitting time, and the value at this time. -/
private noncomputable def firstStep (x : Stage) : ℝ≥0 × ℝ := (firstTime x, x.1.1 (firstTime x))

/-- The increments of the path after the first hitting time, and the other pairs. -/
private noncomputable def restart (x : Stage) : Stage := (shiftGood (firstTime x) x.1, fun k ↦ x.2 (k + 1))

private lemma measurable_firstTime : Measurable firstTime := by
  have h : Measurable fun x : Stage ↦ (x.2 0, x.1) := ((measurable_pi_apply 0).comp measurable_snd).prodMk measurable_fst
  unfold firstTime
  exact measurable_hit.comp h

private lemma measurable_firstStep : Measurable firstStep := by
  have h : Measurable fun x : Stage ↦ x.1.1 := measurable_subtype_coe.comp measurable_fst
  unfold firstStep
  exact measurable_firstTime.prodMk (measurable_eval_path h measurable_firstTime)

private lemma measurable_restart : Measurable restart := by
  have h : Measurable fun (x : Stage) (k : ℕ) ↦ x.2 (k + 1) :=
    measurable_pi_iff.2 fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_snd
  unfold restart
  exact (measurable_shiftGood.comp (measurable_firstTime.prodMk measurable_fst)).prodMk h

private lemma pairHittingTime_eq_firstTime :
    pairHittingTime (fun t (x : Stage) ↦ x.1.1 t) (fun x ↦ (x.2 0).1.1) (fun x ↦ (x.2 0).1.2) =
      fun x ↦ (firstTime x : WithTop ℝ≥0) :=
  funext fun x ↦ (coe_hit (x.2 0) x.1).symm

/-- In an i.i.d. sequence, the first variable is independent of the others. -/
private lemma indepFun_zero_succ {E : Type*} [MeasurableSpace E] (κ : Measure E) [IsProbabilityMeasure κ] :
    IndepFun (fun p : ℕ → E ↦ p 0) (fun p k ↦ p (k + 1)) (Measure.infinitePi fun _ : ℕ ↦ κ) := by
  have h : iIndepFun (fun (k : ℕ) (p : ℕ → E) ↦ p k) (Measure.infinitePi fun _ : ℕ ↦ κ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ κ) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hd : Disjoint ({0} : Set ℕ) (Set.Ici 1) := by
    rw [Set.disjoint_singleton_left]
    simp
  have h' := indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le) h.iIndep hd
  have hle : MeasurableSpace.comap (fun (p : ℕ → E) (k : ℕ) ↦ p (k + 1)) inferInstance ≤
      ⨆ i ∈ Set.Ici 1, MeasurableSpace.comap (fun p : ℕ → E ↦ p i) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le (f := fun (i : ℕ) (_ : i ∈ Set.Ici 1) ↦ MeasurableSpace.comap (fun p : ℕ → E ↦ p i) inferInstance)
      (k + 1) (by simp) le_rfl
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right h' hle) (le_iSup₂_of_le 0 rfl le_rfl)

/-- For a random element and an independent i.i.d. sequence, the element and the first variable of
the sequence are independent of the other variables, which form an i.i.d. sequence with the same
law. -/
private lemma indepFun_first_rest {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Measure F) [IsProbabilityMeasure κ] :
    IndepFun (fun x : E × (ℕ → F) ↦ (x.1, x.2 0)) (fun x k ↦ x.2 (k + 1)) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) ∧
      (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)).map (fun x k ↦ x.2 (k + 1)) = Measure.infinitePi fun _ : ℕ ↦ κ := by
  have h0 : Measurable fun p : ℕ → F ↦ p 0 := measurable_pi_apply 0
  have hshift : Measurable fun (p : ℕ → F) (k : ℕ) ↦ p (k + 1) := measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)
  have h12 : IndepFun (Prod.fst : E × (ℕ → F) → E) (Prod.snd : E × (ℕ → F) → ℕ → F) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hsnd : MeasurePreserving (Prod.snd : E × (ℕ → F) → ℕ → F) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ))
      (Measure.infinitePi fun _ : ℕ ↦ κ) := measurePreserving_snd
  have hp0 : IndepFun (fun x : E × (ℕ → F) ↦ x.2 0) (fun x k ↦ x.2 (k + 1)) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) := by
    have h := indepFun_zero_succ κ
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
    intro s t hs ht
    have h' := h s t hs ht
    rw [← hsnd.measure_preimage ((h0 hs).inter (hshift ht)).nullMeasurableSet,
      ← hsnd.measure_preimage (h0 hs).nullMeasurableSet, ← hsnd.measure_preimage (hshift ht).nullMeasurableSet] at h'
    exact h'
  constructor
  · exact indepFun_prodMk_left_of_indepFun_prodMk measurable_fst (h0.comp measurable_snd) (hshift.comp measurable_snd)
      (h12.comp measurable_id (h0.prodMk hshift)) hp0
  · refine (Measure.map_map hshift measurable_snd).symm.trans ?_
    rw [hsnd.map_eq]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ κ) (f := fun k ↦ k + 1) (add_left_injective 1)

private lemma isBrownianReal_stage {ν : Measure GoodPath} {κ : Measure CenteredPair} [IsProbabilityMeasure κ]
    (hν : IsBrownianReal (fun t (w : GoodPath) ↦ w.1 t) ν) :
    IsBrownianReal (fun t (x : Stage) ↦ x.1.1 t) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) := by
  have : IsProbabilityMeasure ν := hν.isGaussianProcess.isProbabilityMeasure
  refine (isBrownianReal_map_iff (W := (Prod.fst : Stage → GoodPath)) measurable_fst
    (fun t ↦ (ContinuousMap.measurable_eval t).comp measurable_subtype_coe) fun w ↦ w.1.continuous).1 ?_
  rw [measurePreserving_fst.map_eq]
  exact hν

/-- The path after the first hitting time is independent of this time and of the value then, and has
the law of the original path; the law of the first value, and the first two moments of the first
time. -/
private theorem shiftGood_firstTime_properties {ν : Measure GoodPath} {κ : Measure CenteredPair} [IsProbabilityMeasure κ]
    (hν : IsBrownianReal (fun t (w : GoodPath) ↦ w.1 t) ν) {μ : Measure ℝ}
    (hμ : (κ.map Subtype.val).bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2) = μ) :
    IndepFun (fun x : Stage ↦ shiftGood (firstTime x) x.1) firstStep (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) ∧
      (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)).map (fun x : Stage ↦ shiftGood (firstTime x) x.1) = ν ∧
        HasLaw (fun x ↦ (firstStep x).2) μ (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) ∧
          ∫⁻ x, ((firstStep x).1 : ℝ≥0∞) ∂(ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) = ∫⁻ y, ‖y‖ₑ ^ 2 ∂μ ∧
            ∫⁻ x, ((firstStep x).1 : ℝ≥0∞) ^ 2 ∂(ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) ≤ 4 * ∫⁻ y, ‖y‖ₑ ^ 4 ∂μ := by
  have : IsProbabilityMeasure ν := hν.isGaussianProcess.isProbabilityMeasure
  set π : Measure (ℕ → CenteredPair) := Measure.infinitePi fun _ : ℕ ↦ κ with hπ
  set Q : Measure Stage := ν.prod π with hQ
  let B : ℝ≥0 → Stage → ℝ := fun t x ↦ x.1.1 t
  let α : Stage → ℝ := fun x ↦ (x.2 0).1.1
  let β : Stage → ℝ := fun x ↦ (x.2 0).1.2
  have hB : IsBrownianReal B Q := isBrownianReal_stage hν
  have hBc (x : Stage) : Continuous fun t ↦ B t x := x.1.1.continuous
  have hBp : Measurable fun (x : Stage) (t : ℝ≥0) ↦ B t x := measurable_pathEval.comp measurable_fst
  have hBm (t : ℝ≥0) : Measurable (B t) := (measurable_pi_apply t).comp hBp
  have hαβm : Measurable fun x : Stage ↦ (α x, β x) := by
    have h : Measurable fun x : Stage ↦ (x.2 0).1 :=
      measurable_subtype_coe.comp ((measurable_pi_apply 0).comp measurable_snd)
    exact h
  have h12 : IndepFun (Prod.fst : Stage → GoodPath) (Prod.snd : Stage → ℕ → CenteredPair) Q :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hαβ : HasLaw (fun x ↦ (α x, β x)) (κ.map Subtype.val) Q := by
    refine ⟨hαβm.aemeasurable, ?_⟩
    have e : (fun x : Stage ↦ (α x, β x)) = (Subtype.val ∘ fun p : ℕ → CenteredPair ↦ p 0) ∘ Prod.snd := rfl
    have h0 : Measurable fun p : ℕ → CenteredPair ↦ p 0 := measurable_pi_apply 0
    rw [e, ← Measure.map_map (measurable_subtype_coe.comp h0) measurable_snd, measurePreserving_snd.map_eq,
      ← Measure.map_map measurable_subtype_coe h0, hπ, Measure.infinitePi_map_eval]
  have hindep : IndepFun (fun x ↦ (α x, β x)) (fun x t ↦ B t x) Q := by
    have hf : Measurable fun p : ℕ → CenteredPair ↦ (p 0).1 := measurable_subtype_coe.comp (measurable_pi_apply 0)
    exact h12.symm.comp hf measurable_pathEval
  have hκ : (κ.map Subtype.val) (Set.Iic (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_Iic.prod measurableSet_Ici).compl]
    have e : (Subtype.val : CenteredPair → ℝ × ℝ) ⁻¹' (Set.Iic (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp ↦ hp ⟨p.2.1, p.2.2⟩
    rw [e, measure_empty]
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Stage) :=
    { seq := fun t ↦ MeasurableSpace.comap (fun x ↦ (α x, β x)) inferInstance ⊔
        ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance
      mono' := fun s t hst ↦ sup_le_sup_left (iSup₂_le fun u hu ↦
        le_iSup₂_of_le (f := fun u (_ : u ≤ t) ↦ MeasurableSpace.comap (B u) inferInstance) u (hu.trans hst) le_rfl) _
      le' := fun t ↦ sup_le hαβm.comap_le (iSup₂_le fun s _ ↦ (hBm s).comap_le) }
  obtain ⟨hBF, -, hlaw, h2, h4⟩ := hasLaw_stoppedValue_pairHittingTime (𝓕 := 𝓖) hB hαβ hindep hκ hμ fun t ↦ rfl
  have hτ : IsStoppingTime 𝓖 (pairHittingTime B α β) := isStoppingTime_pairHittingTime hBc fun t ↦ rfl
  have eT : pairHittingTime B α β = fun x ↦ (firstTime x : WithTop ℝ≥0) := pairHittingTime_eq_firstTime
  rw [eT] at hlaw h2 h4 hτ
  have hw : IsWeaklyOptional 𝓖 fun x ↦ (firstTime x : WithTop ℝ≥0) := fun t _ ↦ hτ.measurableSet_lt t
  have hle : hτ.measurableSpace ≤ hw.rightSpace := by
    intro A hA
    rw [(Kallenberg.rightSpace_eq hw).1, (Kallenberg.rightSpace_eq hw).2]
    refine ⟨hτ.measurableSpace_le A hA, fun t _ ↦ ?_⟩
    have e : A ∩ {x | (firstTime x : WithTop ℝ≥0) < t} =
        A ∩ {x | (firstTime x : WithTop ℝ≥0) ≤ t} ∩ {x | (firstTime x : WithTop ℝ≥0) < t} := by
      ext x
      exact ⟨fun h ↦ ⟨⟨h.1, (show (firstTime x : WithTop ℝ≥0) < t from h.2).le⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [e]
    exact MeasurableSet.inter (hA.2 t) (hτ.measurableSet_lt t)
  have hprog : IsStronglyProgressive 𝓖 B :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t ↦ (hBF.hasIndepFutureIncrements.adapted t).stronglyMeasurable) hBc
  have hstep : Measurable[hτ.measurableSpace] firstStep :=
    Measurable.prodMk (hτ.measurable.untopD 0) (measurable_stoppedValue hprog hτ)
  -- the strong Markov property
  obtain ⟨hid, hind⟩ := strongMarkov_real hB hBF.hasIndepFutureIncrements hw
  let R : Stage → GoodPath := fun x ↦ shiftGood (firstTime x) x.1
  have hR : Measurable R := measurable_shiftGood.comp (measurable_firstTime.prodMk measurable_fst)
  have h1 : IndepFun R firstStep Q := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind ?_) (hstep.comap_le.trans hle)
    have e : (Subtype.instMeasurableSpace : MeasurableSpace GoodPath) =
        MeasurableSpace.comap (fun (w : GoodPath) (t : ℝ≥0) ↦ w.1 t) inferInstance := comap_path_eq.symm
    rw [e, MeasurableSpace.comap_comp]
    exact le_rfl
  have hRlaw : Q.map R = ν := by
    refine goodPath_measure_ext ?_
    rw [Measure.map_map measurable_pathEval hR]
    refine hid.map_eq.symm.trans ?_
    have e : (fun (x : Stage) (t : ℝ≥0) ↦ B t x) = (fun (w : GoodPath) (t : ℝ≥0) ↦ w.1 t) ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map measurable_pathEval measurable_fst, measurePreserving_fst.map_eq]
  exact ⟨h1, hRlaw, hlaw, h2, h4⟩

/-- One step of the embedding: the restarted path and pairs have the same law as the original ones,
and are independent of the first time and value. -/
private theorem measurePreserving_restart {ν : Measure GoodPath} {κ : Measure CenteredPair} [IsProbabilityMeasure κ]
    (hν : IsBrownianReal (fun t (w : GoodPath) ↦ w.1 t) ν) :
    MeasurePreserving restart (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) ∧
      IndepFun firstStep restart (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) := by
  have : IsProbabilityMeasure ν := hν.isGaussianProcess.isProbabilityMeasure
  obtain ⟨h1, hRlaw, -⟩ := shiftGood_firstTime_properties (κ := κ) hν rfl
  obtain ⟨hXp, hrlaw⟩ := indepFun_first_rest ν κ
  have hR : Measurable fun x : Stage ↦ shiftGood (firstTime x) x.1 :=
    measurable_shiftGood.comp (measurable_firstTime.prodMk measurable_fst)
  have hr : Measurable fun (x : Stage) (k : ℕ) ↦ x.2 (k + 1) :=
    measurable_pi_iff.2 fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_snd
  have hfun : Measurable fun q : GoodPath × CenteredPair ↦ (shiftGood (hit q.2 q.1) q.1, (hit q.2 q.1, q.1.1 (hit q.2 q.1))) := by
    have hh : Measurable fun q : GoodPath × CenteredPair ↦ hit q.2 q.1 := measurable_hit.comp measurable_swap
    have hv : Measurable fun q : GoodPath × CenteredPair ↦ q.1.1 := measurable_subtype_coe.comp measurable_fst
    exact (measurable_shiftGood.comp (hh.prodMk measurable_fst)).prodMk (hh.prodMk (measurable_eval_path hv hh))
  have hall : IndepFun (fun x : Stage ↦ (shiftGood (firstTime x) x.1, firstStep x)) (fun x k ↦ x.2 (k + 1))
      (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) := hXp.comp hfun measurable_id
  have hRr := hall.comp measurable_fst measurable_id
  refine ⟨⟨measurable_restart, ?_⟩, ?_⟩
  · have h := (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hr.aemeasurable).1 hRr
    rw [hRlaw, hrlaw] at h
    exact h
  · have h := indepFun_prodMk_left_of_indepFun_prodMk hr hR measurable_firstStep hall.symm h1
    exact (h.comp measurable_swap measurable_id).symm

end Step

/-! ### The successive hitting times -/

section Times

/-- The successive hitting times: `τ (n + 1)` is the first time after `τ n` at which the path has
moved from its value at `τ n` by one of the two numbers of the `n`-th pair. -/
private noncomputable def embedTime (n : ℕ) (x : Stage) : ℝ≥0 := ∑ k ∈ Finset.range n, firstTime (restart^[k] x)

private lemma embedTime_succ (n : ℕ) (x : Stage) : embedTime (n + 1) x = embedTime n x + firstTime (restart^[n] x) :=
  Finset.sum_range_succ _ _

/-- The `n`-th restarted path consists of the increments of the path after `τ n`, and the first `n`
pairs are dropped. -/
private lemma iterate_restart (n : ℕ) (x : Stage) :
    (∀ s, (restart^[n] x).1.1 s = x.1.1 (embedTime n x + s) - x.1.1 (embedTime n x)) ∧ ∀ k, (restart^[n] x).2 k = x.2 (k + n) := by
  induction n with
  | zero =>
    have e : embedTime 0 x = 0 := Finset.sum_range_zero _
    refine ⟨fun s ↦ ?_, fun k ↦ rfl⟩
    rw [e, zero_add, x.1.2.zero, sub_zero]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', embedTime_succ]
    refine ⟨fun s ↦ ?_, fun k ↦ ?_⟩
    · change (restart^[n] x).1.1 (firstTime (restart^[n] x) + s) - (restart^[n] x).1.1 (firstTime (restart^[n] x)) = _
      rw [ih.1, ih.1, add_assoc]
      ring
    · change (restart^[n] x).2 (k + 1) = _
      rw [ih.2, add_assoc, add_comm 1 n]

/-- The value of the path at `τ n` is the sum of the first values of the restarted paths. -/
private lemma eval_embedTime (n : ℕ) (x : Stage) :
    x.1.1 (embedTime n x) = ∑ k ∈ Finset.range n, (firstStep (restart^[k] x)).2 := by
  induction n with
  | zero =>
    have e : embedTime 0 x = 0 := Finset.sum_range_zero _
    rw [e, x.1.2.zero, Finset.sum_range_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, embedTime_succ]
    change _ = _ + (restart^[n] x).1.1 (firstTime (restart^[n] x))
    rw [(iterate_restart n x).1]
    ring

/-- The filtration generated by all the pairs and by the path up to time `t`. -/
private def stageFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Stage) where
  seq t := MeasurableSpace.comap (Prod.snd : Stage → ℕ → CenteredPair) inferInstance ⊔
    ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (fun x : Stage ↦ x.1.1 s) inferInstance
  mono' _ t hst := sup_le_sup_left (iSup₂_le fun u hu ↦
    le_iSup₂_of_le (f := fun u (_ : u ≤ t) ↦ MeasurableSpace.comap (fun x : Stage ↦ x.1.1 u) inferInstance) u (hu.trans hst) le_rfl) _
  le' _ := sup_le measurable_snd.comap_le
    (iSup₂_le fun s _ ↦ (((measurable_pi_apply s).comp measurable_pathEval).comp measurable_fst).comap_le)

private lemma measurable_eval_stageFiltration {s t : ℝ≥0} (hst : s ≤ t) : Measurable[stageFiltration t] fun x : Stage ↦ x.1.1 s :=
  (comap_measurable fun x : Stage ↦ x.1.1 s).mono ((le_iSup₂_of_le
    (f := fun u (_ : u ≤ t) ↦ MeasurableSpace.comap (fun x : Stage ↦ x.1.1 u) inferInstance) s hst le_rfl).trans le_sup_right) le_rfl

private lemma measurable_pair_stageFiltration (n : ℕ) (t : ℝ≥0) : Measurable[stageFiltration t] fun x : Stage ↦ (x.2 n).1 :=
  have h : Measurable[stageFiltration t] (Prod.snd : Stage → ℕ → CenteredPair) := (comap_measurable _).mono le_sup_left le_rfl
  have h' : Measurable fun p : ℕ → CenteredPair ↦ (p n).1 := measurable_subtype_coe.comp (measurable_pi_apply n)
  h'.comp h

private lemma measurable_nnreal_of_Iic {α : Type*} {𝓖 : MeasurableSpace α} {f : α → ℝ≥0} (h : ∀ s, MeasurableSet (f ⁻¹' Set.Iic s)) :
    Measurable f :=
  measurable_of_Iic h

/-- The event that the increments of a random path after a random time hit a random pair before a
random time is measurable, for any σ-field for which these elements are. -/
private lemma measurableSet_hitTop_le {α : Type*} {𝓖 : MeasurableSpace α} {p : α → ℝ × ℝ} {v : α → C(ℝ≥0, ℝ)} {σ u : α → ℝ≥0}
    (hp : Measurable p) (hv : Measurable v) (hσ : Measurable σ) (hu : Measurable u) :
    MeasurableSet {x | hitTop ((p x).1, (p x).2, ⟨fun s ↦ v x (σ x + s) - v x (σ x), by fun_prop⟩) ≤ (u x : WithTop ℝ≥0)} := by
  have hw : Measurable fun x ↦ (⟨fun s ↦ v x (σ x + s) - v x (σ x), by fun_prop⟩ : C(ℝ≥0, ℝ)) :=
    ContinuousMap.measurable_iff_eval.2 fun s ↦ (measurable_eval_path hv (hσ.add_const s)).sub (measurable_eval_path hv hσ)
  exact measurableSet_le
    (measurable_pairHittingTime_path.comp ((measurable_fst.comp hp).prodMk ((measurable_snd.comp hp).prodMk hw))) hu.withTop_coe

private lemma firstTime_le_iff (y : Stage) (u : ℝ≥0) : firstTime y ≤ u ↔ ∃ s ≤ u, y.1.1 s = (y.2 0).1.1 ∨ y.1.1 s = (y.2 0).1.2 := by
  rw [← hitTop_le_iff, ← WithTop.coe_le_coe]
  unfold firstTime
  rw [coe_hit]

/-- The successive hitting times are optional for the filtration generated by all the pairs and by
the path. -/
private theorem isStoppingTime_embedTime (n : ℕ) : IsStoppingTime stageFiltration fun x ↦ (embedTime n x : WithTop ℝ≥0) := by
  induction n with
  | zero =>
    intro t
    have e : {x : Stage | (embedTime 0 x : WithTop ℝ≥0) ≤ t} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ WithTop.coe_le_coe.2 ((Finset.sum_range_zero _).trans_le zero_le)
    rw [e]
    exact MeasurableSet.univ
  | succ n ih =>
    intro t
    let v : Stage → C(ℝ≥0, ℝ) := fun x ↦ ⟨fun s ↦ x.1.1 (min s t), by fun_prop⟩
    let σ : Stage → ℝ≥0 := fun x ↦ min (embedTime n x) t
    have hv : Measurable[stageFiltration t] v :=
      measurable_continuousMap_of_eval (𝓖 := stageFiltration t) fun s ↦ measurable_eval_stageFiltration (min_le_right s t)
    have hσ : Measurable[stageFiltration t] σ := by
      refine measurable_nnreal_of_Iic (𝓖 := stageFiltration t) fun s ↦ ?_
      rcases le_total t s with h | h
      · have e : σ ⁻¹' Set.Iic s = Set.univ := Set.eq_univ_of_forall fun x ↦ (min_le_right _ _).trans h
        rw [e]
        exact MeasurableSet.univ
      · rcases h.eq_or_lt with rfl | h
        · have e : σ ⁻¹' Set.Iic s = Set.univ := Set.eq_univ_of_forall fun x ↦ min_le_right _ _
          rw [e]
          exact MeasurableSet.univ
        · have e : σ ⁻¹' Set.Iic s = {x : Stage | (embedTime n x : WithTop ℝ≥0) ≤ s} := by
            ext x
            simp only [σ, Set.mem_preimage, Set.mem_Iic, min_le_iff, h.not_ge, or_false, Set.mem_ofPred_eq, WithTop.coe_le_coe]
          rw [e]
          exact stageFiltration.mono h.le _ (ih s)
    have hset : {x : Stage | (embedTime (n + 1) x : WithTop ℝ≥0) ≤ t} = {x : Stage | (embedTime n x : WithTop ℝ≥0) ≤ t} ∩
        {x | hitTop ((x.2 n).1.1, (x.2 n).1.2, ⟨fun s ↦ v x (σ x + s) - v x (σ x), by fun_prop⟩) ≤ ((t - σ x : ℝ≥0) : WithTop ℝ≥0)} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_le_coe, hitTop_le_iff, embedTime_succ]
      have key (h : embedTime n x ≤ t) : firstTime (restart^[n] x) ≤ t - embedTime n x ↔
          ∃ s ≤ t - σ x, v x (σ x + s) - v x (σ x) = (x.2 n).1.1 ∨ v x (σ x + s) - v x (σ x) = (x.2 n).1.2 := by
        have eσ : σ x = embedTime n x := min_eq_left h
        rw [firstTime_le_iff, eσ, (iterate_restart n x).2 0, zero_add]
        refine exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
        have hs' : embedTime n x + s ≤ t := by
          have h1 := add_le_add_right hs (embedTime n x)
          rwa [add_tsub_cancel_of_le h] at h1
        have e1 : v x (embedTime n x + s) = x.1.1 (embedTime n x + s) := congrArg x.1.1 (min_eq_left hs')
        have e2 : v x (embedTime n x) = x.1.1 (embedTime n x) := congrArg x.1.1 (min_eq_left h)
        rw [(iterate_restart n x).1, e1, e2]
      constructor
      · intro h
        have h1 : embedTime n x ≤ t := le_self_add.trans h
        exact ⟨h1, (key h1).1 (le_tsub_of_add_le_left h)⟩
      · rintro ⟨h1, h2⟩
        have h3 := add_le_add_right ((key h1).2 h2) (embedTime n x)
        rwa [add_tsub_cancel_of_le h1] at h3
    rw [hset]
    refine MeasurableSet.inter (ih t) ?_
    exact measurableSet_hitTop_le (𝓖 := stageFiltration t) (measurable_pair_stageFiltration n t) hv hσ (hσ.const_sub t)

end Times

/-! ### The embedding -/

/-- A law on the pairs `(a, b)` that is carried by `(-∞, 0] × [0, ∞)` comes from a law on the
subtype. -/
private lemma exists_measure_centeredPair {κ : Measure (ℝ × ℝ)} [IsProbabilityMeasure κ]
    (h : κ (Set.Iic 0 ×ˢ Set.Ici 0)ᶜ = 0) :
    ∃ κ' : Measure CenteredPair, IsProbabilityMeasure κ' ∧ κ'.map Subtype.val = κ := by
  let c : ℝ × ℝ → CenteredPair := fun p ↦ ⟨(min p.1 0, max p.2 0), min_le_right _ _, le_max_right _ _⟩
  have hc : Measurable c :=
    ((measurable_fst.min measurable_const).prodMk (measurable_snd.max measurable_const)).subtype_mk
  refine ⟨κ.map c, (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance, ?_⟩
  rw [Measure.map_map measurable_subtype_coe hc]
  have e : Subtype.val ∘ c =ᵐ[κ] id := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with p hp
    have hp' := not_not.1 hp
    exact Prod.ext (min_eq_left hp'.1) (max_eq_left hp'.2)
  rw [Measure.map_congr e, Measure.map_id]

/-- [kallenberg2021], Theorem 22.1 (Skorohod): let `ξ 0, ξ 1, …` be i.i.d. with mean `0`, and
`X n = ∑_{k < n} ξ k`. On some probability space there is a Brownian motion `B` with optional times
`0 = τ 0 ≤ τ 1 ≤ ⋯`, for one filtration, such that the sequence `B (τ n)` has the law of `X`, the
differences `τ (n + 1) - τ n` are i.i.d., and their first two moments satisfy `E Δτ = E ξ²` and
`E (Δτ)² ≤ 4 E ξ⁴`. The moments are in `[0, ∞]`. -/
theorem exists_isBrownianWithOptionalTimes_identDistrib_sum_range {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (hint : Integrable (ξ 0) P) (hmean : ∫ ω, ξ 0 ω ∂P = 0) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓕 : Filtration ℝ≥0 m') (B : ℝ≥0 → Ω' → ℝ) (τ : ℕ → Ω' → ℝ≥0),
      IsProbabilityMeasure P' ∧ IsBrownianWithOptionalTimes 𝓕 P' B τ ∧
        IdentDistrib (fun ω n ↦ B (τ n ω) ω) (fun ω n ↦ ∑ k ∈ Finset.range n, ξ k ω) P' P ∧
          iIndepFun (fun n ω ↦ τ (n + 1) ω - τ n ω) P' ∧
            (∀ n, IdentDistrib (fun ω ↦ τ (n + 1) ω - τ n ω) (fun ω ↦ τ 1 ω - τ 0 ω) P' P') ∧
              (∀ n, ∫⁻ ω, ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) ∂P' = ∫⁻ ω, ‖ξ 0 ω‖ₑ ^ 2 ∂P) ∧
                ∀ n, ∫⁻ ω, ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P' ≤ 4 * ∫⁻ ω, ‖ξ 0 ω‖ₑ ^ 4 ∂P := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hξm : AEMeasurable (ξ 0) P := hint.aemeasurable
  -- the law of the steps, and the law of the pairs
  have hμP : IsProbabilityMeasure (P.map (ξ 0)) := (Measure.isProbabilityMeasure_map_iff hξm).2 hP
  obtain ⟨κ₀, hκ₀, hsupp, hbind⟩ := exists_kernel_bind_centeredTwoPoint
  have hμ := hbind (P.map (ξ 0)) hμP
    ((integrable_map_measure (by fun_prop) hξm).2 hint) (by rw [integral_map hξm (by fun_prop)]; exact hmean)
  obtain ⟨κ, hκ, hκmap⟩ := exists_measure_centeredPair (hsupp (P.map (ξ 0)))
  rw [← hκmap] at hμ
  obtain ⟨ν, hν, hνB⟩ := exists_measure_goodPath
  obtain ⟨-, -, hlaw, h2, h4⟩ := shiftGood_firstTime_properties hνB hμ
  obtain ⟨hθ, hψ⟩ := measurePreserving_restart (κ := κ) hνB
  have hB := isBrownianReal_stage (κ := κ) hνB
  have hprob : IsProbabilityMeasure (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) := inferInstance
  have h12 : IndepFun (Prod.fst : Stage → GoodPath) (Prod.snd : Stage → ℕ → CenteredPair) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hindep : IndepFun (Prod.snd : Stage → ℕ → CenteredPair) (fun x t ↦ x.1.1 t) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) :=
    h12.symm.comp measurable_id measurable_pathEval
  -- the successive times and values are i.i.d.
  have hiid := iIndepFun_comp_iterate hθ measurable_firstStep hψ
  have hiter (n : ℕ) : IdentDistrib (fun x ↦ firstStep (restart^[n] x)) firstStep
      (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) := by
    refine ⟨(measurable_firstStep.comp (hθ.iterate n).measurable).aemeasurable, measurable_firstStep.aemeasurable, ?_⟩
    refine (Measure.map_map measurable_firstStep (hθ.iterate n).measurable).symm.trans ?_
    rw [(hθ.iterate n).map_eq]
  have hdiff (n : ℕ) (x : Stage) : embedTime (n + 1) x - embedTime n x = (firstStep (restart^[n] x)).1 := by
    rw [embedTime_succ, add_tsub_cancel_left]
    rfl
  have hdiff' (n : ℕ) : (fun x ↦ embedTime (n + 1) x - embedTime n x) = fun x ↦ (firstStep (restart^[n] x)).1 := funext (hdiff n)
  have hfst : Measurable fun x ↦ ((firstStep x).1 : ℝ≥0∞) := (measurable_fst.comp measurable_firstStep).coe_nnreal_ennreal
  refine ⟨Stage, inferInstance, ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ), stageFiltration, fun t x ↦ x.1.1 t, embedTime, hprob,
    ⟨isFiltrationBrownianReal_of_indepFun hB hindep fun t ↦ rfl, isStoppingTime_embedTime, fun x ↦ Finset.sum_range_zero _,
      fun x ↦ monotone_nat_of_le_succ fun n ↦ (embedTime_succ n x).symm ▸ le_self_add⟩, ?_, ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · -- the embedded walk
    have hV (n : ℕ) : HasLaw (fun x ↦ (firstStep (restart^[n] x)).2) (P.map (ξ 0)) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) :=
      ⟨((hiter n).comp measurable_snd).aemeasurable_fst, ((hiter n).comp measurable_snd).map_eq.trans hlaw.map_eq⟩
    have hξ (n : ℕ) : HasLaw (ξ n) (P.map (ξ 0)) P := ⟨(hid n).aemeasurable_fst, (hid n).map_eq⟩
    have h1 := (hiid.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd).hasLaw_infinitePi hV
      (aemeasurable_pi_iff.2 fun n ↦ (hV n).aemeasurable)
    have h2 := hind.hasLaw_infinitePi hξ (aemeasurable_pi_iff.2 fun n ↦ (hξ n).aemeasurable)
    have h3 : IdentDistrib (fun x n ↦ (firstStep (restart^[n] x)).2) (fun ω n ↦ ξ n ω) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ κ)) P :=
      ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩
    have hS : Measurable fun (s : ℕ → ℝ) (n : ℕ) ↦ ∑ k ∈ Finset.range n, s k :=
      measurable_pi_iff.2 fun n ↦ Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
    have h5 := h3.comp hS
    have e : (fun (x : Stage) (n : ℕ) ↦ x.1.1 (embedTime n x)) =
        (fun (s : ℕ → ℝ) (n : ℕ) ↦ ∑ k ∈ Finset.range n, s k) ∘ fun x n ↦ (firstStep (restart^[n] x)).2 :=
      funext fun x ↦ funext fun n ↦ eval_embedTime n x
    rw [e]
    exact h5
  · simp only [hdiff]
    exact hiid.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  · have e := hdiff' 0
    rw [zero_add] at e
    rw [hdiff' n, e]
    exact (hiter n).comp measurable_fst
  · simp only [hdiff]
    rw [(hθ.iterate n).lintegral_comp hfst, h2, lintegral_map' (by fun_prop) hξm]
  · simp only [hdiff]
    rw [(hθ.iterate n).lintegral_comp (hfst.pow_const 2)]
    refine h4.trans_eq ?_
    rw [lintegral_map' (by fun_prop) hξm]

end Kallenberg.Internal.FunctionalConvergence
