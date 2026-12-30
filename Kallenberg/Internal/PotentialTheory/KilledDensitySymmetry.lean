/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.PotentialKilledTransition
public import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
public import Kallenberg.Internal.PotentialTheory.BrownianTimeReversal
public import Kallenberg.Internal.PotentialTheory.HittingKernelChecks
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Auxiliary results: Symmetry and continuity of the killed density

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.KilledDensity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty
open Kallenberg.Internal.LocalTime

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- A closed bounded exhaustion of an open set, by closed balls and positive distance to its
complement. -/
private def closedExhaustion (D : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 n ∩ {x | ((1 / 2 : ℝ≥0∞) ^ n) ≤ Metric.infEDist x Dᶜ}

private lemma isClosed_closedExhaustion (n : ℕ) : IsClosed (closedExhaustion D n) :=
  Metric.isClosed_closedBall.inter (IsClosed.preimage Metric.continuous_infEDist isClosed_Ici)

private lemma closedExhaustion_subset (n : ℕ) : closedExhaustion D n ⊆ D := by
  intro x hx
  by_contra hxD
  have hzero : Metric.infEDist x Dᶜ = 0 := Metric.infEDist_zero_of_mem hxD
  have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ n := ENNReal.pow_pos (by norm_num) n
  have hx' : (1 / 2 : ℝ≥0∞) ^ n ≤ Metric.infEDist x Dᶜ := hx.2
  rw [hzero] at hx'
  exact (not_le_of_gt hpos) hx'

private lemma monotone_closedExhaustion : Monotone (closedExhaustion D) := by
  intro m n hmn x hx
  refine ⟨Metric.closedBall_subset_closedBall ?_ hx.1, ?_⟩
  · exact_mod_cast hmn
  · exact (pow_le_pow_right_of_le_one' (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1) hmn).trans hx.2

private lemma mem_closedExhaustion_of_forall_mem {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) {t : ℝ≥0} (hω : ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ D) :
    ∃ n, ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ closedExhaustion D n := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := ω.1 '' Set.Icc 0 t
  have hKcompact : IsCompact K := isCompact_Icc.image ω.2
  have hKne : K.Nonempty := ⟨ω.1 0, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
  obtain ⟨z, hzK, hzmin⟩ := hKcompact.exists_isMinOn hKne Metric.continuous_infEDist.continuousOn
  have hzD : z ∈ D := by
    obtain ⟨s, hs, rfl⟩ := hzK
    exact hω s hs.2
  have hpos : 0 < Metric.infEDist z Dᶜ := by
    rw [Metric.infEDist_pos_iff_notMem_closure, hD.isClosed_compl.closure_eq]
    exact fun hzc ↦ hzc hzD
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hpow).2 _ hpos).exists
  obtain ⟨r, hr⟩ := hKcompact.isBounded.subset_closedBall 0
  obtain ⟨m, hm⟩ := exists_nat_gt r
  refine ⟨max n m, fun s hs ↦ ⟨?_, ?_⟩⟩
  · refine Metric.closedBall_subset_closedBall ?_ (hr ⟨s, ⟨bot_le, hs⟩, rfl⟩)
    exact hm.le.trans (by exact_mod_cast le_max_right n m)
  · refine (pow_le_pow_right_of_le_one' (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1)
      (le_max_left n m)).trans ?_
    exact hn.le.trans (hzmin ⟨s, ⟨bot_le, hs⟩, rfl⟩)

/-- Time reversal gives symmetry of the killed transition operators integrated against functions
vanishing outside the open set. -/
private lemma lintegral_killedTransition_comm (hQ : IsBrownianFamily Q) (hD : IsOpen D) (t : ℝ≥0)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfD : ∀ x ∉ D, f x = 0) (hgD : ∀ x ∉ D, g x = 0) :
    ∫⁻ x, f x * killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g x =
      ∫⁻ x, g x * killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x := by
  let A : ℕ → Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := fun n ↦
    {ω | ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ closedExhaustion D n}
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}
  let J (u v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (n : ℕ) :
      ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    (A n).indicator fun ω ↦ u (ω.1 0) * v (ω.1 t)
  let K (u v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
      ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    S.indicator fun ω ↦ u (ω.1 0) * v (ω.1 t)
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_stayIn (isClosed_closedExhaustion n) t
  have hS : MeasurableSet S := measurable_domainExitTime hD measurableSet_Ioi
  have hJ (u v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hu : Measurable u) (hv : Measurable v)
      (n : ℕ) : Measurable (J u v n) :=
    ((hu.comp (measurable_continuousPath_eval 0)).mul
      (hv.comp (measurable_continuousPath_eval t))).indicator (hA n)
  have hK (u v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hu : Measurable u) (hv : Measurable v) :
      Measurable (K u v) :=
    ((hu.comp (measurable_continuousPath_eval 0)).mul
      (hv.comp (measurable_continuousPath_eval t))).indicator hS
  have hmono (u v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) : Monotone (J u v) := by
    intro m n hmn ω
    by_cases hm : ω ∈ A m
    · have hn : ω ∈ A n := fun s hs ↦ monotone_closedExhaustion hmn (hm s hs)
      simp [J, hm, hn]
    · simp [J, hm]
  have hJK (u v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (huD : ∀ x ∉ D, u x = 0)
      (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : (⨆ n, J u v n ω) = K u v ω := by
    by_cases h0 : ω.1 0 ∈ D
    · have hiff : ω ∈ S ↔ ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ D := lt_domainExitTime_iff hD h0 t
      by_cases hstay : ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ D
      · obtain ⟨N, hN⟩ := mem_closedExhaustion_of_forall_mem hD hstay (ω := ω)
        have hωS : ω ∈ S := hiff.2 hstay
        apply le_antisymm
        · refine iSup_le fun n ↦ ?_
          by_cases hn : ω ∈ A n <;> simp [J, K, hn, hωS]
        · refine le_iSup_of_le N ?_
          have hNA : ω ∈ A N := hN
          simp [J, K, hNA, hωS]
      · have hωS : ω ∉ S := fun hs ↦ hstay (hiff.1 hs)
        have hωA : ∀ n, ω ∉ A n := fun n hn ↦
          hstay fun s hs ↦ closedExhaustion_subset n (hn s hs)
        simp [J, K, hωS, hωA]
    · have hu0 := huD _ h0
      dsimp only [J, K]
      simp [Set.indicator, hu0]
  have hrev (n : ℕ) : ∫⁻ ω, J f g n ω ∂(volume.bind Q) = ∫⁻ ω, J g f n ω ∂(volume.bind Q) := by
    change ∫⁻ ω, (A n).indicator (fun ω ↦ f (ω.1 0) * g (ω.1 t)) ω ∂(volume.bind Q) =
      ∫⁻ ω, (A n).indicator (fun ω ↦ g (ω.1 0) * f (ω.1 t)) ω ∂(volume.bind Q)
    rw [lintegral_indicator (hA n), lintegral_indicator (hA n)]
    exact lintegral_eval_zero_mul_eval_stayIn_eq hQ hf hg (isClosed_closedExhaustion n) t
  have hlim : ∫⁻ ω, K f g ω ∂(volume.bind Q) = ∫⁻ ω, K g f ω ∂(volume.bind Q) := by
    calc
      ∫⁻ ω, K f g ω ∂(volume.bind Q) = ∫⁻ ω, (⨆ n, J f g n ω) ∂(volume.bind Q) := by
        congr 1
        funext ω
        exact (hJK f g hfD ω).symm
      _ = ⨆ n, ∫⁻ ω, J f g n ω ∂(volume.bind Q) := lintegral_iSup (hJ f g hf hg) (hmono f g)
      _ = ⨆ n, ∫⁻ ω, J g f n ω ∂(volume.bind Q) := by
        congr 1 with n
        exact hrev n
      _ = ∫⁻ ω, (⨆ n, J g f n ω) ∂(volume.bind Q) := (lintegral_iSup (hJ g f hg hf) (hmono g f)).symm
      _ = ∫⁻ ω, K g f ω ∂(volume.bind Q) := by
        congr 1
        funext ω
        exact hJK g f hgD ω
  have hexpand (u v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hu : Measurable u) (hv : Measurable v) :
      ∫⁻ ω, K u v ω ∂(volume.bind Q) =
        ∫⁻ x, u x * killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t v x := by
    rw [Measure.lintegral_bind Q.aemeasurable (hK u v hu hv).aemeasurable]
    apply lintegral_congr
    intro x
    change ∫⁻ ω, S.indicator (fun ω ↦ u (ω.1 0) * v (ω.1 t)) ω ∂Q x = _
    rw [lintegral_indicator hS]
    calc
      ∫⁻ ω in S, u (ω.1 0) * v (ω.1 t) ∂Q x =
          ∫⁻ ω in S, u x * v (ω.1 t) ∂Q x := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae
          ((isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x)] with ω hω
        rw [hω]
      _ = u x * ∫⁻ ω in S, v (ω.1 t) ∂Q x :=
        lintegral_const_mul _ (hv.comp (measurable_continuousPath_eval t))
      _ = u x * killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t v x := rfl
  rw [hexpand f g hf hg, hexpand g f hg hf] at hlim
  exact hlim

private lemma setLIntegral_prod_eq_inter_of_eq_zero (hD : IsOpen D) {F : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hF : Measurable F)
    (hleft : ∀ x ∉ D, ∀ y, F (x, y) = 0) (hright : ∀ x, ∀ y ∉ D, F (x, y) = 0)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ p in A ×ˢ B, F p ∂(volume.prod volume) =
      ∫⁻ p in (A ∩ D) ×ˢ (B ∩ D), F p ∂(volume.prod volume) := by
  rw [setLIntegral_prod _ hF.aemeasurable, setLIntegral_prod _ hF.aemeasurable,
    ← lintegral_indicator hA, ← lintegral_indicator (hA.inter hD.measurableSet)]
  apply lintegral_congr
  intro x
  by_cases hxA : x ∈ A <;> by_cases hxD : x ∈ D
  · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem (show x ∈ A ∩ D from ⟨hxA, hxD⟩)]
    rw [← lintegral_indicator hB, ← lintegral_indicator (hB.inter hD.measurableSet)]
    apply lintegral_congr
    intro y
    by_cases hyB : y ∈ B
    · by_cases hyD : y ∈ D
      · simp [Set.indicator, hyB, hyD]
      · simp [Set.indicator, hyB, hyD, hright x y hyD]
    · by_cases hyD : y ∈ D <;> simp [Set.indicator, hyB, hyD]
  · simp [Set.indicator, hxA, hxD, hleft x hxD]
  · simp [Set.indicator, hxA, hxD]
  · simp [Set.indicator, hxA, hxD]

/-- Rectangles have the same integrals for the killed density and its transpose. -/
private lemma setLIntegral_killedDensity_comm (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {t : ℝ≥0} (ht : 0 < t) {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ p in A ×ˢ B, ENNReal.ofReal (killedDensity Q D t p.1 p.2) ∂(volume.prod volume) =
      ∫⁻ p in A ×ˢ B, ENNReal.ofReal (killedDensity Q D t p.2 p.1) ∂(volume.prod volume) := by
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (killedDensity Q D t p.1 p.2)
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (killedDensity Q D t p.2 p.1)
  have hF : Measurable F :=
    ((measurable_killedDensity hQ hD).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hG : Measurable G := hF.comp measurable_swap
  have hFs : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F p.swap :=
    hF.comp measurable_swap
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := (A ∩ D).indicator 1
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := (B ∩ D).indicator 1
  have hf : Measurable f := measurable_one.indicator (hA.inter hD.measurableSet)
  have hg : Measurable g := measurable_one.indicator (hB.inter hD.measurableSet)
  have hfD : ∀ x ∉ D, f x = 0 := fun x hx ↦ Set.indicator_of_notMem (fun h ↦ hx h.2) _
  have hgD : ∀ x ∉ D, g x = 0 := fun x hx ↦ Set.indicator_of_notMem (fun h ↦ hx h.2) _
  have hexpand (u v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hu : Measurable u) (hv : Measurable v)
      (huD : ∀ x ∉ D, u x = 0) :
      ∫⁻ x, u x * killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t v x =
        ∫⁻ x, ∫⁻ y, u x * (F (x, y) * v y) := by
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ D
    · rw [killedTransitionENNReal_eq_lintegral hQ hD ht hv hx]
      have hFx : Measurable fun y ↦ F (x, y) := hF.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_const_mul (u x) (hFx.mul hv)).symm
    · simp [huD x hx]
  have hleft : ∫⁻ x, f x * killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g x =
      ∫⁻ p in (A ∩ D) ×ˢ (B ∩ D), F p ∂(volume.prod volume) := by
    rw [hexpand f g hf hg hfD, setLIntegral_prod _ hF.aemeasurable,
      ← lintegral_indicator (hA.inter hD.measurableSet)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ A ∩ D
    · simp only [Set.indicator_of_mem hx, f]
      rw [← lintegral_indicator (hB.inter hD.measurableSet)]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ B ∩ D <;> simp [g, hy]
    · simp [f, hx]
  have hright : ∫⁻ x, g x * killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x =
      ∫⁻ p in (B ∩ D) ×ˢ (A ∩ D), F p ∂(volume.prod volume) := by
    rw [hexpand g f hg hf hgD, setLIntegral_prod _ hF.aemeasurable,
      ← lintegral_indicator (hB.inter hD.measurableSet)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ B ∩ D
    · simp only [Set.indicator_of_mem hx, g]
      rw [← lintegral_indicator (hA.inter hD.measurableSet)]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ A ∩ D <;> simp [f, hy]
    · simp [g, hx]
  have hswap : ∫⁻ p in (A ∩ D) ×ˢ (B ∩ D), G p ∂(volume.prod volume) =
      ∫⁻ p in (B ∩ D) ×ˢ (A ∩ D), F p ∂(volume.prod volume) := by
    rw [setLIntegral_prod_symm _ hG.aemeasurable, setLIntegral_prod _ hF.aemeasurable]
  change ∫⁻ p in A ×ˢ B, F p ∂(volume.prod volume) = ∫⁻ p in A ×ˢ B, G p ∂(volume.prod volume)
  calc
    _ = ∫⁻ p in (A ∩ D) ×ˢ (B ∩ D), F p ∂(volume.prod volume) :=
      setLIntegral_prod_eq_inter_of_eq_zero hD hF
        (fun x hx y ↦ by simp [F, killedDensity_of_notMem_left hx])
        (fun x y hy ↦ by simp [F, killedDensity_of_notMem_right x hy]) hA hB
    _ = _ := hleft.symm
    _ = _ := lintegral_killedTransition_comm hQ hD t hf hg hfD hgD
    _ = _ := hright
    _ = _ := hswap.symm
    _ = _ := (setLIntegral_prod_eq_inter_of_eq_zero hD hG
      (fun x hx y ↦ by simp [G, killedDensity_of_notMem_right y hx])
      (fun x y hy ↦ by simp [G, killedDensity_of_notMem_left hy]) hA hB).symm

/-- The killed density is symmetric almost everywhere on the product space. -/
private lemma ae_killedDensity_comm (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0}
    (ht : 0 < t) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂(volume.prod volume),
      killedDensity Q D t p.1 p.2 = killedDensity Q D t p.2 p.1 := by
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (killedDensity Q D t p.1 p.2)
  let G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (killedDensity Q D t p.2 p.1)
  let μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := volume.prod volume
  let R : ℕ → Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := fun n ↦
    Metric.closedBall 0 n ×ˢ Metric.closedBall 0 n
  have hF : Measurable F :=
    ((measurable_killedDensity hQ hD).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hG : Measurable G := hF.comp measurable_swap
  have hR (n : ℕ) : MeasurableSet (R n) :=
    MeasurableSet.prod Metric.isClosed_closedBall.measurableSet Metric.isClosed_closedBall.measurableSet
  have hRfin (n : ℕ) : μ (R n) ≠ ∞ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))).measure_lt_top.ne
  have hbound (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      F p ≤ ENNReal.ofReal ((2 * Real.pi * t) ^ (-(d : ℝ) / 2)) :=
    ENNReal.ofReal_le_ofReal (killedDensity_le_rpow Q D t p.1 p.2)
  have hfinF (n : ℕ) : ∫⁻ p, F p ∂μ.restrict (R n) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((2 * Real.pi * t) ^ (-(d : ℝ) / 2)) * μ (R n))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hRfin n)) ?_
    calc
      _ ≤ ∫⁻ _p in R n, ENNReal.ofReal ((2 * Real.pi * t) ^ (-(d : ℝ) / 2)) ∂μ :=
        lintegral_mono hbound
      _ = _ := setLIntegral_const _ _
  have hfinG (n : ℕ) : ∫⁻ p, G p ∂μ.restrict (R n) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((2 * Real.pi * t) ^ (-(d : ℝ) / 2)) * μ (R n))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hRfin n)) ?_
    calc
      _ ≤ ∫⁻ _p in R n, ENNReal.ofReal ((2 * Real.pi * t) ^ (-(d : ℝ) / 2)) ∂μ :=
        lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (killedDensity_le_rpow Q D t p.2 p.1)
      _ = _ := setLIntegral_const _ _
  have hFG (n : ℕ) : F =ᵐ[μ.restrict (R n)] G := by
    let μF := (μ.restrict (R n)).withDensity F
    let μG := (μ.restrict (R n)).withDensity G
    have : IsFiniteMeasure μF := isFiniteMeasure_withDensity (hfinF n)
    have hmeasures : μF = μG := by
      apply Measure.ext_prod
      intro A B hA hB
      change (μ.restrict (R n)).withDensity F (A ×ˢ B) = (μ.restrict (R n)).withDensity G (A ×ˢ B)
      rw [withDensity_apply _ (hA.prod hB), withDensity_apply _ (hA.prod hB),
        Measure.restrict_restrict (hA.prod hB)]
      have hset : A ×ˢ B ∩ R n = (A ∩ Metric.closedBall 0 n) ×ˢ (B ∩ Metric.closedBall 0 n) := by
        ext p
        simp only [R, Set.mem_inter_iff, Set.mem_prod, Set.mem_inter_iff]
        tauto
      rw [hset]
      exact setLIntegral_killedDensity_comm hQ hD ht
        (hA.inter Metric.isClosed_closedBall.measurableSet) (hB.inter Metric.isClosed_closedBall.measurableSet)
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hF hG
    intro S hS _
    have hcongr := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ m S) hmeasures
    dsimp only [μF, μG] at hcongr
    rwa [withDensity_apply _ hS, withDensity_apply _ hS] at hcongr
  have hAll (n : ℕ) : ∀ᵐ p ∂μ, p ∈ R n → F p = G p := by
    rw [← ae_restrict_iff' (hR n)]
    exact hFG n
  have hcover (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ∃ n, p ∈ R n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖p.1‖
    obtain ⟨m, hm⟩ := exists_nat_gt ‖p.2‖
    refine ⟨max n m, ⟨?_, ?_⟩⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hn.le.trans (by exact_mod_cast le_max_left n m)
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hm.le.trans (by exact_mod_cast le_max_right n m)
  have hae : ∀ᵐ p ∂μ, F p = G p := by
    filter_upwards [ae_all_iff.2 hAll] with p hp
    obtain ⟨n, hn⟩ := hcover p
    exact hp n hn
  filter_upwards [hae] with p hp
  exact (ENNReal.ofReal_eq_ofReal_iff (killedDensity_nonneg hQ hD ht p.1 p.2)
    (killedDensity_nonneg hQ hD ht p.2 p.1)).1 hp

/-- Brownian expectation at a positive time is the integral against the Gaussian density. -/
private lemma integral_brownianFamily_eval (hQ : IsBrownianFamily Q) {h : ℝ≥0} (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, g (ω.1 h) ∂Q x =
      ∫ y, (brownianDensity d h (x - y)).toReal * g y := by
  let B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ ω.1 t - x
  have hB : IsBrownianVec B (Q x) := hQ x
  have hmap := map_eq_withDensity_brownianDensity_of_isBrownianVec hB hh
  have hBm : Measurable (B h) := (measurable_continuousPath_eval h).sub measurable_const
  have hg' : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ g (z + x) := hg.comp (measurable_id.add_const x)
  calc
    ∫ ω, g (ω.1 h) ∂Q x = ∫ z, g (z + x) ∂(Q x).map (B h) := by
      have hi := (integral_map (μ := Q x) (φ := B h) hBm.aemeasurable hg'.aestronglyMeasurable).symm
      simpa [B, sub_add_cancel] using hi
    _ = ∫ z, g (z + x) ∂volume.withDensity (brownianDensity d h) := by rw [hmap]
    _ = ∫ z, (brownianDensity d h z).toReal * g (z + x) := by
      rw [integral_withDensity_eq_integral_toReal_smul (measurable_brownianDensity_right d h)
        (ae_of_all _ fun z ↦ brownianDensity_lt_top d h z)]
      rfl
    _ = _ := by
      let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (brownianDensity d h z).toReal * g (z + x)
      calc
        ∫ z, f z = ∫ y, f (y - x) := (integral_sub_right_eq_self f x).symm
        _ = _ := by
          apply integral_congr_ae
          apply ae_of_all
          intro y
          simp only [f, sub_add_cancel]
          rw [brownianDensity_sub_comm d h y x]

/-- At a positive time, Brownian expectation of a bounded measurable function is continuous in
its starting point. -/
private lemma continuous_integral_brownianFamily_eval (hQ : IsBrownianFamily Q) {h : ℝ≥0}
    (hh : 0 < h) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    Continuous fun x ↦ ∫ ω, g (ω.1 h) ∂Q x := by
  obtain ⟨C, hC⟩ := hgb
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hC' (x) : |g x| ≤ C' := (hC x).trans (le_max_left _ _)
  have hgauss (x₀ : EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) (hs : 0 < s) :
      Integrable fun y ↦ (brownianDensity d s (x₀ - y)).toReal := by
    have : IsProbabilityMeasure (Q x₀) := (hQ x₀).iIndepFun.isProbabilityMeasure
    have hm : Measurable fun y ↦ (brownianDensity d s (x₀ - y)).toReal :=
      ((measurable_brownianDensity_right d s).comp (measurable_const.sub measurable_id)).ennreal_toReal
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    have hi := lintegral_brownianFamily_eval hQ hs (g := fun _ ↦ 1) measurable_const x₀
    have hi' : ∫⁻ y, brownianDensity d s (x₀ - y) = 1 := by
      simpa only [mul_one, lintegral_const, measure_univ] using hi.symm
    rw [show (fun y ↦ ENNReal.ofReal (brownianDensity d s (x₀ - y)).toReal) =
        fun y ↦ brownianDensity d s (x₀ - y) from
      funext fun y ↦ ENNReal.ofReal_toReal (brownianDensity_lt_top d s _).ne, hi']
    exact ENNReal.one_lt_top
  rw [continuous_iff_continuousAt]
  intro x₀
  simp_rw [integral_brownianFamily_eval hQ hh hg]
  let A : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp (1 / (h : ℝ))
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    (A * (brownianDensity d (2 * h) (x₀ - y)).toReal) * C'
  apply continuousAt_of_dominated (bound := bound)
  · filter_upwards with x
    exact ((((measurable_brownianDensity_right d h).comp
      (measurable_const.sub measurable_id)).ennreal_toReal).mul hg).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x₀ (show 0 < (1 : ℝ) by norm_num)] with x hx
    apply ae_of_all
    intro y
    have hden := brownianDensity_le_of_dist_le_one hh (x := x) (x₀ := x₀) (y := y) hx
    have hreal : (brownianDensity d h (x - y)).toReal ≤
        A * (brownianDensity d (2 * h) (x₀ - y)).toReal := by
      have hA0 : 0 ≤ A := by positivity
      have htop : ENNReal.ofReal A * brownianDensity d (2 * h) (x₀ - y) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (brownianDensity_lt_top d _ _).ne
      have hr := ENNReal.toReal_mono htop hden
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA0] at hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul hreal (hC' y) (abs_nonneg _) (by positivity)
  · exact ((hgauss x₀ (2 * h) (by positivity)).const_mul A).mul_const C'
  · apply ae_of_all
    intro y
    have hp : ContinuousAt (fun x ↦ (brownianDensity d h (x - y)).toReal) x₀ := by
      simp_rw [toReal_brownianDensity]
      fun_prop
    exact hp.mul continuousAt_const

private lemma measurable_killedTransition (hD : IsOpen D) (t : ℝ≥0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) :
    Measurable (killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g) := by
  have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (t : WithTop ℝ≥0) < domainExitTime D ω} := measurable_domainExitTime hD measurableSet_Ioi
  have heq : killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g = fun x ↦
      ∫ ω, {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}.indicator (fun ω ↦ g (ω.1 t)) ω ∂Q x := by
    funext x
    exact (integral_indicator hS).symm
  rw [heq]
  exact ((hg.comp (measurable_continuousPath_eval t)).indicator hS).stronglyMeasurable.integral_kernel.measurable

private lemma killedTransition_add_of_nonneg (hQ : IsBrownianFamily Q) (hD : IsOpen D) (s t : ℝ≥0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    {C : ℝ} (hgC : ∀ x, g x ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) (s + t) g x =
      killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
        (killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g) x := by
  have : IsMarkovKernel Q := (isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hm := measurable_killedTransition (Q := Q) hD t hg
  have hn := killedTransition_nonneg (Q := Q) (D := D) t hg0
  have hb : ∃ C, ∀ z, killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g z ≤ C :=
    ⟨C, killedTransition_le_const hQ t hg hg0 hgC⟩
  apply (ENNReal.ofReal_eq_ofReal_iff (killedTransition_nonneg (D := D) (s + t) hg0 x)
    (killedTransition_nonneg (D := D) s hn x)).1
  calc
    ENNReal.ofReal (killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) (s + t) g x) =
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) (s + t)
          (fun y ↦ ENNReal.ofReal (g y)) x :=
      ofReal_killedTransition_eq Q (fun t ↦ measurable_continuousPath_eval t) (domainExitTime D)
        (s + t) hg hg0 ⟨C, hgC⟩ x
    _ = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
        (killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
          (fun y ↦ ENNReal.ofReal (g y))) x :=
      killedTransitionENNReal_add hQ hD s t hg.ennreal_ofReal x
    _ = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
        (fun z ↦ ENNReal.ofReal (killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g z)) x := by
      congr 1
      funext z
      exact (ofReal_killedTransition_eq Q (fun t ↦ measurable_continuousPath_eval t)
        (domainExitTime D) t hg hg0 ⟨C, hgC⟩ z).symm
    _ = ENNReal.ofReal (killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
        (killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g) x) :=
      (ofReal_killedTransition_eq Q (fun t ↦ measurable_continuousPath_eval t) (domainExitTime D)
        s hm hn hb x).symm

private noncomputable def smallTime (n : ℕ) : ℝ≥0 := 1 / (n + 1 : ℝ≥0)

private lemma smallTime_pos (n : ℕ) : 0 < smallTime n := by
  rw [smallTime]
  positivity

private lemma antitone_smallTime : Antitone smallTime := by
  intro m n hmn
  rw [smallTime, smallTime]
  gcongr

private lemma tendsto_measureReal_closedBall_compl (hQ : IsBrownianFamily Q) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun n ↦ (Q 0 {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      ¬ ∀ s : ℝ≥0, s ≤ smallTime n → ω.1 s ∈ Metric.closedBall 0 δ}).toReal) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (Q 0) := (hQ 0).iIndepFun.isProbabilityMeasure
  let A : ℕ → Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := fun n ↦
    {ω | ∀ s : ℝ≥0, s ≤ smallTime n → ω.1 s ∈ Metric.closedBall 0 δ}
  let B : ℕ → Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := fun n ↦ (A n)ᶜ
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_stayIn Metric.isClosed_closedBall (smallTime n)
  have hB (n : ℕ) : NullMeasurableSet (B n) (Q 0) := (hA n).compl.nullMeasurableSet
  have hanti : Antitone B := by
    apply antitone_nat_of_succ_le
    intro n ω hω hstay
    exact hω fun s hs ↦ hstay s (hs.trans (antitone_smallTime (Nat.le_succ n)))
  have hnull : Q 0 (⋂ n, B n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero 0] with ω h0 hω
    obtain ⟨η, hη, hηball⟩ := Metric.continuousAt_iff.1 ω.2.continuousAt δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    have hnmem := Set.mem_iInter.1 hω n
    have hnot : ¬ ∀ s : ℝ≥0, s ≤ smallTime n → ω.1 s ∈ Metric.closedBall 0 δ := hnmem
    push Not at hnot
    obtain ⟨s, hs, hball⟩ := hnot
    have hsmall : (smallTime n : ℝ) < η := by
      simp only [smallTime, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast]
      exact_mod_cast hn
    have hsreal : (s : ℝ) ≤ (smallTime n : ℝ) := by exact_mod_cast hs
    have hdist : dist s 0 < η := by
      rw [NNReal.dist_eq]
      simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
      exact hsreal.trans_lt hsmall
    have hmem := hηball hdist
    rw [h0] at hmem
    exact hball (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem.le)
  have hlim := tendsto_measure_iInter_atTop (μ := Q 0) (s := B) hB hanti ⟨0, measure_ne_top _ _⟩
  rw [hnull] at hlim
  have hreal := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp hlim
  exact hreal

private lemma measureReal_domainExitTime_le (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : Metric.closedBall x δ ⊆ D) (n : ℕ) :
    (Q x {ω | domainExitTime D ω ≤ smallTime n}).toReal ≤
      (Q 0 {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        ¬ ∀ s : ℝ≥0, s ≤ smallTime n → ω.1 s ∈ Metric.closedBall 0 δ}).toReal := by
  have : IsProbabilityMeasure (Q 0) := (hQ 0).iIndepFun.isProbabilityMeasure
  have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      domainExitTime D ω ≤ smallTime n} := measurable_domainExitTime hD measurableSet_Iic
  have hmap : Q x = (Q 0).map (translatePath x) := by
    simpa using (isTranslationFamily_of_isBrownianFamily hQ).eq_map_translatePath 0 x
  have hsub : translatePath x ⁻¹' {ω | domainExitTime D ω ≤ smallTime n} ⊆
      {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
        ¬ ∀ s : ℝ≥0, s ≤ smallTime n → ω.1 s ∈ Metric.closedBall 0 δ} := by
    intro ω hω hstay
    have hstart : (translatePath x ω).1 0 ∈ D := by
      have h0mem := hstay 0 bot_le
      change x + ω.1 0 ∈ D
      apply hx
      simpa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] using h0mem
    have hall : ∀ s : ℝ≥0, s ≤ smallTime n → (translatePath x ω).1 s ∈ D := by
      intro s hs
      apply hx
      have hmem := hstay s hs
      simpa [translatePath, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hmem
    exact (not_le_of_gt ((lt_domainExitTime_iff hD hstart (smallTime n)).2 hall)) hω
  rw [hmap, Measure.map_apply (measurable_translatePath x) hS]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

private noncomputable def approxTime (t : ℝ≥0) (n : ℕ) : ℝ≥0 := min (smallTime n) (t / 2)

private lemma approxTime_pos {t : ℝ≥0} (ht : 0 < t) (n : ℕ) : 0 < approxTime t n :=
  lt_min (smallTime_pos n) (by positivity)

private lemma approxTime_le {t : ℝ≥0} (n : ℕ) : approxTime t n ≤ smallTime n := min_le_left _ _

private lemma approxTime_le_half {t : ℝ≥0} (n : ℕ) : approxTime t n ≤ t / 2 := min_le_right _ _

private lemma abs_killedTransition_sub_integral_eval_le (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {h r : ℝ≥0} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) {C : ℝ} (hgC : ∀ x, g x ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    |killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) (h + r) g x -
        ∫ ω, killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) r g (ω.1 h) ∂Q x| ≤
      C * (Q x {ω | domainExitTime D ω ≤ h}).toReal := by
  have : IsProbabilityMeasure (Q x) := (hQ x).iIndepFun.isProbabilityMeasure
  have hC0 : 0 ≤ C := (hg0 x).trans (hgC x)
  let u : EuclideanSpace ℝ (Fin d) → ℝ := killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) r g
  have hu : Measurable u := measurable_killedTransition hD r hg
  have hu0 : ∀ z, 0 ≤ u z := killedTransition_nonneg r hg0
  have huC : ∀ z, u z ≤ C := killedTransition_le_const hQ r hg hg0 hgC
  have hui : Integrable (fun ω ↦ u (ω.1 h)) (Q x) :=
    (integrable_const C).mono (hu.comp (measurable_continuousPath_eval h)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hu0 _)]
        simpa [Real.norm_of_nonneg hC0] using huC _)
  have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (h : WithTop ℝ≥0) < domainExitTime D ω} := measurable_domainExitTime hD measurableSet_Ioi
  have hsplit : ∫ ω, u (ω.1 h) ∂Q x =
      killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) h u x +
        ∫ ω in {ω | (h : WithTop ℝ≥0) < domainExitTime D ω}ᶜ, u (ω.1 h) ∂Q x :=
    (integral_add_compl hS hui).symm
  rw [killedTransition_add_of_nonneg hQ hD h r hg hg0 hgC x]
  change |killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) h u x -
    ∫ ω, u (ω.1 h) ∂Q x| ≤ _
  rw [hsplit]
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg]
  calc
    |∫ ω in {ω | (h : WithTop ℝ≥0) < domainExitTime D ω}ᶜ, u (ω.1 h) ∂Q x| ≤
        ∫ ω in {ω | (h : WithTop ℝ≥0) < domainExitTime D ω}ᶜ, |u (ω.1 h)| ∂Q x :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ω in {ω | (h : WithTop ℝ≥0) < domainExitTime D ω}ᶜ, C ∂Q x := by
      apply integral_mono_ae (hui.norm.restrict) (integrable_const C)
      exact ae_of_all _ fun ω ↦ by simpa [Real.norm_of_nonneg (hu0 _), abs_of_nonneg (hu0 _)] using huC _
    _ = C * (Q x).real {ω | (h : WithTop ℝ≥0) < domainExitTime D ω}ᶜ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ = C * (Q x {ω | domainExitTime D ω ≤ h}).toReal := by
      have he : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
          (h : WithTop ℝ≥0) < domainExitTime D ω}ᶜ = {ω | domainExitTime D ω ≤ h} := by
        ext ω
        exact not_lt (a := (h : WithTop ℝ≥0)) (b := domainExitTime D ω)
      rw [he, measureReal_def]

private lemma continuousOn_killedTransition_of_nonneg (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {t : ℝ≥0} (ht : 0 < t) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) {C : ℝ} (hgC : ∀ x, g x ≤ C) :
    ContinuousOn (killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g) D := by
  have hC0 : 0 ≤ C := (hg0 0).trans (hgC 0)
  let U : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    ∫ ω, killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) (t - approxTime t n) g
      (ω.1 (approxTime t n)) ∂Q x
  have hle (n : ℕ) : approxTime t n ≤ t :=
    (approxTime_le_half n).trans (half_le_self ht.le)
  have hr (n : ℕ) : 0 < t - approxTime t n :=
    tsub_pos_of_lt ((approxTime_le_half n).trans_lt (NNReal.half_lt_self ht.ne'))
  have hU (n : ℕ) : Continuous (U n) := by
    apply continuous_integral_brownianFamily_eval hQ (approxTime_pos ht n)
      (measurable_killedTransition hD (t - approxTime t n) hg)
    refine ⟨C, fun z ↦ ?_⟩
    simpa [abs_of_nonneg (killedTransition_nonneg (D := D) (t - approxTime t n) hg0 z)] using
      killedTransition_le_const hQ (t - approxTime t n) hg hg0 hgC z
  apply TendstoLocallyUniformlyOn.continuousOn (F := U) (p := atTop)
  · rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨δ, hδ, hδD⟩ := Metric.isOpen_iff.1 hD x hx
    let M : ℕ → ℝ := fun n ↦ (Q 0 {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      ¬ ∀ s : ℝ≥0, s ≤ smallTime n → ω.1 s ∈ Metric.closedBall 0 (δ / 2)}).toReal
    have htail : Tendsto (fun n ↦ C * M n) atTop (𝓝 0) := by
      have hM := tendsto_measureReal_closedBall_compl hQ (half_pos hδ)
      simpa [M] using hM.const_mul C
    refine ⟨Metric.ball x (δ / 2), mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds x (half_pos hδ)), ?_⟩
    filter_upwards [htail.eventually_lt_const hε] with n hn y hy
    have hyx : dist y x < δ / 2 := Metric.mem_ball.1 hy
    have hsub : Metric.closedBall y (δ / 2) ⊆ D := by
      intro z hz
      apply hδD
      rw [Metric.mem_ball]
      calc
        dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt (Metric.mem_closedBall.1 hz) hyx
        _ = δ := by ring
    have : IsProbabilityMeasure (Q y) := (hQ y).iIndepFun.isProbabilityMeasure
    have ht_eq : approxTime t n + (t - approxTime t n) = t := add_tsub_cancel_of_le (hle n)
    have herr := abs_killedTransition_sub_integral_eval_le hQ hD
      (h := approxTime t n) (r := t - approxTime t n) hg hg0 hgC y
    rw [ht_eq] at herr
    have hevent : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω ≤ approxTime t n} ⊆
        {ω | domainExitTime D ω ≤ smallTime n} := fun _ hω ↦
      hω.trans (WithTop.coe_le_coe.2 (approxTime_le n))
    calc
      dist (killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g y) (U n y) =
          |killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g y -
            ∫ ω, killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) (t - approxTime t n) g
              (ω.1 (approxTime t n)) ∂Q y| := Real.dist_eq _ _
      _ ≤ C * (Q y {ω | domainExitTime D ω ≤ approxTime t n}).toReal := herr
      _ ≤ C * (Q y {ω | domainExitTime D ω ≤ smallTime n}).toReal :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hevent)) hC0
      _ ≤ C * M n := mul_le_mul_of_nonneg_left
        (measureReal_domainExitTime_le hQ hD hsub n) hC0
      _ < ε := hn
  · exact (Eventually.of_forall fun n ↦ (hU n).continuousOn).frequently

/-- For bounded measurable data, the killed Brownian expectation at a positive time is
continuous on the open set. -/
theorem continuousOn_killedTransition (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0}
    (ht : 0 < t) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    ContinuousOn (killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g) D := by
  obtain ⟨C, hC⟩ := hgb
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hC' (x) : |g x| ≤ C' := (hC x).trans (le_max_left _ _)
  let gp : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (g x) 0
  let gn : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (-g x) 0
  have hgp : Measurable gp := hg.max measurable_const
  have hgn : Measurable gn := hg.neg.max measurable_const
  have hgp0 : ∀ x, 0 ≤ gp x := fun _ ↦ le_max_right _ _
  have hgn0 : ∀ x, 0 ≤ gn x := fun _ ↦ le_max_right _ _
  have hgpC : ∀ x, gp x ≤ C' := fun x ↦ max_le ((le_abs_self _).trans (hC' x)) hC'0
  have hgnC : ∀ x, gn x ≤ C' := fun x ↦ max_le ((neg_le_abs _).trans (hC' x)) hC'0
  have hcont := (continuousOn_killedTransition_of_nonneg hQ hD ht hgp hgp0 hgpC).sub
    (continuousOn_killedTransition_of_nonneg hQ hD ht hgn hgn0 hgnC)
  apply hcont.congr
  intro x _
  have : IsProbabilityMeasure (Q x) := (hQ x).iIndepFun.isProbabilityMeasure
  have hip : Integrable (fun ω ↦ gp (ω.1 t))
      ((Q x).restrict {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}) :=
    (integrable_const C').mono (hgp.comp (measurable_continuousPath_eval t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hgp0 _)]
        simpa [Real.norm_of_nonneg hC'0] using hgpC _)
  have hin : Integrable (fun ω ↦ gn (ω.1 t))
      ((Q x).restrict {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}) :=
    (integrable_const C').mono (hgn.comp (measurable_continuousPath_eval t)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hgn0 _)]
        simpa [Real.norm_of_nonneg hC'0] using hgnC _)
  unfold killedTransition
  change (∫ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}, g (ω.1 t) ∂Q x) =
    (∫ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}, gp (ω.1 t) ∂Q x) -
      ∫ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}, gn (ω.1 t) ∂Q x
  rw [← integral_sub hip hin]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  exact (max_zero_sub_max_neg_zero_eq_self (g (ω.1 t))).symm

private lemma killedTransition_eq_integral (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {t : ℝ≥0} (ht : 0 < t) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) {C : ℝ} (hgC : ∀ x, g x ≤ C)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g x =
      ∫ y, killedDensity Q D t x y * g y := by
  have : IsMarkovKernel Q := (isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hC0 : 0 ≤ C := (hg0 x).trans (hgC x)
  have hk := integrable_killedDensity_right hQ hD ht x
  have hi : Integrable fun y ↦ killedDensity Q D t x y * g y := by
    refine (hk.mul_const C).mono' ((measurable_killedDensity_right hQ hD t x).mul hg).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (killedDensity_nonneg hQ hD ht x y) (hg0 y))]
    exact mul_le_mul_of_nonneg_left (hgC y) (killedDensity_nonneg hQ hD ht x y)
  apply (ENNReal.ofReal_eq_ofReal_iff (killedTransition_nonneg (D := D) t hg0 x)
    (integral_nonneg fun y ↦ mul_nonneg (killedDensity_nonneg hQ hD ht x y) (hg0 y))).1
  rw [ofReal_killedTransition_eq Q (fun t ↦ measurable_continuousPath_eval t) (domainExitTime D)
    t hg hg0 ⟨C, hgC⟩ x, killedTransitionENNReal_eq_lintegral hQ hD ht hg.ennreal_ofReal hx,
    ofReal_integral_eq_lintegral_ofReal hi]
  · apply lintegral_congr
    intro y
    exact (ENNReal.ofReal_mul (killedDensity_nonneg hQ hD ht x y)).symm
  · exact ae_of_all _ fun y ↦ mul_nonneg (killedDensity_nonneg hQ hD ht x y) (hg0 y)

/-- For `t > 0`, the killed density is continuous in its first variable on `D`. -/
lemma continuousOn_killedDensity_left (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {t : ℝ≥0} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun x ↦ killedDensity Q D t x y) D := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ killedDensity Q D (t / 2) z y
  have hg : Measurable g := measurable_killedDensity_left hQ hD (t / 2) y
  have hg0 : ∀ z, 0 ≤ g z := fun z ↦ killedDensity_nonneg hQ hD (half_pos ht) z y
  have hgC : ∀ z, g z ≤ (2 * Real.pi * (t / 2 : ℝ≥0)) ^ (-(d : ℝ) / 2) :=
    fun z ↦ killedDensity_le_rpow Q D (t / 2) z y
  apply (continuousOn_killedTransition_of_nonneg hQ hD (half_pos ht) hg hg0 hgC).congr
  intro x hx
  calc
    killedDensity Q D t x y = killedDensity Q D (t / 2 + t / 2) x y := by rw [add_halves]
    _ = ∫ z, killedDensity Q D (t / 2) x z * g z := killedDensity_add hQ hD (half_pos ht) (half_pos ht) x y
    _ = killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) (t / 2) g x :=
      (killedTransition_eq_integral hQ hD (half_pos ht) hg hg0 hgC hx).symm

private lemma killedDensity_comm (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0}
    (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    killedDensity Q D t x y = killedDensity Q D t y x := by
  have hsec := Measure.ae_ae_of_ae_prod (ae_killedDensity_comm hQ hD ht)
  have hx : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ y ∈ D,
      killedDensity Q D t x y = killedDensity Q D t y x := by
    filter_upwards [hsec] with x hx
    exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hx) hD
      (continuousOn_killedDensity_right hQ hD ht x) (continuousOn_killedDensity_left hQ hD ht x)
  have hd : ∀ x ∈ D, ∀ y ∈ D, killedDensity Q D t x y = killedDensity Q D t y x := by
    intro y hy
    have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        killedDensity Q D t y x = killedDensity Q D t x y := hx.mono fun x hx ↦ (hx y hy).symm
    exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) hD
      (continuousOn_killedDensity_right hQ hD ht y) (continuousOn_killedDensity_left hQ hD ht y)
  by_cases hx : x ∈ D
  · by_cases hy : y ∈ D
    · exact hd x hx y hy
    · rw [killedDensity_of_notMem_right x hy, killedDensity_of_notMem_left hy]
  · rw [killedDensity_of_notMem_left hx, killedDensity_of_notMem_right y hx]

private lemma continuousOn_killedDensity_prod (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {t : ℝ≥0} (ht : 0 < t) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      killedDensity Q D t p.1 p.2) (D ×ˢ D) := by
  apply continuousOn_of_forall_continuousAt
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨η, hη, hηD⟩ := Metric.isOpen_iff.1 hD y₀ hy₀
  obtain ⟨C, hC0, hC⟩ := exists_forall_abs_killedDensity_sub_le hQ hD ht (half_pos hη)
  have hleft := (continuousOn_killedDensity_left hQ hD ht y₀).continuousAt (hD.mem_nhds hx₀)
  rw [Metric.continuousAt_iff] at hleft
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := hleft (ε / 2) (half_pos hε)
  let δ := min δ₁ (min (η / 2) (ε / (2 * (C + 1))))
  have hδ : 0 < δ := lt_min hδ₁pos (lt_min (half_pos hη) (by positivity))
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  have hp' : max (dist p.1 x₀) (dist p.2 y₀) < δ := by simpa [Prod.dist_eq] using hp
  have hxδ : dist p.1 x₀ < δ₁ := (le_max_left _ _).trans_lt (hp'.trans_le (min_le_left _ _))
  have hyη : dist p.2 y₀ < η / 2 := (le_max_right _ _).trans_lt
    (hp'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hyε : dist p.2 y₀ < ε / (2 * (C + 1)) := (le_max_right _ _).trans_lt
    (hp'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hyball : Metric.ball p.2 (η / 2) ⊆ D := by
    intro z hz
    apply hηD
    rw [Metric.mem_ball]
    calc
      dist z y₀ ≤ dist z p.2 + dist p.2 y₀ := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add (Metric.mem_ball.1 hz) hyη
      _ = η := by ring
  have hy₀ball : Metric.ball y₀ (η / 2) ⊆ D :=
    (Metric.ball_subset_ball (half_le_self hη.le)).trans hηD
  have hsecond : dist (killedDensity Q D t p.1 p.2) (killedDensity Q D t p.1 y₀) < ε / 2 := by
    rw [Real.dist_eq]
    calc
      |killedDensity Q D t p.1 p.2 - killedDensity Q D t p.1 y₀| ≤ C * ‖p.2 - y₀‖ :=
        hC p.1 p.2 y₀ hyball hy₀ball
      _ = C * dist p.2 y₀ := by rw [dist_eq_norm]
      _ ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hyε.le hC0
      _ < ε / 2 := by
        have hCp : 0 < C + 1 := by positivity
        have hid : C * (ε / (2 * (C + 1))) = (C / (C + 1)) * (ε / 2) := by
          field_simp
        have hfrac : C / (C + 1) < 1 := by
          rw [div_lt_one hCp]
          linarith
        rw [hid]
        simpa using mul_lt_mul_of_pos_right hfrac (half_pos hε)
  calc
    dist (killedDensity Q D t p.1 p.2) (killedDensity Q D t x₀ y₀) ≤
        dist (killedDensity Q D t p.1 p.2) (killedDensity Q D t p.1 y₀) +
          dist (killedDensity Q D t p.1 y₀) (killedDensity Q D t x₀ y₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hsecond (hδ₁ hxδ)
    _ = ε := by ring

/-- [kallenberg2021], Theorem 34.7 (i) (Hunt): for an open set `D` and `t > 0`, the density `p_t^D`
is symmetric, and continuous on `D × D`. -/
theorem killedDensity_comm_and_continuousOn (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0}
    (ht : 0 < t) :
    (∀ x y, killedDensity Q D t x y = killedDensity Q D t y x) ∧
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        killedDensity Q D t p.1 p.2) (D ×ˢ D) :=
  ⟨killedDensity_comm hQ hD ht, continuousOn_killedDensity_prod hQ hD ht⟩

end Kallenberg.Internal.PotentialTheory
