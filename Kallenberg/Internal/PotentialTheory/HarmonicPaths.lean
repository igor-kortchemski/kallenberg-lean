/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.BoundedDirichletUniqueness
-- `import all` for the private `ae_mem_closure_min_domainExitTime`, `openExhaustion`, `openExhaustion_spec`, `tendsto_min_nat_of_monotone_iSup`
import all Kallenberg.Internal.PotentialTheory.BoundedDirichletUniqueness
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.DynkinFormula
public import Kallenberg.Internal.PotentialTheory.HarmonicMeanValue
-- `import all` for the private `exists_abs_le_of_isCompact_subset_of_locallyBounded`
import all Kallenberg.Internal.PotentialTheory.HarmonicMeanValue
import Kallenberg.Internal.PotentialTheory.LiveSampling
import Kallenberg.Internal.PotentialTheory.BoundedStops
import Kallenberg.Internal.PotentialTheory.PotentialBallMean
import Kallenberg.Internal.PotentialTheory.PotentialZeroExtension
import Kallenberg.Internal.PotentialTheory.PotentialLaplacian
import Kallenberg.PotentialTheory.SphereMeans
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.Discounted.PointCompensator
import Kallenberg.LocalTime.BrownianFamilies
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Auxiliary results: Harmonicity and local martingales

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.HarmonicMinorants`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.HarmonicPaths

/-- On a finite time, `untopD 0` and `untopA` agree, including after taking a minimum with a fixed
time. -/
private lemma untopD_min_eq_untopA_min {r : ℝ≥0} {q : WithTop ℝ≥0} (hq : q ≠ ⊤) :
    (min (r : WithTop ℝ≥0) q).untopD 0 = (min (r : WithTop ℝ≥0) q).untopA := by
  obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.mp hq
  rw [show min (r : WithTop ℝ≥0) (s : WithTop ℝ≥0) =
      ((min r s : ℝ≥0) : WithTop ℝ≥0) by exact (WithTop.coe_min r s).symm]
  rw [WithTop.untopD_coe]
  exact (Kallenberg.Internal.StochasticCalculus.untopA_min_coe r s).symm

/-- The `untopD 0` of a minimum with a fixed time, when the other time is finite. -/
private lemma untopD_min_eq_min_untopD {r : ℝ≥0} {q : WithTop ℝ≥0} (hq : q ≠ ⊤) :
    (min (r : WithTop ℝ≥0) q).untopD 0 = min r (q.untopD 0) := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hq
  rw [← hs]
  have hmin : min (r : WithTop ℝ≥0) (s : WithTop ℝ≥0) = ((min r s : ℝ≥0) : WithTop ℝ≥0) :=
    (WithTop.coe_min r s).symm
  rw [hmin, WithTop.untopD_coe, WithTop.untopD_coe]

/-- The `untopA` of a minimum with a fixed time, when the other time is finite. -/
private lemma untopA_min_eq_min_untopD {r : ℝ≥0} {q : WithTop ℝ≥0} (hq : q ≠ ⊤) :
    (min (r : WithTop ℝ≥0) q).untopA = min r (q.untopD 0) := by
  rw [← untopD_min_eq_untopA_min hq, untopD_min_eq_min_untopD hq]

/-- Dynkin's formula for a harmonic function at a stopping time bounded by a finite truncation of
the exit time from an inner open set. -/
private lemma integral_eval_stoppingTime_eq_of_harmonicOnNhd
    {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u D)
    {x : EuclideanSpace ℝ (Fin d)}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKD : K ⊆ D)
    {ρ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0}
    (hρ : IsStoppingTime
      (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) ρ)
    (hbdd : IsAEBoundedTime (Q x) ρ)
    (hρK : ∀ᵐ ω ∂Q x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ ρ ω → ω.1 s ∈ K) :
    ∫ ω, u (ω.1 ((ρ ω).untopD 0)) ∂Q x = u x := by
  have hDyn := integral_eval_stoppingTime_eq_of_contDiffOn hQ x hρ hbdd hK hD hKD hu.contDiffOn hρK
  have hΔzero : ∀ y ∈ D, Laplacian.laplacian u y = 0 := laplacian_eq_zero_of_harmonicOnNhd hu
  have hzero : ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < ρ ω},
      Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal ∂Q x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hρK] with ω hω
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    exact hΔzero _ (hKD (hω s hs.le))
  rw [hDyn, hzero, mul_zero, add_zero]

/-- A harmonic function on an open set, composed with Brownian motion, is a continuous local
martingale on `[0, ζ_D)`. -/
theorem along {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    IsContinuousLocalMartingaleBefore
      (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous)
      (Q x) (domainExitTime D) (fun t ω ↦ u (ω.1 t)) := by
  classical
  let 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let instQxProb : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
  have h𝓕rc : 𝓕.IsRightContinuous := by
    unfold 𝓕 Filtration.pathRightCont
    infer_instance
  obtain ⟨hAopen, hAcompact, hAclosure, hAstep, hAunion⟩ := openExhaustion_spec hD
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := openExhaustion D
  have hAmono : Monotone A := monotone_nat_of_le_succ hAstep
  have hxUnion : x ∈ ⋃ n, A n := by rwa [hAunion]
  obtain ⟨n0, hxn0⟩ := Set.mem_iUnion.1 hxUnion
  have hxA {n : ℕ} (hn : n0 ≤ n) : x ∈ A n := hAmono hn hxn0
  let σ : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := fun n ω ↦
    min (domainExitTime (A (n0 + n)) ω) (((n : ℝ≥0) : WithTop ℝ≥0))
  have hσstop (n : ℕ) : IsStoppingTime 𝓕 (σ n) :=
    (isStoppingTime_domainExitTime (hAopen (n0 + n))).min_const (n : ℝ≥0)
  have hpath (n : ℕ) : ∀ᵐ ω ∂Q x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ n ω →
      ω.1 s ∈ closure (A (n0 + n)) :=
    ae_mem_closure_min_domainExitTime hQ (hAopen (n0 + n)) (hxA (Nat.le_add_right n0 n)) n
  have hpath_all : ∀ᵐ ω ∂Q x, ∀ (n : ℕ) (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ σ n ω →
      ω.1 s ∈ closure (A (n0 + n)) := ae_all_iff.2 hpath
  have hstart : ∀ᵐ ω ∂Q x, ω.1 0 = x := hT.ae_eval_zero x
  have hN_meas : Measurable (D.indicator u) := by
    refine measurable_indicator_of_measurable_domRestrict hD.measurableSet ?_
    exact (continuousOn_iff_continuous_domRestrict.mp hu.continuousOn).measurable
  let N : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun t ω ↦ D.indicator u (ω.1 t)
  have hMN : ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < domainExitTime D ω → u (ω.1 t) = N t ω := by
    filter_upwards [hstart] with ω hω0 t ht
    have hmem : ω.1 t ∈ D :=
      (lt_domainExitTime_iff hD (hω0 ▸ hx) t).1 ht t le_rfl
    simp only [N, Set.indicator_of_mem hmem]
  have hσmono : ∀ᵐ ω ∂Q x, Monotone fun n ↦ σ n ω := by
    apply Eventually.of_forall
    intro ω m n hmn
    apply min_le_min
    · exact domainExitTime_le_of_subset (hAmono (Nat.add_le_add_left hmn n0)) ω
    · exact_mod_cast hmn
  have hUnionShift : (⋃ n, A (n0 + n)) = D := by
    apply Set.Subset.antisymm
    · rw [Set.iUnion_subset_iff]
      intro n y hy
      rw [← hAunion]
      exact Set.mem_iUnion.2 ⟨n0 + n, hy⟩
    · intro y hy
      rw [← hAunion] at hy
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
      exact Set.mem_iUnion.2 ⟨k, hAmono (Nat.le_add_left k n0) hk⟩
  have hσtend : ∀ᵐ ω ∂Q x, Tendsto (fun n ↦ σ n ω) atTop (𝓝 (domainExitTime D ω)) := by
    filter_upwards [hstart] with ω hω0
    have hstepShift : ∀ n, A (n0 + n) ⊆ A (n0 + (n + 1)) := fun n ↦ hAstep (n0 + n)
    have hsupShift : (⨆ n, domainExitTime (A (n0 + n)) ω) = domainExitTime D ω :=
      domainExitTime_eq_iSup_of_increasing hD (fun n ↦ hAopen (n0 + n)) hstepShift hUnionShift
        (hω0 ▸ hx)
    have hmono : Monotone fun n ↦ domainExitTime (A (n0 + n)) ω := by
      intro a b hab
      exact domainExitTime_le_of_subset (hAmono (Nat.add_le_add_left hab n0)) ω
    rw [← hsupShift]
    exact (tendsto_min_nat_of_monotone_iSup hmono).congr fun n ↦ by
      change min (domainExitTime (A (n0 + n)) ω) (n : WithTop ℝ≥0) =
        min (domainExitTime (A (n0 + n)) ω) (((n : ℝ≥0) : WithTop ℝ≥0))
      norm_cast
  have hσlt : ∀ᵐ ω ∂Q x, 0 < domainExitTime D ω → ∀ n, σ n ω < domainExitTime D ω := by
    filter_upwards [hstart, hpath_all] with ω hω0 hpaths _ n
    by_contra hle
    have hle' : domainExitTime D ω ≤ σ n ω := le_of_not_gt hle
    have hfin : domainExitTime D ω < ⊤ :=
      lt_of_le_of_lt hle' (lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top (n : ℝ≥0)))
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
    have hrD : domainExitTime D ω = (r : WithTop ℝ≥0) := hr.symm
    have hr_le_σ : ((r : ℝ≥0) : WithTop ℝ≥0) ≤ σ n ω := by rwa [hrD] at hle'
    have hmemA : ω.1 r ∈ closure (A (n0 + n)) := hpaths n r hr_le_σ
    have hmemD : ω.1 r ∈ D := hAclosure (n0 + n) hmemA
    have hfr : ω.1 r ∈ frontier D := by
      have h := domainExitTime_mem_frontier_of_mem hD (hω0 ▸ hx) hfin
      rw [hrD, WithTop.untopD_coe] at h
      exact h
    exact (hD.frontier_eq ▸ hfr).2 hmemD
  have hann : IsAnnouncedBy 𝓕 (Q x) (domainExitTime D) σ :=
    ⟨hσstop, hσmono, hσtend, hσlt⟩
  -- The stopped coordinates are strongly adapted.
  have hcoord_strong : StronglyAdapted 𝓕 (fun t ω ↦ ω.1 t) :=
    Kallenberg.Internal.LocalTime.adapted_pathRightCont.stronglyAdapted
  have hcoord_prog : IsStronglyProgressive 𝓕 (fun t ω ↦ ω.1 t) :=
    hcoord_strong.isStronglyProgressive_of_continuous fun ω ↦ ω.2
  have hN_strong : StronglyAdapted 𝓕 N := by
    intro t
    exact (hN_meas.comp (Kallenberg.Internal.LocalTime.adapted_pathRightCont t)).stronglyMeasurable
  have hM_strong (n : ℕ) : StronglyAdapted 𝓕 (stoppedProcess N (σ n)) := by
    have hcoordStopped : StronglyAdapted 𝓕
        (stoppedProcess (fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (σ n)) :=
      hcoord_prog.stronglyAdapted_stoppedProcess (hσstop n)
    have hN_sm : StronglyMeasurable (D.indicator u) := hN_meas.stronglyMeasurable
    have hcomp := stoppedProcess_comp (τ := σ n)
      (u := fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (D.indicator u)
    change StronglyAdapted 𝓕 (stoppedProcess (fun t ω ↦ D.indicator u (ω.1 t)) (σ n))
    rw [hcomp]
    intro t
    exact @StronglyMeasurable.comp_measurable
      (EuclideanSpace ℝ (Fin d)) ℝ (ContinuousPath (EuclideanSpace ℝ (Fin d))) _
      (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin d))) (𝓕 t)
      (D.indicator u)
      (stoppedProcess (fun (s : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 s) (σ n) t)
      hN_sm (hcoordStopped t).measurable
  -- Continuity and boundedness along stopped paths.
  have hu_locb : ∀ y ∈ D, ∃ C : ℝ, ∀ᶠ z in 𝓝 y, |u z| ≤ C := by
    intro y hy
    have hcont : ContinuousAt u y := hu.continuousOn.continuousAt (hD.mem_nhds hy)
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.1 hcont 1 zero_lt_one
    refine ⟨|u y| + 1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds y hδ] with z hz
    have hdiff : |u z - u y| < 1 := by simpa [Real.dist_eq] using hδball hz
    calc |u z| = |(u z - u y) + u y| := by ring_nf
      _ ≤ |u z - u y| + |u y| := abs_add_le _ _
      _ ≤ 1 + |u y| := by linarith
      _ = |u y| + 1 := by ring
  have hM_cont (n : ℕ) : ∀ᵐ ω ∂Q x, Continuous fun t : ℝ≥0 ↦ stoppedProcess N (σ n) t ω := by
    filter_upwards [hpath n] with ω hω
    have hKsubD : closure (A (n0 + n)) ⊆ D := hAclosure (n0 + n)
    have hσfin : σ n ω < ⊤ :=
      lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top (n : ℝ≥0))
    have hσne : σ n ω ≠ ⊤ := ne_of_lt hσfin
    let τ : ℝ≥0 := (σ n ω).untopA
    have hστ : (τ : WithTop ℝ≥0) = σ n ω := by
      change (((σ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) = σ n ω
      rw [WithTop.untopA_eq_untop hσne]
      exact WithTop.coe_untop _ hσne
    have hcontOn : ContinuousOn (fun r : ℝ≥0 ↦ u (ω.1 r)) (Set.Icc 0 τ) := by
      refine hu.continuousOn.comp' (ω.2.continuousOn) ?_
      intro r hr
      exact hKsubD (hω r (by rw [← hστ]; exact WithTop.coe_le_coe.2 hr.2))
    have hmin_maps : ∀ t : ℝ≥0, min t τ ∈ Set.Icc 0 τ :=
      fun t ↦ ⟨zero_le, min_le_right _ _⟩
    have hcont : Continuous fun t : ℝ≥0 ↦ u (ω.1 (min t τ)) :=
      hcontOn.comp_continuous (continuous_id.min continuous_const) hmin_maps
    refine hcont.congr fun t ↦ ?_
    have hmin : (min (t : WithTop ℝ≥0) (σ n ω)).untopA = min t τ := by
      rw [← hστ]
      exact Kallenberg.Internal.StochasticCalculus.untopA_min_coe t τ
    have hM : stoppedProcess N (σ n) t ω = u (ω.1 (min t τ)) := by
      change D.indicator u (ω.1 ((min (t : WithTop ℝ≥0) (σ n ω)).untopA)) = u (ω.1 (min t τ))
      rw [hmin]
      have hmem : ω.1 (min t τ) ∈ closure (A (n0 + n)) := by
        apply hω (min t τ)
        rw [← hστ]
        exact WithTop.coe_le_coe.2 (min_le_right _ _)
      exact Set.indicator_of_mem (hKsubD hmem) u
    exact hM.symm
  have hM_bdd (n : ℕ) : ∃ C : ℝ, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0,
      |stoppedProcess N (σ n) t ω - N 0 ω| ≤ C := by
    have hK : IsCompact (closure (A (n0 + n))) := hAcompact (n0 + n)
    have hKD : closure (A (n0 + n)) ⊆ D := hAclosure (n0 + n)
    obtain ⟨C, hC⟩ := exists_abs_le_of_isCompact_subset_of_locallyBounded hK hKD hu_locb
    refine ⟨C + |u x|, ?_⟩
    filter_upwards [hpath n, hstart] with ω hω hω0 t
    have hKsubD : closure (A (n0 + n)) ⊆ D := hAclosure (n0 + n)
    have hσfin : σ n ω < ⊤ :=
      lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top (n : ℝ≥0))
    have hσne : σ n ω ≠ ⊤ := ne_of_lt hσfin
    let τ : ℝ≥0 := (σ n ω).untopA
    have hστ : (τ : WithTop ℝ≥0) = σ n ω := by
      change (((σ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) = σ n ω
      rw [WithTop.untopA_eq_untop hσne]
      exact WithTop.coe_untop _ hσne
    have hmin : (min (t : WithTop ℝ≥0) (σ n ω)).untopA = min t τ := by
      rw [← hστ]
      exact Kallenberg.Internal.StochasticCalculus.untopA_min_coe t τ
    have hmem : ω.1 (min t τ) ∈ closure (A (n0 + n)) := by
      apply hω (min t τ)
      rw [← hστ]
      exact WithTop.coe_le_coe.2 (min_le_right _ _)
    have hM : stoppedProcess N (σ n) t ω = u (ω.1 (min t τ)) := by
      change D.indicator u (ω.1 ((min (t : WithTop ℝ≥0) (σ n ω)).untopA)) = u (ω.1 (min t τ))
      rw [hmin]
      exact Set.indicator_of_mem (hKsubD hmem) u
    have hN0 : N 0 ω = u x := by
      simp [N, hω0, hx]
    rw [hM, hN0]
    calc |u (ω.1 (min t τ)) - u x| ≤ |u (ω.1 (min t τ))| + |u x| := abs_sub _ _
      _ ≤ C + |u x| := add_le_add (hC _ hmem) le_rfl
  -- The stopped process is a martingale.
  have hM_mart (n : ℕ) :
      Martingale (fun t ω ↦ stoppedProcess N (σ n) t ω - N 0 ω) 𝓕 (Q x) := by
    have hK : IsCompact (closure (A (n0 + n))) := hAcompact (n0 + n)
    have hKD : closure (A (n0 + n)) ⊆ D := hAclosure (n0 + n)
    obtain ⟨C, hC⟩ := exists_abs_le_of_isCompact_subset_of_locallyBounded hK hKD hu_locb
    have hM_bddK : ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, |stoppedProcess N (σ n) t ω| ≤ C := by
      filter_upwards [hpath n] with ω hω t
      have hσfin : σ n ω < ⊤ :=
        lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top (n : ℝ≥0))
      have hσne : σ n ω ≠ ⊤ := ne_of_lt hσfin
      let τ : ℝ≥0 := (σ n ω).untopA
      have hστ : (τ : WithTop ℝ≥0) = σ n ω := by
        change (((σ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) = σ n ω
        rw [WithTop.untopA_eq_untop hσne]
        exact WithTop.coe_untop _ hσne
      have hmin : (min (t : WithTop ℝ≥0) (σ n ω)).untopA = min t τ := by
        rw [← hστ]
        exact Kallenberg.Internal.StochasticCalculus.untopA_min_coe t τ
      have hmem : ω.1 (min t τ) ∈ closure (A (n0 + n)) := by
        apply hω (min t τ)
        rw [← hστ]
        exact WithTop.coe_le_coe.2 (min_le_right _ _)
      have hM : stoppedProcess N (σ n) t ω = u (ω.1 (min t τ)) := by
        change D.indicator u (ω.1 ((min (t : WithTop ℝ≥0) (σ n ω)).untopA)) = u (ω.1 (min t τ))
        rw [hmin]
        exact Set.indicator_of_mem (hKD hmem) u
      rw [hM]
      exact hC _ hmem
    have hM_int (r : ℝ≥0) : Integrable (fun ω ↦ stoppedProcess N (σ n) r ω) (Q x) := by
      refine Integrable.of_bound ?_ C ?_
      · exact StronglyMeasurable.aestronglyMeasurable
          (StronglyAdapted.stronglyMeasurable (hM_strong n) (i := r))
      · filter_upwards [hM_bddK] with ω hω
        simpa [Real.norm_eq_abs] using hω r
    have hN0_int : Integrable (fun ω ↦ N 0 ω) (Q x) := by
      refine Integrable.of_bound ?_ |u x| ?_
      · exact (hN_meas.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval 0)).aestronglyMeasurable
      · filter_upwards [hstart] with ω hω0
        have hN0 : N 0 ω = u x := by simp [N, hω0, hx]
        rw [hN0]
        simp [Real.norm_eq_abs]
    have hY_int (r : ℝ≥0) : Integrable (fun ω ↦ stoppedProcess N (σ n) r ω - N 0 ω) (Q x) :=
      (hM_int r).sub hN0_int
    have hY_strong : StronglyAdapted 𝓕 (fun t ω ↦ stoppedProcess N (σ n) t ω - N 0 ω) := by
      have hN0_strong : StronglyAdapted 𝓕 (fun _ ω ↦ N 0 ω) := fun t ↦
        (hN_strong 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t))
      exact (hM_strong n).sub hN0_strong
    refine ⟨hY_strong, fun i j hij ↦ ?_⟩
    have hBamb : ∀ {B : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))},
        MeasurableSet[𝓕 i] B → MeasurableSet B := fun {B} hB ↦ (𝓕.le i) B hB
    -- The set integral identity for the stopped process.
    have hSet : ∀ B : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))),
        MeasurableSet[𝓕 i] B →
        ∫ ω in B, stoppedProcess N (σ n) j ω ∂Q x =
          ∫ ω in B, stoppedProcess N (σ n) i ω ∂Q x := by
      intro B hB
      have hBm : MeasurableSet B := hBamb hB
      -- the mixed stopping time
      let τB : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
        fun ω ↦ if ω ∈ B then (j : WithTop ℝ≥0) else (i : WithTop ℝ≥0)
      have hτBstop : IsStoppingTime 𝓕 τB := by
        classical
        have hEq : Bᶜ.piecewise (fun _ : ContinuousPath (EuclideanSpace ℝ (Fin d)) => (i : WithTop ℝ≥0))
            (fun _ => (j : WithTop ℝ≥0)) = τB := by
          funext ω
          by_cases hω : ω ∈ B
          · have hω' : ω ∉ Bᶜ := by simpa using hω
            dsimp only [τB]
            rw [Set.piecewise_eq_of_notMem _ _ _ hω', ite_eq_left hω]
          · have hω' : ω ∈ Bᶜ := by simpa using hω
            dsimp only [τB]
            rw [Set.piecewise_eq_of_mem _ _ _ hω', ite_eq_right hω]
        rw [← hEq]
        exact isStoppingTime_piecewise_const hij hB.compl
      let ρB : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
        fun ω ↦ min (σ n ω) (τB ω)
      have hρBstop : IsStoppingTime 𝓕 ρB := (hσstop n).min hτBstop
      have hρBbdd : IsAEBoundedTime (Q x) ρB := by
        refine ⟨(n : ℝ≥0), Eventually.of_forall fun ω ↦ ?_⟩
        exact (min_le_left _ _).trans (min_le_right _ _)
      have hρBK : ∀ᵐ ω ∂Q x, ∀ r : ℝ≥0, (r : WithTop ℝ≥0) ≤ ρB ω →
          ω.1 r ∈ closure (A (n0 + n)) := by
        filter_upwards [hpath n] with ω hω r hr
        exact hω r (hr.trans (min_le_left _ _))
      have hDynB := integral_eval_stoppingTime_eq_of_harmonicOnNhd hQ hD hu hK hKD
        hρBstop hρBbdd hρBK
      -- the stopping time at `i`
      let ρs : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
        fun ω ↦ min (σ n ω) (i : WithTop ℝ≥0)
      have hρsstop : IsStoppingTime 𝓕 ρs := (hσstop n).min_const i
      have hρsbdd : IsAEBoundedTime (Q x) ρs := by
        refine ⟨(n : ℝ≥0), Eventually.of_forall fun ω ↦ ?_⟩
        exact (min_le_left _ _).trans (min_le_right _ _)
      have hρsK : ∀ᵐ ω ∂Q x, ∀ r : ℝ≥0, (r : WithTop ℝ≥0) ≤ ρs ω →
          ω.1 r ∈ closure (A (n0 + n)) := by
        filter_upwards [hpath n] with ω hω r hr
        exact hω r (hr.trans (min_le_left _ _))
      have hDyns := integral_eval_stoppingTime_eq_of_harmonicOnNhd hQ hD hu hK hKD
        hρsstop hρsbdd hρsK
      have hσfin : ∀ ω, σ n ω < ⊤ := fun ω ↦
        lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top (n : ℝ≥0))
      -- pointwise identification of `M r` on good paths
      have hM_eq : ∀ᵐ ω ∂Q x, ∀ r : ℝ≥0,
          stoppedProcess N (σ n) r ω = u (ω.1 (min r ((σ n ω).untopD 0))) := by
        filter_upwards [hpath n] with ω hω r
        have hmin : (min (r : WithTop ℝ≥0) (σ n ω)).untopA =
            min r ((σ n ω).untopD 0) :=
          untopA_min_eq_min_untopD (ne_of_lt (hσfin ω))
        change D.indicator u (ω.1 ((min (r : WithTop ℝ≥0) (σ n ω)).untopA)) = _
        rw [hmin]
        have hmem : ω.1 (min r ((σ n ω).untopD 0)) ∈ closure (A (n0 + n)) := by
          apply hω (min r ((σ n ω).untopD 0))
          rw [← Kallenberg.Internal.Discounted.coe_untopD_of_lt_top (hσfin ω)]
          exact WithTop.coe_le_coe.2 (min_le_right _ _)
        exact Set.indicator_of_mem (hKD hmem) u
      have hρD : ∀ᵐ ω ∂Q x, ∀ q : WithTop ℝ≥0, q ≠ ⊤ →
          (min (σ n ω) q).untopD 0 = min (q.untopD 0) ((σ n ω).untopD 0) := by
        apply Eventually.of_forall
        intro ω q hq
        obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hq
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hσfin ω))
        rw [← hs, show min ((s : ℝ≥0) : WithTop ℝ≥0) ((r : ℝ≥0) : WithTop ℝ≥0) =
            ((min s r : ℝ≥0) : WithTop ℝ≥0) by exact (WithTop.coe_min s r).symm]
        simp only [WithTop.untopD_coe]
        exact (min_comm r s).symm
      have hEqB : (fun ω ↦ u (ω.1 ((ρB ω).untopD 0))) =ᵐ[Q x]
          (fun ω ↦ if ω ∈ B then stoppedProcess N (σ n) j ω
            else stoppedProcess N (σ n) i ω) := by
        filter_upwards [hM_eq, hρD] with ω hMω hρω
        by_cases hωB : ω ∈ B
        · have hτval : τB ω = (j : WithTop ℝ≥0) := by
            dsimp [τB]
            exact ite_eq_left hωB
          have hρval : ρB ω = min (σ n ω) (j : WithTop ℝ≥0) := by
            dsimp [ρB]
            rw [hτval]
            rfl
          have hρD1 : (ρB ω).untopD 0 = min j ((σ n ω).untopD 0) := by
            rw [hρval]
            exact hρω (j : WithTop ℝ≥0) WithTop.coe_ne_top
          rw [ite_eq_left hωB, hρD1, ← hMω j]
        · have hτval : τB ω = (i : WithTop ℝ≥0) := by
            dsimp [τB]
            exact ite_eq_right hωB
          have hρval : ρB ω = min (σ n ω) (i : WithTop ℝ≥0) := by
            dsimp [ρB]
            rw [hτval]
            rfl
          have hρD1 : (ρB ω).untopD 0 = min i ((σ n ω).untopD 0) := by
            rw [hρval]
            exact hρω (i : WithTop ℝ≥0) WithTop.coe_ne_top
          rw [ite_eq_right hωB, hρD1, ← hMω i]
      have hEqs : (fun ω ↦ u (ω.1 ((ρs ω).untopD 0))) =ᵐ[Q x]
          (fun ω ↦ stoppedProcess N (σ n) i ω) := by
        filter_upwards [hM_eq, hρD] with ω hMω hρω
        have hρD1 : (ρs ω).untopD 0 = min i ((σ n ω).untopD 0) := by
          exact hρω (i : WithTop ℝ≥0) WithTop.coe_ne_top
        rw [hρD1, ← hMω i]
      -- from Dynkin to set integrals
      have hInt_s : ∫ ω, stoppedProcess N (σ n) i ω ∂Q x = u x := by
        rw [← hDyns]
        exact integral_congr_ae hEqs.symm
      have hInt_B : ∫ ω in B, stoppedProcess N (σ n) j ω ∂Q x +
          ∫ ω in Bᶜ, stoppedProcess N (σ n) i ω ∂Q x = u x := by
        rw [← hDynB]
        have hEqB' : (fun ω ↦ u (ω.1 ((ρB ω).untopD 0))) =ᵐ[Q x]
            (fun ω ↦ B.indicator (fun ω ↦ stoppedProcess N (σ n) j ω) ω +
              Bᶜ.indicator (fun ω ↦ stoppedProcess N (σ n) i ω) ω) := by
          filter_upwards [hEqB] with ω hω
          by_cases hωB : ω ∈ B
          · rw [ite_eq_left hωB] at hω
            simp [Set.indicator, hωB, hω]
          · rw [ite_eq_right hωB] at hω
            simp [Set.indicator, hωB, hω]
        rw [integral_congr_ae hEqB']
        rw [integral_add ((hM_int j).indicator hBm) ((hM_int i).indicator hBm.compl)]
        rw [integral_indicator hBm, integral_indicator hBm.compl]
      have hInt_compl : ∫ ω in Bᶜ, stoppedProcess N (σ n) i ω ∂Q x =
          u x - ∫ ω in B, stoppedProcess N (σ n) i ω ∂Q x := by
        rw [setIntegral_compl hBm (hM_int i), hInt_s]
      rw [hInt_compl] at hInt_B
      exact eq_of_sub_eq_zero (by linarith)
    -- apply the conditional expectation characterization
    refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le i) (hY_int j) ?_ ?_ ?_).symm
    · intro s hs _
      exact (hY_int i).integrableOn
    · intro s hs _
      have hset := hSet s hs
      have hsub_int : ∀ r : ℝ≥0, IntegrableOn (fun ω ↦ stoppedProcess N (σ n) r ω) s (Q x) :=
        fun r ↦ (hM_int r).integrableOn
      calc
        ∫ ω in s, (stoppedProcess N (σ n) i ω - N 0 ω) ∂Q x
            = ∫ ω in s, stoppedProcess N (σ n) i ω ∂Q x -
                ∫ ω in s, N 0 ω ∂Q x :=
              integral_sub (hsub_int i) hN0_int.integrableOn
        _ = ∫ ω in s, stoppedProcess N (σ n) j ω ∂Q x -
                ∫ ω in s, N 0 ω ∂Q x := by rw [hset]
        _ = ∫ ω in s, (stoppedProcess N (σ n) j ω - N 0 ω) ∂Q x :=
              (integral_sub (hsub_int j) hN0_int.integrableOn).symm
    · exact (hY_strong i).aestronglyMeasurable
  -- assemble the witness
  refine (isContinuousLocalMartingaleBefore_iff_exists_bounded_martingale
    (ζ := domainExitTime D) (M := fun t ω ↦ u (ω.1 t))).2
      ⟨N, σ, hann, fun n ↦ ⟨hM_strong n, hM_mart n, hM_cont n, hM_bdd n⟩, hMN⟩

/-- A measurable, locally bounded function on an open set whose composition with Brownian motion is
a continuous local martingale on `[0, ζ_D)` for every starting point in `D` is harmonic on `D`. -/
theorem recover {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable u)
    (hb : ∀ x ∈ D, ∃ C, ∀ᶠ y in 𝓝 x, |u y| ≤ C)
    (hp : ∀ x ∈ D, IsContinuousLocalMartingaleBefore
      (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous)
      (Q x) (domainExitTime D) (fun t ω ↦ u (ω.1 t))) :
    InnerProductSpace.HarmonicOnNhd u D := by
  by_cases hd : d = 0
  · subst hd
    have hconst : u = fun _ ↦ u 0 := by
      funext y
      congr 1
      exact Subsingleton.elim y 0
    rw [hconst]
    exact InnerProductSpace.harmonicOnNhd_const (s := D) (u 0)
  · have : NeZero d := ⟨hd⟩
    rw [(harmonicOnNhd_iff_hasMeanValueProperty_and_contDiffOn hD u).1]
    refine ⟨?_, hb, ?_⟩
    · exact hm.comp measurable_subtype_coe
    · intro x r hr hball
      let 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous
      have h𝓕rc : 𝓕.IsRightContinuous := by
        unfold 𝓕 Filtration.pathRightCont
        infer_instance
      let τ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
        domainExitTime (Metric.ball x r)
      have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
      let instQxProb : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
      have hxr : x ∈ D := hball (Metric.mem_closedBall_self hr.le)
      have hτlt : ∀ᵐ ω ∂Q x, τ ω < ⊤ ∧
          ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → ω.1 s ∈ Metric.closedBall x r :=
        ae_domainExitTime_ball_lt_top_and_mem_closedBall hQ x hr
      have hω0 : ∀ᵐ ω ∂Q x, ω.1 0 = x := hT.ae_eval_zero x
      have hτD : ∀ᵐ ω ∂Q x, τ ω < domainExitTime D ω := by
        filter_upwards [hτlt, hω0] with ω hτ hω0
        obtain ⟨hfin, hmem⟩ := hτ
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
        have hτt : τ ω = (t : WithTop ℝ≥0) := ht.symm
        have hle : ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ D := by
          intro s hst
          apply hball
          apply hmem s
          rw [hτt]
          exact WithTop.coe_le_coe.2 hst
        have hltD : (t : WithTop ℝ≥0) < domainExitTime D ω :=
          (lt_domainExitTime_iff hD (hω0 ▸ hxr) t).2 hle
        rwa [hτt]
      have hτstop : IsStoppingTime 𝓕 τ :=
        isStoppingTime_domainExitTime Metric.isOpen_ball
      have hbound : ∃ C : ℝ, ∀ y ∈ Metric.closedBall x r, |u y| ≤ C :=
        exists_abs_le_of_isCompact_subset_of_locallyBounded (isCompact_closedBall x r) hball hb
      obtain ⟨C, hC⟩ := hbound
      have hsample := LiveSampling.sample (F := 𝓕) (P := Q x) (ζ := domainExitTime D)
        (M := fun t ω ↦ u (ω.1 t)) (hp x hxr) (c := u x)
        (by filter_upwards [hω0] with ω hω0; simp [hω0])
        hτstop hτD (integrable_const C)
        (by
          filter_upwards [hτlt] with ω hτ t ht
          exact hC (ω.1 t) (hτ.2 t ht))
      have hsphere : ∫ ω, u (ω.1 ((τ ω).untopD 0)) ∂Q x =
          ∫ y, u y ∂sphereUniform x r := by
        exact integral_exit_ball_eq_integral_sphereUniform hQ x hr hm.aestronglyMeasurable
      exact hsphere.symm.trans hsample.2
