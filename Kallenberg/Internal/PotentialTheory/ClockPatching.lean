/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.GreenExhaustion
public import Kallenberg.Internal.PotentialTheory.InnerMoments
public import Kallenberg.Internal.PotentialTheory.SplitUniqueness
public import Kallenberg.Internal.PotentialTheory.StoppedClock
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Auxiliary results: Compatible clocks and unbounded domains

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`.

The clocks of an increasing sequence of balls agree, two by two, up to the exit from the smaller
ball. Their pointwise limit is therefore eventually constant on every compact time interval, and it
is a continuous additive functional of Brownian motion without killing. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace ClockPatching

/-- Two processes that agree up to the time `τ` agree when they are stopped at `τ`. -/
private lemma stoppedProcess_congr {Ω : Type*} {A B : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → A t ω = B t ω) (t : ℝ≥0) : stoppedProcess A τ t ω = stoppedProcess B τ t ω := by
  simp only [stoppedProcess]
  exact h _ (by rw [Kallenberg.Internal.StochasticCalculus.coe_untopA_min]; exact min_le_right _ _)

section Balls

variable {d : ℕ}

/-- The balls that exhaust the space. -/
private def ball (d n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (n + 1)

private lemma monotone_ball : Monotone (ball d) := fun m n h ↦
  Metric.ball_subset_ball (by have : (m : ℝ) ≤ n := Nat.cast_le.2 h
                              linarith)

private lemma exists_mem_ball (x : EuclideanSpace ℝ (Fin d)) : ∃ n, x ∈ ball d n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact ⟨n, mem_ball_zero_iff.2 (hn.trans (lt_add_one _))⟩

/-- A path stays in the large balls during any given compact time interval. -/
private lemma eventually_lt_domainExitTime_ball (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) :
    ∀ᶠ n in atTop, (t : WithTop ℝ≥0) < domainExitTime (ball d n) ω := by
  obtain ⟨n, hn⟩ := (lt_domainExitTime_iff_exists_of_increasing isOpen_univ
    (fun n ↦ (Metric.isOpen_ball : IsOpen (ball d n))) (fun n ↦ monotone_ball n.le_succ)
    (by simpa only [ball] using Metric.iUnion_ball_nat_succ (0 : EuclideanSpace ℝ (Fin d)))
    (Set.mem_univ (ω.1 0)) t).1 ((lt_domainExitTime_iff isOpen_univ (Set.mem_univ _) t).2 fun _ _ ↦ Set.mem_univ _)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hn.trans_le (domainExitTime_le_of_subset (monotone_ball hm) ω)

end Balls

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} {ν : Measure (EuclideanSpace ℝ (Fin d))}

/-- Two clocks, for open sets `V ⊆ D`, with the same finite mean `G^V ν` at the exit from `V`, agree
up to this exit. -/
private lemma compatible (hQ : IsBrownianFamily Q) {V D : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V) (hD : IsOpen D) (hVD : V ⊆ D)
    {A B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ} (hA : IsKilledAdditiveFunctional Q V A) (hB : IsKilledAdditiveFunctional Q D B)
    (hfin : ∀ x ∈ V, greenPotential Q V ν x ≠ ∞)
    (hAm : ∀ x ∈ V, ∫⁻ ω, terminalValue (stoppedProcess A (domainExitTime V)) ω ∂Q x = greenPotential Q V ν x)
    (hBm : ∀ x ∈ V, ∫⁻ ω, terminalValue (stoppedProcess B (domainExitTime V)) ω ∂Q x = greenPotential Q V ν x)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ V) :
    ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ domainExitTime V ω → A t ω = B t ω := by
  obtain ⟨hC, hCB⟩ := StoppedClock.cut hQ hD hV hVD hB
  have hpA : ∀ y ∈ V, additivePotential Q A 0 y = greenPotential Q V ν y := fun y hy ↦ by
    rw [StoppedClock.total hQ hV hA hy, ← hAm y hy]
    refine lintegral_congr_ae ?_
    filter_upwards [hA.ae_eq_of_lifetime_le ⟨y, hy⟩] with ω hω
    refine iSup_congr fun t ↦ congrArg ENNReal.ofReal ?_
    rcases le_total (t : WithTop ℝ≥0) (domainExitTime V ω) with h | h
    · exact (stoppedProcess_eq_of_le (i := t) h).symm
    · have h1 := Kallenberg.Internal.StochasticCalculus.coe_untopA_min t (domainExitTime V ω)
      exact hω _ t (h1.trans (min_eq_right h)).ge (WithTop.coe_le_coe.1 (h1.trans_le (min_le_left _ _)))
  have hpC : ∀ y ∈ V, additivePotential Q (stoppedProcess (Kallenberg.Internal.LocalTime.leftVersion B) (domainExitTime V)) 0 y =
      greenPotential Q V ν y := fun y hy ↦ by
    rw [StoppedClock.total hQ hV hC hy, ← hBm y hy]
    refine lintegral_congr_ae ?_
    filter_upwards [hCB y hy] with ω hω
    exact iSup_congr fun t ↦ congrArg ENNReal.ofReal (hω t)
  have hsame := SplitUniqueness.same hQ hV hA hC (fun y hy ↦ hpA y hy ▸ hfin y hy) (fun y hy ↦ (hpA y hy).trans (hpC y hy).symm) x hx
  filter_upwards [hsame, hCB x hx] with ω h1 h2 t ht
  rw [h1 t, h2 t, stoppedProcess_eq_of_le (i := t) ht]

/-- The pointwise limit of a sequence of processes. -/
private noncomputable def limitClock {Ω : Type*} (A : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := limUnder atTop fun n ↦ A n t ω

private lemma limitClock_eq {Ω : Type*} {A : ℕ → ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} {c : ℝ} (h : ∀ᶠ n in atTop, A n t ω = c) :
    limitClock A t ω = c :=
  (tendsto_const_nhds.congr' (h.mono fun _ hn ↦ hn.symm)).limUnder_eq

private lemma measurable_limitClock {Ω : Type*} {m : MeasurableSpace Ω} {A : ℕ → ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (h : ∀ n, Measurable (A n t)) :
    Measurable (limitClock A t) :=
  (StronglyMeasurable.limUnder fun n ↦ (h n).stronglyMeasurable).measurable

/-- If the clocks of the balls agree two by two up to the exit from the smaller ball, their limit
agrees with each of them up to the exit. -/
private lemma ae_limitClock_eq {A : ℕ → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (h : ∀ m n, m ≤ n → ∀ x ∈ ball d m, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ domainExitTime (ball d m) ω → A m t ω = A n t ω)
    {N : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball d N) :
    ∀ᵐ ω ∂Q x, ∀ n, N ≤ n → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ domainExitTime (ball d n) ω → limitClock A t ω = A n t ω := by
  have h1 : ∀ᵐ ω ∂Q x, ∀ m n, N ≤ m → m ≤ n → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ domainExitTime (ball d m) ω → A m t ω = A n t ω := by
    simp only [ae_all_iff (ι := ℕ)]
    refine fun m n ↦ ae_all_iff.2 fun hm ↦ ae_all_iff.2 fun hmn ↦ h m n hmn x (monotone_ball hm hx)
  filter_upwards [h1] with ω hω n hn t ht
  refine limitClock_eq ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (hω n m hn hm t ht).symm

/-- The limit of compatible clocks of the balls is a continuous additive functional of the motion
without killing. -/
private lemma isContinuousPathAdditiveFunctional_limitClock {A : ℕ → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : ∀ n, IsKilledAdditiveFunctional Q (ball d n) (A n))
    (h : ∀ m n, m ≤ n → ∀ x ∈ ball d m, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ domainExitTime (ball d m) ω → A m t ω = A n t ω) :
    IsContinuousPathAdditiveFunctional Q (limitClock A) := by
  -- for every time, a large ball in which the path stays
  have hlarge (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (N : ℕ) (t : ℝ≥0) :
      ∃ n, N ≤ n ∧ (t : WithTop ℝ≥0) < domainExitTime (ball d n) ω :=
    ((eventually_ge_atTop N).and (eventually_lt_domainExitTime_ball ω t)).exists
  refine ⟨fun t ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x s ↦ ?_⟩
  · exact measurable_limitClock fun n ↦ (hA n).adapted t
  · obtain ⟨N, hN⟩ := exists_mem_ball x
    filter_upwards [ae_limitClock_eq h hN, (hA N).ae_zero ⟨x, hN⟩] with ω h1 h2
    exact (h1 N le_rfl 0 zero_le).trans h2
  · obtain ⟨N, hN⟩ := exists_mem_ball x
    have h3 : ∀ᵐ ω ∂Q x, ∀ n, N ≤ n → Monotone fun t ↦ A n t ω :=
      ae_all_iff.2 fun n ↦ ae_all_iff.2 fun hn ↦ (hA n).ae_monotone ⟨x, monotone_ball hn hN⟩
    filter_upwards [ae_limitClock_eq h hN, h3] with ω h1 h2 s t hst
    obtain ⟨n, hn, ht⟩ := hlarge ω N t
    change limitClock A s ω ≤ limitClock A t ω
    rw [h1 n hn t ht.le, h1 n hn s ((WithTop.coe_le_coe.2 hst).trans ht.le)]
    exact h2 n hn hst
  · obtain ⟨N, hN⟩ := exists_mem_ball x
    have h3 : ∀ᵐ ω ∂Q x, ∀ n, N ≤ n → Continuous fun t ↦ A n t ω :=
      ae_all_iff.2 fun n ↦ ae_all_iff.2 fun hn ↦ (hA n).ae_continuous ⟨x, monotone_ball hn hN⟩
    filter_upwards [ae_limitClock_eq h hN, h3] with ω h1 h2
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    obtain ⟨n, hn, ht⟩ := hlarge ω N (t + 1)
    refine (h2 n hn).continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs
    exact (h1 n hn s ((WithTop.coe_le_coe.2 (Set.mem_Iio.1 hs).le).trans ht.le)).symm
  · exact ae_of_all _ fun ω s t hs _ ↦ absurd hs (not_le_of_gt (WithTop.coe_lt_top s))
  · obtain ⟨N, hN⟩ := exists_mem_ball x
    have h3 : ∀ᵐ ω ∂Q x, ∀ n, N ≤ n → ∀ t : ℝ≥0, (s : WithTop ℝ≥0) < domainExitTime (ball d n) ω →
        A n (s + t) ω = A n s ω + A n t (ContinuousPath.shift s ω) :=
      ae_all_iff.2 fun n ↦ ae_all_iff.2 fun hn ↦ (hA n).ae_add ⟨x, monotone_ball hn hN⟩ s
    filter_upwards [ae_limitClock_eq h hN, h3] with ω h1 h2 t _
    -- the clocks at the time `t` on the shifted path are eventually constant
    have h4 : limitClock A t (ContinuousPath.shift s ω) = limitClock A (s + t) ω - limitClock A s ω := by
      refine limitClock_eq ?_
      filter_upwards [eventually_ge_atTop N, eventually_lt_domainExitTime_ball ω (s + t)] with n hn ht
      have hs : (s : WithTop ℝ≥0) < domainExitTime (ball d n) ω := (WithTop.coe_le_coe.2 le_self_add).trans_lt ht
      rw [h1 n hn _ ht.le, h1 n hn _ hs.le, h2 n hn t hs, add_sub_cancel_left]
    rw [h4, add_sub_cancel]

/-- The mean of the limit of compatible clocks at the exit from an arbitrary open set. -/
private lemma lintegral_limitClock (hQ : IsBrownianFamily Q) {A : ℕ → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : ∀ n, IsKilledAdditiveFunctional Q (ball d n) (A n))
    (hm : ∀ n, ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V → V ⊆ ball d n → ∀ x ∈ V,
      ∫⁻ ω, terminalValue (stoppedProcess (A n) (domainExitTime V)) ω ∂Q x = greenPotential Q V ν x)
    (h : ∀ m n, m ≤ n → ∀ x ∈ ball d m, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ domainExitTime (ball d m) ω → A m t ω = A n t ω)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∫⁻ ω, terminalValue (stoppedProcess (limitClock A) (domainExitTime D)) ω ∂Q x = greenPotential Q D ν x := by
  have hL := isContinuousPathAdditiveFunctional_limitClock hA h
  obtain ⟨N, hN⟩ := exists_mem_ball x
  let V : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ D ∩ ball d (n + N)
  have hVo (n : ℕ) : IsOpen (V n) := hD.inter Metric.isOpen_ball
  have hVm : Monotone V := fun m n hmn ↦ Set.inter_subset_inter_right D (monotone_ball (Nat.add_le_add_right hmn N))
  have hVu : ⋃ n, V n = D := by
    have hunion : ⋃ n, ball d n = Set.univ := by
      simpa only [ball] using Metric.iUnion_ball_nat_succ (0 : EuclideanSpace ℝ (Fin d))
    rw [← Set.inter_iUnion, monotone_ball.iUnion_nat_add N, hunion, Set.inter_univ]
  have h1 := StoppedClock.limitStops (P := Q x) (A := limitClock A) (σ := fun n ↦ domainExitTime (V n)) (ζ := domainExitTime D)
    (fun t ↦ (hL.adapted t).mono (Filtration.le _ t) le_rfl) (hL.ae_continuous x) (fun n ↦ measurable_domainExitTime (hVo n))
    (ae_of_all _ fun ω m n hmn ↦ domainExitTime_le_of_subset (hVm hmn) ω) (by
      filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω h0
      rw [← domainExitTime_eq_iSup_of_increasing hD hVo (fun n ↦ hVm n.le_succ) hVu (h0 ▸ hx)]
      exact tendsto_atTop_iSup fun m n hmn ↦ domainExitTime_le_of_subset (hVm hmn) ω)
  refine tendsto_nhds_unique h1 ((GreenExhaustion.exhaust hQ hD hVo hVm hVu ν hx).congr fun n ↦ ?_)
  have hxn : x ∈ V n := ⟨hx, monotone_ball (Nat.le_add_left N n) hN⟩
  rw [← hm (n + N) (V n) (hVo n) Set.inter_subset_right x hxn]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_limitClock_eq h hN] with ω hω
  refine iSup_congr fun t ↦ congrArg ENNReal.ofReal (stoppedProcess_congr (fun s hs ↦ ?_) t)
  exact (hω (n + N) (Nat.le_add_left N n) s (hs.trans (domainExitTime_le_of_subset Set.inter_subset_right ω))).symm

end ClockPatching

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} {ν : Measure (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Proposition 34.32 (i): let `ν` be a measure on `ℝ^d` such that `G^D ν` is
bounded for every bounded open set `D`. Then there is a continuous additive functional `A` of
Brownian motion such that `E_x A_{ζ_D} = G^D ν(x)` for every open set `D`, bounded or not, and every
`x ∈ D`. For an unbounded `D` both sides may be infinite. -/
theorem exists_isContinuousPathAdditiveFunctional_lintegral_eq_greenPotential (hQ : IsBrownianFamily Q) (hν : HasBoundedGreenPotentials Q ν) :
    ∃ A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ, IsContinuousPathAdditiveFunctional Q A ∧
      ∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D → ∀ x ∈ D,
        ∫⁻ ω, terminalValue (stoppedProcess A (domainExitTime D)) ω ∂Q x = greenPotential Q D ν x := by
  choose A hA hm using fun n ↦ InnerMoments.exists_isKilledAdditiveFunctional_lintegral_eq_greenPotential hQ hν
    (D := ClockPatching.ball d n) Metric.isOpen_ball Metric.isBounded_ball
  have h : ∀ m n, m ≤ n → ∀ x ∈ ClockPatching.ball d m, ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ domainExitTime (ClockPatching.ball d m) ω → A m t ω = A n t ω := fun m n hmn x hx ↦ by
    have hsub := ClockPatching.monotone_ball (d := d) hmn
    obtain ⟨C, hC⟩ := hν (ClockPatching.ball d m) Metric.isOpen_ball Metric.isBounded_ball
    exact ClockPatching.compatible hQ Metric.isOpen_ball Metric.isOpen_ball hsub (hA m) (hA n)
      (fun y hy ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hC y hy)) (hm m _ Metric.isOpen_ball subset_rfl)
      (hm n _ Metric.isOpen_ball hsub) hx
  exact ⟨ClockPatching.limitClock A, ClockPatching.isContinuousPathAdditiveFunctional_limitClock hA h,
    fun D hD x hx ↦ ClockPatching.lintegral_limitClock hQ hA hm h hD hx⟩

end Kallenberg.Internal.PotentialTheory
