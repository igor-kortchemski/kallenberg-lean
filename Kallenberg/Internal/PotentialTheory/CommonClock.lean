/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.ClockIncrements
public import Kallenberg.Internal.PotentialTheory.LawDrift
public import Kallenberg.Internal.PotentialTheory.ShiftFields
public import Kallenberg.Internal.PotentialTheory.ExcessivePathContinuity
-- `import all` for the private `ae_eval_zero_mem_bind`
import all Kallenberg.Internal.PotentialTheory.ExcessivePathContinuity
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.Process.TailEvents
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! # Auxiliary results: Simultaneous clock under all initial laws

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExcessiveFunctionals`.

From a clock `A` built under one reference law, `CommonClock.clock A` is the limit of
`A (t - r) (θ_r ω)` as `r = 1 / (n + 1)` tends to `0`. It is indistinguishable from the compensating
clock of every initial law carried by the domain, so that it serves all these laws together. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- The times `1 / (n + 1)`, which decrease to `0`. -/
private noncomputable def mesh (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

/-- The clock read after a small time: the limit, as `r = 1 / (n + 1)` tends to `0`, of `A (t - r)`
on the path shifted by `r`. The terms with `r ≥ t` are set to `0`. Where the limit does not exist,
the value is arbitrary. -/
noncomputable def CommonClock.clock {E : Type*} [TopologicalSpace E] (A : ℝ≥0 → ContinuousPath E → ℝ) (t : ℝ≥0) (ω : ContinuousPath E) : ℝ :=
  limUnder atTop fun n : ℕ ↦ if 1 / ((n : ℝ≥0) + 1) < t then A (t - 1 / ((n : ℝ≥0) + 1)) (ω.shift (1 / ((n : ℝ≥0) + 1))) else 0

/-- If `A` is adapted, so is the clock read after a small time. -/
theorem CommonClock.adapted_clock {d : ℕ} {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : Adapted (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) A) :
    Adapted (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (CommonClock.clock A) := by
  intro t
  refine @MeasureTheory.measurable_limUnder_real (ContinuousPath (EuclideanSpace ℝ (Fin d)))
    ((Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) t)
    (fun n ω ↦ if 1 / ((n : ℝ≥0) + 1) < t then
      A (t - 1 / ((n : ℝ≥0) + 1)) (ω.shift (1 / ((n : ℝ≥0) + 1))) else 0) fun n ↦ ?_
  by_cases hn : 1 / ((n : ℝ≥0) + 1) < t
  · simp only [ite_eq_left hn]
    have h1 := ShiftFields.measurable_shift_pathRightCont (d := d) (1 / ((n : ℝ≥0) + 1)) (t - 1 / ((n : ℝ≥0) + 1))
    rw [tsub_add_cancel_of_le hn.le] at h1
    exact (hA (t - 1 / ((n : ℝ≥0) + 1))).comp h1
  · simp only [ite_eq_right hn]
    exact measurable_const

/-- If `b` is continuous with `b 0 = 0` and, for all small `r > 0`, the values `a r` are the
increments of `b` after `r`, then `b` is recovered as the limit. -/
private lemma limUnder_increments {b : ℝ≥0 → ℝ} (h0 : b 0 = 0) (hb : Continuous b) {a : ℝ≥0 → ℝ≥0 → ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, ∀ t, b (t + mesh n) = b (mesh n) + a (mesh n) t) (t : ℝ≥0) :
    limUnder atTop (fun n : ℕ ↦ if mesh n < t then a (mesh n) (t - mesh n) else 0) = b t := by
  refine Tendsto.limUnder_eq ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [not_lt_zero, ite_false, h0]
    exact tendsto_const_nhds
  · have h1 : Tendsto (fun n ↦ b t - b (mesh n)) atTop (𝓝 (b t)) := by
      have h2 := (hb.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      rw [h0] at h2
      simpa only [mesh, sub_zero, Function.comp_def] using tendsto_const_nhds.sub h2
    refine h1.congr' ?_
    filter_upwards [ha, (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).eventually (Iio_mem_nhds (pos_iff_ne_zero.2 ht))] with n h3 h4
    have h5 : mesh n < t := by simpa only [mesh] using h4
    have h6 := h3 (t - mesh n)
    rw [tsub_add_cancel_of_le h5.le] at h6
    rw [ite_eq_left h5, h6]
    ring

/-- A continuous local martingale on `[0, ζ)` stays one when the process is changed on a null set.
-/
private lemma martingaleBefore_congr {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} {ζ : Ω → WithTop ℝ≥0}
    {M N : ℝ≥0 → Ω → ℝ} (h : IsContinuousLocalMartingaleBefore F P ζ M) (hMN : ∀ᵐ ω ∂P, ∀ t, N t ω = M t ω) :
    IsContinuousLocalMartingaleBefore F P ζ N := by
  obtain ⟨L, σ, hσ, hL, hML⟩ := h
  refine ⟨L, σ, hσ, hL, ?_⟩
  filter_upwards [hML, hMN] with ω h1 h2 t ht
  rw [h2 t, h1 t ht]

/-- A compensator on `[0, ζ)` stays one when it is changed on a null set. -/
private lemma compensatorBefore_congr {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {P : Measure Ω} {ζ : Ω → WithTop ℝ≥0}
    {Y A B : ℝ≥0 → Ω → ℝ} (h : IsCompensatorBefore F P ζ Y A) (hAB : ∀ᵐ ω ∂P, ∀ t, B t ω = A t ω) : IsCompensatorBefore F P ζ Y B := by
  obtain ⟨Z, C, σ, hσ, hC, hYA⟩ := h
  refine ⟨Z, C, σ, hσ, hC, ?_⟩
  filter_upwards [hYA, hAB] with ω h1 h2 t ht
  rw [h2 t]
  exact h1 t ht

section

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- One clock for all initial laws. Let `A` be a compensator of `-f(X)` on `[0, ζ_D)` under a
reference law `m` equivalent to Lebesgue measure on `D`, with regular paths. Then, for every initial
law `μ` carried by `D`, the clock `CommonClock.clock A` is almost surely null at `0`, nondecreasing,
continuous and constant from `ζ_D` on, its sum with `f(X)` is a continuous local martingale on
`[0, ζ_D)`, and it is a compensator of `-f(X)` there. -/
theorem CommonClock.clock_spec (hQ : IsBrownianFamily Q) (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    (hfin : ∀ x ∈ D, f x ≠ ∞) {m : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure m] (hm : m ≪ volume.restrict D)
    (hm' : volume.restrict D ≪ m) {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsCompensatorBefore (Filtration.pathRightCont Continuous) (m.bind Q) (domainExitTime D) (fun t ω ↦ -valueInDomain D f t ω) A)
    (hr : ∀ᵐ ω ∂m.bind Q, A 0 ω = 0 ∧ Monotone (fun t ↦ A t ω) ∧ Continuous (fun t ↦ A t ω) ∧
      ∀ s t : ℝ≥0, domainExitTime D ω ≤ s → s ≤ t → A t ω = A s ω)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμ : μ Dᶜ = 0) :
    (∀ᵐ ω ∂μ.bind Q, CommonClock.clock A 0 ω = 0 ∧ Monotone (fun t ↦ CommonClock.clock A t ω) ∧
      Continuous (fun t ↦ CommonClock.clock A t ω) ∧
        ∀ s t : ℝ≥0, domainExitTime D ω ≤ s → s ≤ t → CommonClock.clock A t ω = CommonClock.clock A s ω) ∧
      IsContinuousLocalMartingaleBefore (Filtration.pathRightCont Continuous) (μ.bind Q) (domainExitTime D)
        (fun t ω ↦ valueInDomain D f t ω + CommonClock.clock A t ω) ∧
      IsCompensatorBefore (Filtration.pathRightCont Continuous) (μ.bind Q) (domainExitTime D) (fun t ω ↦ -valueInDomain D f t ω)
        (CommonClock.clock A) := by
  obtain ⟨B, hBad, hBr, hBm, hBc⟩ := LawDrift.law_clock hQ hD hf hfin μ hμ
  have hinc := ae_all_iff.2 fun n : ℕ ↦ ClockIncrements.increment hQ hD hf hfin hm hm' μ hBad hA hBm hr hBr (Nat.one_div_pos_of_nat (α := ℝ≥0) (n := n))
  have heq : ∀ᵐ ω ∂μ.bind Q, ∀ t, CommonClock.clock A t ω = B t ω := by
    filter_upwards [hinc, hBr, ae_eval_zero_mem_bind hQ hD hμ] with ω h1 h2 h3 t
    have hpos : ((0 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω := domainExitTime_pos_of_mem hD h3
    have hev : ∀ᶠ n in atTop, ((mesh n : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω := by
      simpa only [mesh, Function.comp_def] using
        ((WithTop.continuous_coe.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))).eventually (Iio_mem_nhds hpos)
    exact limUnder_increments (a := fun r t ↦ A t (ω.shift r)) h2.1 h2.2.2.1 (hev.mono fun n hn ↦ h1 n hn) t
  refine ⟨?_, martingaleBefore_congr hBm ?_, compensatorBefore_congr hBc heq⟩
  · filter_upwards [heq, hBr] with ω h1 h2
    simpa only [h1] using h2
  · filter_upwards [heq] with ω h1 t
    rw [h1 t]

/-- [kallenberg2021], Theorem 34.29, existence: for a function `f` excessive and finite on an open
set `D`, there is a continuous additive functional `A` of Brownian motion killed at the exit from
`D`, the same for all starting points, such that `f(X) + A` is a continuous local martingale on
`[0, ζ_D)` under `P_x` for every `x ∈ D`; and `A` is a compensator of `-f(X)` on `[0, ζ_D)` for
every initial law on `D`. -/
theorem exists_isKilledAdditiveFunctional_isContinuousLocalMartingaleBefore (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) (hfin : ∀ x ∈ D, f x ≠ ∞) :
    ∃ A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ, IsKilledAdditiveFunctional Q D A ∧
      (∀ x ∈ D, IsContinuousLocalMartingaleBefore (Filtration.pathRightCont Continuous) (Q x) (domainExitTime D)
        fun t ω ↦ valueInDomain D f t ω + A t ω) ∧
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ], μ Dᶜ = 0 →
        IsCompensatorBefore (Filtration.pathRightCont Continuous) (μ.bind Q) (domainExitTime D) (fun t ω ↦ -valueInDomain D f t ω) A := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ _ ↦ 0, ⟨fun _ ↦ measurable_const, fun x ↦ x.2.elim, fun x ↦ x.2.elim, fun x ↦ x.2.elim, fun x ↦ x.2.elim, fun x ↦ x.2.elim⟩,
      fun x hx ↦ hx.elim, fun μ _ hμ ↦ ?_⟩
    rw [Set.compl_empty, measure_univ] at hμ
    exact (one_ne_zero hμ).elim
  -- the reference law
  have hv : NeZero ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D) :=
    ⟨fun h ↦ (hD.measure_pos volume hne).ne' (Measure.restrict_eq_zero.1 h)⟩
  set m := ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict D).toFinite with hmdef
  have hmp : IsProbabilityMeasure m := inferInstance
  have hm : m ≪ volume.restrict D := toFinite_absolutelyContinuous _
  have hm' : volume.restrict D ≪ m := absolutelyContinuous_toFinite _
  have hmD : m Dᶜ = 0 := hm (by rw [Measure.restrict_apply hD.measurableSet.compl, Set.compl_inter_self, measure_empty])
  obtain ⟨A, hAad, hAr, -, hAc⟩ := LawDrift.law_clock hQ hD hf hfin m hmD
  have hCad := CommonClock.adapted_clock hAad
  have hspec (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμ : μ Dᶜ = 0) :=
    CommonClock.clock_spec hQ hD hf hfin hm hm' hAc hAr μ hμ
  have hdirac {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) : Measure.dirac x Dᶜ = 0 := by
    rw [Measure.dirac_apply' _ hD.measurableSet.compl]
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx) _
  have hbind (x : EuclideanSpace ℝ (Fin d)) : (Measure.dirac x).bind Q = Q x := Measure.dirac_bind Q.measurable x
  have hpath (x : D) := (hspec (Measure.dirac x.1) (hdirac x.2)).1
  simp only [hbind] at hpath
  refine ⟨CommonClock.clock A, ⟨hCad, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x s ↦ ?_⟩, fun x hx ↦ ?_, fun μ _ hμ ↦ (hspec μ hμ).2.2⟩
  · rw [Kernel.comap_apply]
    exact (hpath x).mono fun ω h ↦ h.1
  · rw [Kernel.comap_apply]
    exact (hpath x).mono fun ω h ↦ h.2.1
  · rw [Kernel.comap_apply]
    exact (hpath x).mono fun ω h ↦ h.2.2.1
  · rw [Kernel.comap_apply]
    exact (hpath x).mono fun ω h ↦ h.2.2.2
  · rw [Kernel.comap_apply]
    rcases eq_or_ne s 0 with rfl | hs
    · filter_upwards [hpath x] with ω h t _
      have hshift : ContinuousPath.shift 0 ω = ω := Subtype.ext (funext fun u ↦ congrArg ω.1 (add_zero u))
      rw [hshift, h.1, zero_add, zero_add]
    · obtain ⟨h1, h2, -⟩ := hspec (Measure.dirac x.1) (hdirac x.2)
      obtain ⟨h3, -, h4⟩ := hspec m hmD
      have h5 := ClockIncrements.increment hQ hD hf hfin hm hm' (Measure.dirac x.1) hCad h4 h2 h3 h1 (pos_iff_ne_zero.2 hs)
      rw [hbind] at h5
      filter_upwards [h5] with ω h6 t ht
      rw [add_comm s t]
      exact h6 ht t
  · have h1 := (hspec (Measure.dirac x) (hdirac hx)).2.1
    rwa [hbind] at h1

end

end Kallenberg.Internal.PotentialTheory
