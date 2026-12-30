/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Partitions
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralConvergence
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Partition step processes and square-sum estimates

Deterministic partition step processes, the Riemann-sum approximation of the stochastic
integral, and estimates for sums of squared increments along dyadic partitions.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Step processes from deterministic partitions -/

section PartitionStep

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The step process associated with a deterministic partition `0 = s 0 ≤ ⋯ ≤ s κ = t` and the
integrand values `H (s k)`. -/
private noncomputable def partitionStepProcess {κ : ℕ} (s : ℕ → ℝ≥0) (H : ℝ≥0 → Ω → ℝ)
    (hmono : ∀ k < κ, s k ≤ s (k + 1)) (hH : Adapted 𝓕 H) : StepProcess 𝓕 where
  length := κ
  time := fun k _ => (s k.val : WithTop ℝ≥0)
  coeff := fun k ω => H (s k.val) ω
  isStoppingTime := fun k => isStoppingTime_const 𝓕 (s k.val)
  mono := fun ω k l hkl =>
    WithTop.coe_le_coe.2 (monotone_partition hmono (Fin.le_iff_val_le_val.mp hkl) (by omega))
  measurable_coeff := fun k => by
    rw [ambientSpace_isStoppingTime_const]
    exact hH (s k.val)

/-- Values of `partitionStepProcess`: the sum of `H (s k)` over the intervals `(s k, s (k + 1)]`
containing the time. -/
private lemma partitionStepProcess_toProcess {κ : ℕ} (s : ℕ → ℝ≥0) (H : ℝ≥0 → Ω → ℝ)
    (hmono : ∀ k < κ, s k ≤ s (k + 1)) (hH : Adapted 𝓕 H) (r : ℝ≥0) (ω : Ω) :
    (partitionStepProcess s H hmono hH).toProcess r ω =
      ∑ k ∈ Finset.range κ, if s k < r ∧ r ≤ s (k + 1) then H (s k) ω else 0 := by
  simp only [StepProcess.toProcess, partitionStepProcess, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [← Fin.sum_univ_eq_sum_range (fun k => if s k < r ∧ r ≤ s (k + 1) then H (s k) ω else 0) κ]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.val_castSucc, Fin.val_succ, WithTop.coe_lt_coe, WithTop.coe_le_coe]

/-- In a partition, at most one interval `(s k, s (k + 1)]` contains a given time. -/
private lemma partitionStepProcess_interval_unique {κ : ℕ} {s : ℕ → ℝ≥0}
    (hmono : ∀ k < κ, s k ≤ s (k + 1)) {r : ℝ≥0} {k l : Fin κ}
    (hk : s k.val < r ∧ r ≤ s (k.val + 1)) (hl : s l.val < r ∧ r ≤ s (l.val + 1)) : k = l := by
  have hle : ∀ {a b : ℕ}, a ≤ b → b ≤ κ → s a ≤ s b := monotone_partition hmono
  rcases lt_trichotomy k.val l.val with hlt | heq | hgt
  · have h1 : s (k.val + 1) ≤ s l.val := hle (Nat.succ_le_of_lt hlt) (le_of_lt l.isLt)
    exact absurd (h1.trans_lt hl.1) (not_lt.2 hk.2)
  · exact Fin.ext heq
  · have h1 : s (l.val + 1) ≤ s k.val := hle (Nat.succ_le_of_lt hgt) (le_of_lt k.isLt)
    exact absurd (h1.trans_lt hk.1) (not_lt.2 hl.2)

/-- In a partition `0 = s 0 ≤ ⋯ ≤ s κ = t`, a positive time `r ≤ t` lies in some interval
`(s k, s (k + 1)]` with `k < κ`. -/
private lemma partitionStepProcess_exists_index {κ : ℕ} {s : ℕ → ℝ≥0} {t r : ℝ≥0}
    (hs0 : s 0 = 0) (hst : s κ = t) (hmono : ∀ k < κ, s k ≤ s (k + 1))
    (hr0 : 0 < r) (hrt : r ≤ t) :
    ∃ k : Fin κ, s k.val < r ∧ r ≤ s (k.val + 1) := by
  have hle : ∀ {a b : ℕ}, a ≤ b → b ≤ κ → s a ≤ s b := monotone_partition hmono
  have hκ : 0 < κ := by
    by_contra h
    have hκ0 : κ = 0 := Nat.eq_zero_of_not_pos h
    have ht0 : t = 0 := by rw [← hst, hκ0, hs0]
    rw [ht0] at hrt
    exact not_le_of_gt hr0 hrt
  let T : Finset ℕ := (Finset.range κ).filter fun k => s k < r
  have hT : T.Nonempty := ⟨0, by simp [T, hs0, hr0, hκ]⟩
  let j := T.max' hT
  have hjT : j ∈ T := Finset.max'_mem T hT
  have hjκ : j < κ := (Finset.mem_range.mp (Finset.mem_filter.mp hjT).1)
  have hjr : s j < r := (Finset.mem_filter.mp hjT).2
  have hnext : r ≤ s (j + 1) := by
    by_contra hlt
    have hlt' : s (j + 1) < r := not_le.1 hlt
    by_cases hjc : j + 1 < κ
    · have hmem : j + 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjc, hlt'⟩
      have hlemax : j + 1 ≤ j := Finset.le_max' T (j + 1) hmem
      omega
    · have hjeq : j + 1 = κ := by omega
      rw [hjeq, hst] at hlt'
      exact not_le_of_gt hlt' hrt
  exact ⟨⟨j, hjκ⟩, hjr, hnext⟩

/-- A partition of `[0, t]` gives zero step process value after `t`. -/
private lemma partitionStepProcess_toProcess_eq_zero_of_lt {κ : ℕ} {s : ℕ → ℝ≥0} {t r : ℝ≥0}
    (H : ℝ≥0 → Ω → ℝ) (hmono : ∀ k < κ, s k ≤ s (k + 1)) (hH : Adapted 𝓕 H)
    (hst : s κ = t) (hrt : t < r) (ω : Ω) :
    (partitionStepProcess s H hmono hH).toProcess r ω = 0 := by
  rw [partitionStepProcess_toProcess]
  have hzero : ∀ k ∈ Finset.range κ, (if s k < r ∧ r ≤ s (k + 1) then H (s k) ω else 0) = 0 := by
    intro k hk
    have hkκ : k < κ := Finset.mem_range.mp hk
    have hle : s (k + 1) ≤ t := by
      have h1 := monotone_partition hmono (Nat.succ_le_of_lt hkκ) (le_of_eq rfl : κ ≤ κ)
      simpa [hst] using h1
    have : ¬ (r ≤ s (k + 1)) := not_le.2 (hle.trans_lt hrt)
    simp [this]
  exact Finset.sum_eq_zero hzero

/-- At a time in an interval `(s k, s (k + 1)]`, the partition step process equals `H (s k)`. -/
private lemma partitionStepProcess_toProcess_apply_of_interval {κ : ℕ} {s : ℕ → ℝ≥0} {r : ℝ≥0}
    (H : ℝ≥0 → Ω → ℝ) (hmono : ∀ k < κ, s k ≤ s (k + 1)) (hH : Adapted 𝓕 H)
    {k : Fin κ} (hk1 : s k.val < r) (hk2 : r ≤ s (k.val + 1)) (ω : Ω) :
    (partitionStepProcess s H hmono hH).toProcess r ω = H (s k.val) ω := by
  rw [partitionStepProcess_toProcess]
  have hsum := Finset.sum_eq_single
    (s := Finset.range κ)
    (f := fun b : ℕ => if s b < r ∧ r ≤ s (b + 1) then H (s b) ω else 0) k.val ?_ ?_
  · simpa [hk1, hk2] using hsum
  · intro b hb hne
    have hbκ : b < κ := Finset.mem_range.mp hb
    have hne' : (⟨b, hbκ⟩ : Fin κ) ≠ k := by
      intro h; exact hne (congrArg Fin.val h)
    have hnot : ¬ (s b < r ∧ r ≤ s (b + 1)) := fun h =>
      hne' (partitionStepProcess_interval_unique hmono h ⟨hk1, hk2⟩)
    simp [hnot]
  · intro hknot
    exact absurd (Finset.mem_range.mpr k.isLt) hknot

/-- At a time in `(0, t]`, the partition step process equals `H` at the left endpoint of the
interval containing the time. -/
private lemma partitionStepProcess_toProcess_apply_of_pos_le {κ : ℕ} {s : ℕ → ℝ≥0} {t r : ℝ≥0}
    (H : ℝ≥0 → Ω → ℝ) (hs0 : s 0 = 0) (hst : s κ = t) (hmono : ∀ k < κ, s k ≤ s (k + 1))
    (hH : Adapted 𝓕 H) (hr0 : 0 < r) (hrt : r ≤ t) (ω : Ω) :
    ∃ k : Fin κ, s k.val < r ∧ r ≤ s (k.val + 1) ∧
      (partitionStepProcess s H hmono hH).toProcess r ω = H (s k.val) ω := by
  obtain ⟨k, hk1, hk2⟩ := partitionStepProcess_exists_index hs0 hst hmono hr0 hrt
  refine ⟨k, hk1, hk2, ?_⟩
  rw [partitionStepProcess_toProcess]
  have hsum := Finset.sum_eq_single
    (s := Finset.range κ)
    (f := fun b : ℕ => if s b < r ∧ r ≤ s (b + 1) then H (s b) ω else 0) k.val ?_ ?_
  · simpa [hk1, hk2] using hsum
  · intro b hb hne
    have hbκ : b < κ := Finset.mem_range.mp hb
    have hne' : (⟨b, hbκ⟩ : Fin κ) ≠ k := by
      intro h; exact hne (congrArg Fin.val h)
    have hnot : ¬ (s b < r ∧ r ≤ s (b + 1)) := fun h =>
      hne' (partitionStepProcess_interval_unique hmono h ⟨hk1, hk2⟩)
    simp [hnot]
  · intro hknot
    exact absurd (Finset.mem_range.mpr k.isLt) hknot

/-- The stopped integral along a constant time is evaluation at the minimum. -/
private lemma stoppedProcess_const_time (X : ℝ≥0 → Ω → ℝ) (c r : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun _ : Ω => (c : WithTop ℝ≥0)) r ω = X (min r c) ω := by
  rw [stoppedProcess]
  change X (min (r : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA ω = X (min r c) ω
  rw [show min (r : WithTop ℝ≥0) (c : WithTop ℝ≥0) = ((min r c : ℝ≥0) : WithTop ℝ≥0) from
    (WithTop.coe_min r c).symm]
  rfl

/-- The running supremum depends only on the values on `[0, t]`. -/
lemma runningSup_congr_on {M M' : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    (h : ∀ s ≤ t, M s ω = M' s ω) : runningSup M t ω = runningSup M' t ω := by
  simp only [runningSup]
  exact iSup_congr fun s => iSup_congr fun hs => by rw [h s hs]

/-- The extended norm is the absolute value after `toReal`. -/
lemma enorm_toReal_eq_abs (x : ℝ) : ‖x‖ₑ.toReal = |x| := by
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.toReal_ofReal (abs_nonneg x)

/-- A sequence `a n ≤ b` with `b - a n ≤ m n` and `m n → 0` tends to `b`. -/
private lemma tendsto_of_le_and_sub_le {a : ℕ → ℝ≥0} {b : ℝ≥0} {m : ℕ → ℝ≥0}
    (hle : ∀ n, a n ≤ b) (hsub : ∀ n, b - a n ≤ m n)
    (hm : Tendsto m atTop (𝓝 0)) : Tendsto a atTop (𝓝 b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hm ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [NNReal.dist_eq]
  have h1 : (a n : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.2 (hle n)
  have h2 : (b : ℝ) - (a n : ℝ) ≤ (m n : ℝ) := by
    have h1 : ((b - a n : ℝ≥0) : ℝ) ≤ (m n : ℝ) := NNReal.coe_le_coe.2 (hsub n)
    rwa [NNReal.coe_sub (hle n)] at h1
  have h3 : |(a n : ℝ) - (b : ℝ)| = (b : ℝ) - (a n : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.2 h1), neg_sub]
  rw [h3]
  have hmn : dist (m n) 0 < ε := hN n hn
  rw [NNReal.dist_eq] at hmn
  have hmn' : (m n : ℝ) < (ε : ℝ) := by
    simpa [abs_of_nonneg (NNReal.coe_nonneg (m n))] using hmn
  exact lt_of_le_of_lt h2 hmn'

/-- The running supremum of an adapted continuous process, in `ℝ`, is strongly progressive. -/
private lemma isStronglyProgressive_runningSup_toReal {H : ℝ≥0 → Ω → ℝ}
    (hHprog : IsStronglyProgressive 𝓕 H) (hHc : ∀ ω, Continuous fun t ↦ H t ω) :
    IsStronglyProgressive 𝓕 fun r ω ↦ (runningSup H r ω).toReal := by
  intro r
  have hfun : (fun p : Set.Iic r × Ω ↦ (runningSup H p.1 p.2).toReal) =
      fun p : Set.Iic r × Ω ↦
        (max ‖H p.1 p.2‖ₑ (⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ p.1), ‖H (q : ℝ≥0) p.2‖ₑ)).toReal := by
    funext p
    rw [runningSup_eq_iSup_rat H p.2 (hHc p.2).isRightContinuous p.1]
  rw [hfun]
  have hmeas : Measurable[Subtype.instMeasurableSpace.prod (𝓕 r)]
      (fun p : Set.Iic r × Ω ↦
        (max ‖H p.1 p.2‖ₑ (⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ p.1), ‖H (q : ℝ≥0) p.2‖ₑ)).toReal) := by
    refine ENNReal.measurable_toReal.comp ?_
    refine Measurable.max ?_ ?_
    · have hm : @Measurable (Set.Iic r × Ω) ℝ (Subtype.instMeasurableSpace.prod (𝓕 r)) inferInstance
          (fun p : Set.Iic r × Ω ↦ H p.1 p.2) := (hHprog r).measurable
      exact continuous_enorm.measurable.comp hm
    · refine Measurable.iSup fun q : ℚ≥0 => ?_
      by_cases hqr : (q : ℝ≥0) ≤ r
      · have hbase : Measurable[Subtype.instMeasurableSpace.prod (𝓕 r)]
            (fun p : Set.Iic r × Ω ↦ ‖H (q : ℝ≥0) p.2‖ₑ) := by
          have hfq : Measurable[𝓕 r] (H (q : ℝ≥0)) :=
            ((hHprog.stronglyAdapted q).measurable).mono (𝓕.mono hqr) le_rfl
          have hsnd : @Measurable (Set.Iic r × Ω) Ω
              (Subtype.instMeasurableSpace.prod (𝓕 r)) (𝓕 r) Prod.snd := measurable_snd
          have hcomp : @Measurable (Set.Iic r × Ω) ℝ
              (Subtype.instMeasurableSpace.prod (𝓕 r)) inferInstance (fun p ↦ H (q : ℝ≥0) p.2) :=
            hfq.comp hsnd
          exact continuous_enorm.measurable.comp hcomp
        have hiteq : (fun p : Set.Iic r × Ω ↦ ⨆ (_ : (q : ℝ≥0) ≤ p.1), ‖H (q : ℝ≥0) p.2‖ₑ) =
            fun p : Set.Iic r × Ω ↦
              if (q : ℝ≥0) ≤ p.1 then ‖H (q : ℝ≥0) p.2‖ₑ else 0 := by
          funext p
          by_cases hp : (q : ℝ≥0) ≤ p.1 <;> simp [hp]
        rw [hiteq]
        have hcond : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 r)]
            {p : Set.Iic r × Ω | (q : ℝ≥0) ≤ p.1} :=
          measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
        exact Measurable.ite hcond hbase measurable_const
      · have hzero : (fun p : Set.Iic r × Ω ↦ ⨆ (_ : (q : ℝ≥0) ≤ p.1), ‖H (q : ℝ≥0) p.2‖ₑ) =
            fun _ => 0 := by
          funext p
          have hpq : ¬ ((q : ℝ≥0) ≤ p.1) := fun h => hqr (le_trans h p.1.2)
          simp [hpq]
        rw [hzero]
        exact measurable_const
  exact hmeas.stronglyMeasurable

end PartitionStep

/-! ### Riemann sums for the stochastic integral -/

section RiemannIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Auxiliary approximation of a stochastic integral by left-endpoint Riemann sums: For a continuous
semi-martingale `X`, an adapted integrand `H` with almost surely continuous paths, and a version `Y`
of `H · X`, the running supremum on `[0, t]` of the difference between the left-endpoint Riemann
sums and `Y` tends to `0` in probability as the partition mesh tends to `0`. -/
theorem tendstoInMeasure_riemann_integral (h𝓕 : 𝓕.IsCompleteFor P) {X H Y : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hH : Adapted 𝓕 H)
    (hHc : ∀ᵐ ω ∂P, Continuous fun t ↦ H t ω)
    (hY : IsSemimartingaleIntegral 𝓕 P X H Y)
    {t : ℝ≥0} {κ : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0} (hs0 : ∀ n, s n 0 = 0) (hst : ∀ n, s n (κ n) = t)
    (hmono : ∀ n, ∀ k < κ n, s n k ≤ s n (k + 1))
    (hmesh : Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ↦ runningSup (fun r ω ↦
      (∑ k ∈ Finset.range (κ n), H (s n k) ω * (X (min r (s n (k + 1))) ω - X (min r (s n k)) ω)) -
        Y r ω) t) atTop (fun _ ↦ 0) := by
  classical
  -- Replace `H` by a continuous representative.
  obtain ⟨H', hH'ad, hH'c, hHH'⟩ :=
    exists_continuous_indistinguishable h𝓕 hH.stronglyAdapted hHc
  have hH'adapted : Adapted 𝓕 H' := hH'ad.adapted
  have hH'prog : IsStronglyProgressive 𝓕 H' := hH'ad.isStronglyProgressive_of_continuous hH'c
  have hY_saved := hY
  obtain ⟨M, A, V', I, hXdec, hI', hAV', hVV', hYind⟩ := hY
  have hHH'ae : ∀ᵐ ω ∂P, ∀ᵐ r ∂integratorMeasure 𝓕 P M A ω, H r ω = H' r ω := by
    filter_upwards [hHH'] with ω hω
    exact ae_of_all _ fun r ↦ hω r
  have hY' : IsSemimartingaleIntegral 𝓕 P X H' Y :=
    IsSemimartingaleIntegral.congr_ae h𝓕 hXdec hY_saved hHH'ae
  -- Truncate the integrand and the integral at `t`.
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (t : WithTop ℝ≥0)
  let Htrunc : ℝ≥0 → Ω → ℝ := fun r ω ↦ {ω | (r : WithTop ℝ≥0) ≤ τ ω}.indicator (H' r) ω
  let Ytrunc : ℝ≥0 → Ω → ℝ := stoppedProcess Y τ
  have hH'sm : IsSemimartingaleIntegrand 𝓕 P X H' :=
    (exists_isSemimartingaleIntegral_of_continuous h𝓕 hX hH'adapted).1 hH'c
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 t
  obtain ⟨⟨-, -⟩, hHtrunc_sm, hHtrunc_int⟩ :=
    isSemimartingaleIntegral_stoppedProcess h𝓕 hH'sm hY' hτ
  have hHtrunc_prog : IsStronglyProgressive 𝓕 Htrunc := by
    obtain ⟨M', A', -, hMV', -⟩ := hHtrunc_sm
    exact hMV'.isStronglyProgressive
  -- Step processes associated with the partitions.
  let V : ℕ → StepProcess 𝓕 := fun n ↦ partitionStepProcess (s n) H' (hmono n) hH'adapted
  let W : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ (V n).toProcess
  let Z : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ (V n).integral X
  have hWZ : ∀ n, IsSemimartingaleIntegrand 𝓕 P X (W n) ∧
      IsSemimartingaleIntegral 𝓕 P X (W n) (Z n) :=
    fun n ↦ isSemimartingaleIntegral_stepProcess h𝓕 hX (V n)
  have hW_prog : ∀ n, IsStronglyProgressive 𝓕 (W n) := fun n ↦ by
    obtain ⟨M', A', -, hMV', -⟩ := (hWZ n).1
    exact hMV'.isStronglyProgressive
  -- Dominating integrand `U_r = sup_{q ≤ r} |H'_q|`.
  let U : ℝ≥0 → Ω → ℝ := fun r ω ↦ (runningSup H' r ω).toReal
  have hUprog : IsStronglyProgressive 𝓕 U :=
    isStronglyProgressive_runningSup_toReal hH'prog hH'c
  have hUbound : ∀ᵐ ω ∂P, ∀ u, ∃ C : ℝ, ∀ r ≤ u, |U r ω| ≤ C := by
    refine .of_forall fun ω u ↦ ?_
    refine ⟨(runningSup H' u ω).toReal, fun r hr ↦ ?_⟩
    have hle : runningSup H' r ω ≤ runningSup H' u ω := (monotone_runningSup_and_iSup_eq H' ω).1 hr
    have hfin : runningSup H' u ω < ∞ := runningSup_lt_top_of_continuous H' ω u (hH'c ω)
    have hUle : U r ω ≤ (runningSup H' u ω).toReal := ENNReal.toReal_mono hfin.ne hle
    rwa [abs_of_nonneg ENNReal.toReal_nonneg]
  have hU_sm : IsSemimartingaleIntegrand 𝓕 P X U :=
    isSemimartingaleIntegrand_of_bounded h𝓕 hX hUprog hUbound
  -- Convergence of the step processes to the truncated integrand.
  have hlim : ∀ᵐ ω ∂P, ∀ᵐ r ∂integratorMeasure 𝓕 P M A ω,
      Tendsto (fun n ↦ W n r ω) atTop (𝓝 (Htrunc r ω)) := by
    have hMcont : ∀ᵐ ω ∂P, Continuous fun r ↦ covariation 𝓕 P M M r ω :=
      .of_forall fun ω ↦ (covariation_regular M M ω).1
    have hMmono : ∀ᵐ ω ∂P, Monotone fun r ↦ covariation 𝓕 P M M r ω := by
      have hQ := (isCovariation_covariation h𝓕 hXdec.isContinuousLocalMartingale
        hXdec.isContinuousLocalMartingale).1
      exact (isCovariation_self_monotone h𝓕 hXdec.isContinuousLocalMartingale).1 _ hQ
    filter_upwards [hMcont, hMmono, hXdec.continuous_variation, hXdec.hasLocallyFiniteVariation] with
      ω hMc hMmono hAc hAvar
    have hμ0 : integratorMeasure 𝓕 P M A ω {0} = 0 := by
      simp only [integratorMeasure, Measure.add_apply]
      rw [pathMeasure_singleton_zero hMmono hMc.isRightContinuous,
        pathVariationMeasure_singleton_zero hAvar hAc.isRightContinuous]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ0] with r hr0
    have hr0' : r ≠ 0 := by simpa using hr0
    by_cases hrt : r ≤ t
    · have hrtr : Htrunc r ω = H' r ω := by
        simp only [Htrunc, τ, Set.indicator_apply, Set.mem_ofPred_eq]
        rw [ite_eq_left (WithTop.coe_le_coe.2 hrt)]
      have hrpos : 0 < r := lt_of_le_of_ne zero_le (Ne.symm hr0')
      choose k hk1 hk2 hkW using fun n ↦
        partitionStepProcess_toProcess_apply_of_pos_le (κ := κ n) (s := s n) (t := t) (r := r)
          H' (hs0 n) (hst n) (hmono n) hH'adapted hrpos hrt ω
      have hseq : Tendsto (fun n ↦ s n (k n).val) atTop (𝓝 r) := by
        refine tendsto_of_le_and_sub_le (a := fun n ↦ s n (k n).val) (b := r)
          (m := fun n ↦ (Finset.range (κ n)).sup fun j ↦ s n (j + 1) - s n j) ?_ ?_ hmesh
        · intro n
          exact le_of_lt (hk1 n)
        · intro n
          have hsub : r - s n (k n).val ≤ s n ((k n).val + 1) - s n (k n).val :=
            tsub_le_tsub_right (hk2 n) _
          have hsup : s n ((k n).val + 1) - s n (k n).val ≤
              (Finset.range (κ n)).sup fun j ↦ s n (j + 1) - s n j :=
            Finset.le_sup (f := fun j ↦ s n (j + 1) - s n j) (Finset.mem_range.mpr (k n).isLt)
          exact hsub.trans hsup
      have hcont : Tendsto (fun n ↦ H' (s n (k n).val) ω) atTop (𝓝 (H' r ω)) :=
        (hH'c ω).tendsto r |>.comp hseq
      have hWeq : (fun n ↦ W n r ω) = fun n ↦ H' (s n (k n).val) ω := funext hkW
      rw [hrtr, hWeq]
      exact hcont
    · have hrt' : t < r := lt_of_not_ge hrt
      have hHtrunc0 : Htrunc r ω = 0 := by
        simp only [Htrunc, τ, Set.indicator_apply, Set.mem_ofPred_eq]
        rw [ite_eq_right (not_le.2 (WithTop.coe_lt_coe.2 hrt'))]
      have hW0 : ∀ n, W n r ω = 0 := fun n ↦
        partitionStepProcess_toProcess_eq_zero_of_lt (s := s n) (t := t) (r := r)
          H' (hmono n) hH'adapted (hst n) hrt' ω
      have hWeq : (fun n ↦ W n r ω) = fun _ ↦ (0 : ℝ) := funext hW0
      rw [hHtrunc0, hWeq]
      exact tendsto_const_nhds
  -- Domination of the step processes by `U`.
  have hbound : ∀ᵐ ω ∂P, ∀ᵐ r ∂integratorMeasure 𝓕 P M A ω, ∀ n, |W n r ω| ≤ U r ω := by
    refine .of_forall fun ω ↦ .of_forall fun r n ↦ ?_
    by_cases hex : ∃ k : Fin (κ n), s n k.val < r ∧ r ≤ s n (k.val + 1)
    · obtain ⟨k, hk1, hk2⟩ := hex
      have hWk : W n r ω = H' (s n k.val) ω := by
        simpa only [W, V] using
          partitionStepProcess_toProcess_apply_of_interval (s := s n) H' (hmono n) hH'adapted hk1 hk2 ω
      rw [hWk]
      have hle : ‖H' (s n k.val) ω‖ₑ ≤ runningSup H' r ω :=
        le_iSup₂_of_le (f := fun q : ℝ≥0 ↦ fun (_ : q ≤ r) ↦ ‖H' q ω‖ₑ)
          (s n k.val) (le_of_lt hk1) le_rfl
      have hfin : runningSup H' r ω < ∞ := runningSup_lt_top_of_continuous H' ω r (hH'c ω)
      rw [← enorm_toReal_eq_abs]
      exact ENNReal.toReal_mono hfin.ne hle
    · have hW0 : W n r ω = 0 := by
        change (partitionStepProcess (s n) H' (hmono n) hH'adapted).toProcess r ω = 0
        rw [partitionStepProcess_toProcess]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hnot : ¬ (s n b < r ∧ r ≤ s n (b + 1)) :=
          fun h ↦ hex ⟨⟨b, Finset.mem_range.mp hb⟩, h⟩
        simp [hnot]
      rw [hW0, abs_zero]
      exact ENNReal.toReal_nonneg
  -- Apply dominated convergence for the stochastic integral with truncated integrand.
  have hconv_trunc : TendstoInMeasure P
      (fun n ↦ runningSup (fun r ω ↦ Z n r ω - Ytrunc r ω) t) atTop (fun _ ↦ 0) := by
    have hres := tendstoInMeasure_runningSup_integral_of_ae h𝓕 hXdec hU_sm hHtrunc_prog hW_prog
      hlim hbound
    exact hres.2.2 Ytrunc Z hHtrunc_int (fun n ↦ (hWZ n).2) t
  -- Identify `Z n` with the Riemann sum and `Ytrunc` with `Y` on `[0, t]`.
  have hZeq : ∀ n r ω, Z n r ω =
      ∑ k ∈ Finset.range (κ n), H' (s n k) ω *
        (X (min r (s n (k + 1))) ω - X (min r (s n k)) ω) := by
    intro n r ω
    change (V n).integral X r ω = _
    simp only [StepProcess.integral, V, partitionStepProcess, stoppedProcess_const_time]
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ H' (s n k) ω * (X (min r (s n (k + 1))) ω - X (min r (s n k)) ω)) (κ n)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.val_castSucc, Fin.val_succ]
  have hYtrunc_eq : ∀ r, r ≤ t → ∀ ω, Ytrunc r ω = Y r ω := by
    intro r hr ω
    change stoppedProcess Y (fun _ : Ω ↦ (t : WithTop ℝ≥0)) r ω = Y r ω
    rw [stoppedProcess_const_time, min_eq_left hr]
  have hconv_H' : TendstoInMeasure P (fun n ↦ runningSup (fun r ω ↦
      (∑ k ∈ Finset.range (κ n), H' (s n k) ω *
        (X (min r (s n (k + 1))) ω - X (min r (s n k)) ω)) - Y r ω) t) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_zero_of_le (fun n ↦ ?_) hconv_trunc
    filter_upwards [] with ω
    refine le_of_eq (runningSup_congr_on fun r hr ↦ ?_)
    rw [hZeq n r ω, hYtrunc_eq r hr ω]
  -- Transfer back from `H'` to `H`.
  refine tendstoInMeasure_zero_of_le (fun n ↦ ?_) hconv_H'
  filter_upwards [hHH'] with ω hω
  refine le_of_eq (runningSup_congr fun r ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hω (s n k)]

/-! ### Dyadic partitions and the square of a continuous semi-martingale -/

section Square

/-- The sum of squares of increments of `X` on the `n`-th dyadic partition of `[0, T]`, stopped at
`r ≤ T`. -/
noncomputable def squareSum (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    (X (min r (dyadicPartition T n (k + 1))) ω - X (min r (dyadicPartition T n k)) ω) ^ 2

/-- The left-endpoint Riemann sum of `X` against `X` on the `n`-th dyadic partition of `[0, T]`,
stopped at `r ≤ T`. -/
private noncomputable def riemannSum (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    X (min r (dyadicPartition T n k)) ω *
      (X (min r (dyadicPartition T n (k + 1))) ω - X (min r (dyadicPartition T n k)) ω)

/-- On `[0, T]`, the stopped left-endpoint Riemann sum can be written with the left endpoint
evaluated at the partition time. -/
private lemma riemannSum_eq_sum (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (r : ℝ≥0) (ω : Ω) :
    riemannSum X T n r ω =
      ∑ k ∈ Finset.range (2 ^ n), X (dyadicPartition T n k) ω *
        (X (min r (dyadicPartition T n (k + 1))) ω - X (min r (dyadicPartition T n k)) ω) := by
  unfold riemannSum
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hrk : r < dyadicPartition T n k
  · have h1 : min r (dyadicPartition T n k) = r := min_eq_left (le_of_lt hrk)
    have h2 : min r (dyadicPartition T n (k + 1)) = r :=
      min_eq_left (le_trans (le_of_lt hrk) (dyadicPartition_mono T n (Nat.le_succ k)))
    rw [h1, h2, sub_self, mul_zero, mul_zero]
  · rw [min_eq_right (not_lt.1 hrk)]

/-- The elementary identity `∑ (ΔX)² = X_r² - X_0² - 2 ∑ X (ΔX)` on a partition of `[0, T]`. -/
private lemma squareSum_eq (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) {r : ℝ≥0} (hr : r ≤ T) (ω : Ω) :
    squareSum X T n r ω = X r ω ^ 2 - X 0 ω ^ 2 - 2 * riemannSum X T n r ω := by
  have htel := Finset.sum_range_sub (fun k => (X (min r (dyadicPartition T n k)) ω) ^ 2) (2 ^ n)
  rw [dyadicPartition_top, dyadicPartition_zero, min_eq_left hr, min_zero] at htel
  unfold squareSum riemannSum
  calc
    ∑ k ∈ Finset.range (2 ^ n),
        (X (min r (dyadicPartition T n (k + 1))) ω - X (min r (dyadicPartition T n k)) ω) ^ 2
        = ∑ k ∈ Finset.range (2 ^ n),
            ((X (min r (dyadicPartition T n (k + 1))) ω) ^ 2 -
              (X (min r (dyadicPartition T n k)) ω) ^ 2 -
              2 * (X (min r (dyadicPartition T n k)) ω *
                (X (min r (dyadicPartition T n (k + 1))) ω - X (min r (dyadicPartition T n k)) ω))) := by
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ k ∈ Finset.range (2 ^ n),
            ((X (min r (dyadicPartition T n (k + 1))) ω) ^ 2 -
              (X (min r (dyadicPartition T n k)) ω) ^ 2)) -
          2 * ∑ k ∈ Finset.range (2 ^ n),
            X (min r (dyadicPartition T n k)) ω *
              (X (min r (dyadicPartition T n (k + 1))) ω - X (min r (dyadicPartition T n k)) ω) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ = X r ω ^ 2 - X 0 ω ^ 2 - 2 * ∑ k ∈ Finset.range (2 ^ n),
            X (min r (dyadicPartition T n k)) ω *
              (X (min r (dyadicPartition T n (k + 1))) ω - X (min r (dyadicPartition T n k)) ω) := by
          rw [htel]

/-- Convergence of the sums of squares of increments of a continuous semi-martingale to
`X² - X_0² - 2 (X · X)` uniformly on `[0, T]` in probability. -/
lemma tendstoInMeasure_squareSum (h𝓕 : 𝓕.IsCompleteFor P) {X I : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hXad : Adapted 𝓕 X)
    (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hI : IsSemimartingaleIntegral 𝓕 P X X I) (T : ℝ≥0) :
    TendstoInMeasure P (fun n ↦ runningSup (fun r ω ↦
      squareSum X T n r ω - (X r ω ^ 2 - X 0 ω ^ 2 - 2 * I r ω)) T) atTop (fun _ ↦ 0) := by
  have hR := tendstoInMeasure_riemann_integral h𝓕 hX hXad hXc hI
    (t := T) (κ := fun n => 2 ^ n) (s := fun n k => dyadicPartition T n k)
    (fun n => dyadicPartition_zero T n) (fun n => dyadicPartition_top T n)
    (fun n k hk => dyadicPartition_mono T n (Nat.le_succ k))
    (tendsto_dyadicPartition_mesh T)
  have h2 : TendstoInMeasure P (fun n ↦ runningSup (fun r ω ↦
      (-2 : ℝ) * (riemannSum X T n r ω - I r ω)) T) atTop (fun _ ↦ 0) := by
    -- multiply the convergent running sup by the constant `2`
    have hbound : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0∞, M ≠ ∞ ∧
        ∀ n : ℕ, P {ω | M ≤ (fun _ : Ω => (2 : ℝ≥0∞)) ω} ≤ ε := by
      intro ε hε
      refine ⟨(2 : ℝ≥0∞) + 1, (ENNReal.add_lt_top.2 ⟨by norm_num, ENNReal.one_lt_top⟩).ne, fun n => ?_⟩
      have hempty : {ω : Ω | (2 : ℝ≥0∞) + 1 ≤ (2 : ℝ≥0∞)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        norm_num
      rw [hempty, measure_empty]
      exact zero_le
    have hmul := tendstoInMeasure_zero_mul hbound hR
    refine tendstoInMeasure_zero_of_le (fun n => ?_) hmul
    filter_upwards [] with ω
    rw [runningSup_const_mul]
    have hnorm : ‖(-2 : ℝ)‖ₑ = (2 : ℝ≥0∞) := by
      rw [Real.enorm_eq_ofReal_abs]
      norm_num
    rw [hnorm]
    have hfun : (fun r ω ↦ riemannSum X T n r ω - I r ω) =
        fun r ω ↦ (∑ k ∈ Finset.range (2 ^ n), X (dyadicPartition T n k) ω *
          (X (min r (dyadicPartition T n (k + 1))) ω - X (min r (dyadicPartition T n k)) ω)) - I r ω := by
      funext r ω
      rw [riemannSum_eq_sum X T n r ω]
    rw [hfun]
  refine tendstoInMeasure_zero_of_le (fun n => ?_) h2
  filter_upwards [] with ω
  refine le_of_eq (runningSup_congr_on fun r hr => ?_)
  rw [squareSum_eq X T n hr ω]
  ring

/-- On a partition with mesh controlled by `T / 2^n`, `squareSum` is nondecreasing up to the square
of the oscillation of the path on partition intervals. -/
lemma squareSum_sub_le_of_oscillation_le {M : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) (n : ℕ) {s t : ℝ≥0}
    (hst : s ≤ t) (htT : t ≤ T) (ω : Ω) {ε : ℝ}
    (hosc : ∀ u v : ℝ≥0, u ∈ Set.Icc 0 T → v ∈ Set.Icc 0 T →
      dist u v ≤ ((T / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) → |M u ω - M v ω| ≤ ε) :
    squareSum M T n s ω ≤ squareSum M T n t ω + ε ^ 2 := by
  classical
  by_cases hs0 : s = 0
  · subst hs0
    have hzero : squareSum M T n 0 ω = 0 := by
      unfold squareSum
      refine Finset.sum_eq_zero fun k _ => ?_
      simp
    rw [hzero]
    have hnonneg : 0 ≤ squareSum M T n t ω := by
      unfold squareSum
      exact Finset.sum_nonneg fun k _ => sq_nonneg _
    nlinarith [sq_nonneg ε]
  · have hs_pos : 0 < s := lt_of_le_of_ne zero_le (Ne.symm hs0)
    obtain ⟨j, hj1, hj2⟩ := partitionStepProcess_exists_index
      (κ := 2 ^ n) (s := dyadicPartition T n) (t := T) (r := s)
      (dyadicPartition_zero T n) (dyadicPartition_top T n)
      (fun k hk => dyadicPartition_mono T n (Nat.le_succ k)) hs_pos (le_trans hst htT)
    have hdiff : squareSum M T n s ω - squareSum M T n t ω =
        ∑ k ∈ Finset.range (2 ^ n),
          ((M (min s (dyadicPartition T n (k + 1))) ω - M (min s (dyadicPartition T n k)) ω) ^ 2 -
           (M (min t (dyadicPartition T n (k + 1))) ω - M (min t (dyadicPartition T n k)) ω) ^ 2) := by
      unfold squareSum
      rw [Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        ((M (min s (dyadicPartition T n (k + 1))) ω - M (min s (dyadicPartition T n k)) ω) ^ 2 -
         (M (min t (dyadicPartition T n (k + 1))) ω - M (min t (dyadicPartition T n k)) ω) ^ 2) ≤
        if k = j.val then ε ^ 2 else 0 := by
      intro k hk
      rcases lt_trichotomy k j.val with hlt | heq | hgt
      · have hk1 : dyadicPartition T n (k + 1) ≤ dyadicPartition T n j.val :=
          dyadicPartition_mono T n (Nat.succ_le_of_lt hlt)
        have hsk : dyadicPartition T n (k + 1) ≤ s := le_trans hk1 (le_of_lt hj1)
        have hsk_t : dyadicPartition T n (k + 1) ≤ t := le_trans hsk hst
        have hk_le : dyadicPartition T n k ≤ dyadicPartition T n (k + 1) := dyadicPartition_mono T n (Nat.le_succ k)
        have e1 : min s (dyadicPartition T n (k + 1)) = dyadicPartition T n (k + 1) := min_eq_right hsk
        have e2 : min s (dyadicPartition T n k) = dyadicPartition T n k := min_eq_right (le_trans hk_le hsk)
        have e3 : min t (dyadicPartition T n (k + 1)) = dyadicPartition T n (k + 1) := min_eq_right hsk_t
        have e4 : min t (dyadicPartition T n k) = dyadicPartition T n k := min_eq_right (le_trans hk_le hsk_t)
        rw [e1, e2, e3, e4, sub_self]
        have hne : k ≠ j.val := ne_of_lt hlt
        simp [hne]
      · subst heq
        have hone : dyadicPartition T n (j.val + 1) - dyadicPartition T n j.val =
            T / (2 : ℝ≥0) ^ n := dyadicPartition_sub_succ T n j.val
        have e1 : min s (dyadicPartition T n (j.val + 1)) = s := min_eq_left hj2
        have e2 : min s (dyadicPartition T n j.val) = dyadicPartition T n j.val := min_eq_right (le_of_lt hj1)
        have e3 : min t (dyadicPartition T n j.val) = dyadicPartition T n j.val :=
          min_eq_right (le_trans (le_of_lt hj1) hst)
        have e4 : min t (dyadicPartition T n (j.val + 1)) = min t (dyadicPartition T n (j.val + 1)) := rfl
        rw [e1, e2, e3]
        have hu_le : min t (dyadicPartition T n (j.val + 1)) ≤ dyadicPartition T n (j.val + 1) := min_le_right _ _
        have hu_ge : dyadicPartition T n j.val ≤ min t (dyadicPartition T n (j.val + 1)) :=
          le_min (le_trans (le_of_lt hj1) hst) (dyadicPartition_mono T n (Nat.le_succ j.val))
        have hs_mem : s ∈ Set.Icc (0 : ℝ≥0) T :=
          ⟨le_trans zero_le (le_of_lt hj1), le_trans hst htT⟩
        have hsj_le_T : dyadicPartition T n j.val ≤ T :=
          (dyadicPartition_mono T n (le_of_lt j.isLt)).trans (le_of_eq (dyadicPartition_top T n))
        have hsucc_le_T : dyadicPartition T n (j.val + 1) ≤ T :=
          (dyadicPartition_mono T n (Nat.succ_le_of_lt j.isLt)).trans (le_of_eq (dyadicPartition_top T n))
        have hu_mem : min t (dyadicPartition T n (j.val + 1)) ∈ Set.Icc (0 : ℝ≥0) T :=
          ⟨zero_le, le_trans hu_le hsucc_le_T⟩
        have hsj_mem : dyadicPartition T n j.val ∈ Set.Icc (0 : ℝ≥0) T :=
          ⟨zero_le, hsj_le_T⟩
        have hdist_s : dist s (dyadicPartition T n j.val) ≤ ((T / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by
          rw [NNReal.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (le_of_lt hj1)))]
          rw [← NNReal.coe_sub (le_of_lt hj1)]
          rw [← hone]
          exact_mod_cast (tsub_le_tsub_right hj2 (dyadicPartition T n j.val))
        have hdist_u : dist (min t (dyadicPartition T n (j.val + 1))) (dyadicPartition T n j.val) ≤
            ((T / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) := by
          rw [NNReal.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hu_ge))]
          rw [← NNReal.coe_sub hu_ge]
          rw [← hone]
          exact_mod_cast (tsub_le_tsub_right hu_le (dyadicPartition T n j.val))
        have hb1 : |M s ω - M (dyadicPartition T n j.val) ω| ≤ ε :=
          hosc s (dyadicPartition T n j.val) hs_mem hsj_mem hdist_s
        have hb2 : |M (min t (dyadicPartition T n (j.val + 1))) ω - M (dyadicPartition T n j.val) ω| ≤ ε :=
          hosc (min t (dyadicPartition T n (j.val + 1))) (dyadicPartition T n j.val) hu_mem hsj_mem hdist_u
        rw [ite_eq_left rfl]
        have hsq1 : (M s ω - M (dyadicPartition T n j.val) ω) ^ 2 ≤ ε ^ 2 := by
          have := abs_le.1 hb1
          nlinarith
        have hsq2 : 0 ≤ (M (min t (dyadicPartition T n (j.val + 1))) ω - M (dyadicPartition T n j.val) ω) ^ 2 :=
          sq_nonneg _
        linarith
      · have hsk : s ≤ dyadicPartition T n k := by
          have h1 : dyadicPartition T n (j.val + 1) ≤ dyadicPartition T n k :=
            dyadicPartition_mono T n (Nat.succ_le_of_lt hgt)
          exact le_trans hj2 h1
        have hsk2 : s ≤ dyadicPartition T n (k + 1) :=
          le_trans hsk (dyadicPartition_mono T n (Nat.le_succ k))
        have e1 : min s (dyadicPartition T n (k + 1)) = s := min_eq_left hsk2
        have e2 : min s (dyadicPartition T n k) = s := min_eq_left hsk
        rw [e1, e2, sub_self, zero_pow two_ne_zero, zero_sub]
        have hne : k ≠ j.val := ne_of_gt hgt
        rw [ite_eq_right hne]
        exact neg_nonpos.mpr (sq_nonneg _)
    have hdiff_le : squareSum M T n s ω - squareSum M T n t ω ≤ ε ^ 2 := by
      rw [hdiff]
      calc
        ∑ k ∈ Finset.range (2 ^ n),
            ((M (min s (dyadicPartition T n (k + 1))) ω - M (min s (dyadicPartition T n k)) ω) ^ 2 -
             (M (min t (dyadicPartition T n (k + 1))) ω - M (min t (dyadicPartition T n k)) ω) ^ 2)
            ≤ ∑ k ∈ Finset.range (2 ^ n), (if k = j.val then ε ^ 2 else 0) := Finset.sum_le_sum hterm
        _ = ε ^ 2 := by
            rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr j.isLt)]
    linarith

end Square

end RiemannIntegral

end Kallenberg.Internal.StochasticCalculus
