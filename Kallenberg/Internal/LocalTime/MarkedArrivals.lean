/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Bornology.Basic
public import Kallenberg.Measure.Localized
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.JumpProcess.Poisson
public import Kallenberg.Internal.JumpProcess.Bateman
import all Kallenberg.Internal.JumpProcess.Bateman
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.PointProcesses.LaplaceTransforms
public import Kallenberg.Internal.PointProcesses.ExponentialSpacing
import all Kallenberg.Internal.PointProcesses.ExponentialSpacing
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.StationaryHalfLine
import all Kallenberg.Internal.PointProcesses.StationaryHalfLine
public import Kallenberg.LocalTime.DefinitionsExcursion

/-! # Auxiliary results: Poisson law from independent marked spacings

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionClocks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-- The arrival time after `n + 1` steps of the marked-spacing sequence `w`: the sum of the first
`n + 1` spacings, clamped to a nonnegative real. -/
noncomputable def arrival {E : Type v} (w : ℕ → ℝ × E) (n : ℕ) : ℝ≥0 :=
  (∑ i ∈ Finset.range (n + 1), (w i).1).toNNReal

/-- The point measure with points `(arrival w n, (w n).2)`, `n ≥ 0`. -/
noncomputable def points {E : Type v} [MeasurableSpace E] (w : ℕ → ℝ × E) : Measure (ℝ≥0 × E) :=
  Measure.sum fun n ↦ Measure.dirac (arrival w n, (w n).2)

/-- The `n`-th arrival is measurable in the sequence of marked spacings. -/
private lemma measurable_arrival {E : Type v} [MeasurableSpace E] (n : ℕ) :
    Measurable fun w : ℕ → ℝ × E ↦ arrival w n := by
  have hsum : Measurable fun w : ℕ → ℝ × E ↦ ∑ i ∈ Finset.range (n + 1), (w i).1 :=
    Finset.measurable_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)
  exact continuous_real_toNNReal.measurable.comp hsum

/-- The map from a marked-spacing sequence to its point measure is measurable. -/
private lemma measurable_points {E : Type v} [MeasurableSpace E] :
    Measurable (points (E := E)) := by
  have hpair : Measurable fun w : ℕ → ℝ × E ↦ fun n ↦ (arrival w n, (w n).2) :=
    measurable_pi_iff.2 fun n ↦ (measurable_arrival n).prodMk
      (measurable_snd.comp (measurable_pi_apply n))
  exact Kallenberg.Internal.PointProcesses.measurable_sum_dirac.comp hpair

/-- The sequence of arrivals is measurable in the sequence of marked spacings. -/
private lemma measurable_arrivalSeq {E : Type v} [MeasurableSpace E] :
    Measurable fun w : ℕ → ℝ × E ↦ fun n ↦ arrival w n :=
  measurable_pi_iff.2 fun n ↦ measurable_arrival n

/-- The accumulated spacings of the point-time sequence of a measure are its point times. -/
private lemma arrival_pointSpacing_eq_timeVal {E : Type v} (η : Measure ℝ≥0) (m : ℕ → E) (n : ℕ) :
    arrival (fun i ↦ (pointSpacing η i, m i)) n = Kallenberg.Internal.JumpProcess.timeVal η (n + 1) := by
  rw [arrival, Kallenberg.Internal.PointProcesses.sum_pointSpacing_eq_pointTime_untopD]
  exact Real.toNNReal_coe

/-- For a good point measure, the finite point times of its `(n + 1)`-st points tend to infinity. -/
private lemma IsGoodMeasure.tendsto_timeVal_succ_atTop {η : Measure ℝ≥0}
    (hη : Kallenberg.Internal.JumpProcess.IsGoodMeasure η) :
    Tendsto (fun n : ℕ ↦ Kallenberg.Internal.JumpProcess.timeVal η (n + 1)) atTop atTop := by
  have hmono : Monotone fun n : ℕ ↦ Kallenberg.Internal.JumpProcess.timeVal η (n + 1) :=
    monotone_nat_of_le_succ fun k ↦ (hη.timeVal_lt_succ (k + 1)).le
  refine hmono.tendsto_atTop_atTop fun b ↦ ?_
  obtain ⟨k, hk⟩ := hη.simple.1 (Set.Iic b) measurableSet_Iic
    (Kallenberg.Internal.JumpProcess.isBounded_Iic_nnreal b)
  refine ⟨k, ?_⟩
  rw [← not_lt]
  intro hlt
  have hle : Kallenberg.Internal.JumpProcess.timeVal η (k + 1) ≤ b := hlt.le
  rw [hη.timeVal_le_iff] at hle
  rw [hk] at hle
  have hlt : (k : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.lt_succ_self k
  exact (not_le_of_gt hlt) hle

/-! ### Boundedness of time-valued sums of Dirac masses -/

/-- A sum of Dirac masses at the point times of a good point measure and arbitrary marks is finite
on bounded sets. -/
private lemma isBoundedlyFinite_sum_dirac_timeVal {E : Type v} [MeasurableSpace E] [Bornology E]
    {η : Measure ℝ≥0} (hη : Kallenberg.Internal.JumpProcess.IsGoodMeasure η) (m : ℕ → E) :
    (Measure.sum fun n : ℕ =>
      Measure.dirac (Kallenberg.Internal.JumpProcess.timeVal η (n + 1), m n)).IsBoundedlyFinite := by
  classical
  refine ⟨fun B hB => ?_⟩
  have hfst_bdd : Bornology.IsBounded (Prod.fst '' B) := hB.image_fst
  rw [Metric.isBounded_iff_subset_ball (0 : ℝ≥0)] at hfst_bdd
  obtain ⟨r, hr⟩ := hfst_bdd
  obtain ⟨N, hN⟩ := exists_nat_ge r
  have hproj : ∀ p ∈ B, p.1 ≤ (N : ℝ≥0) := by
    intro p hp
    have hmem : p.1 ∈ Metric.ball (0 : ℝ≥0) r := hr ⟨p, hp, rfl⟩
    rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg p.1.coe_nonneg] at hmem
    exact NNReal.coe_le_coe.mp (hmem.le.trans hN)
  let B' : Set (ℝ≥0 × E) := Prod.fst ⁻¹' Set.Iic (N : ℝ≥0)
  have hB'meas : MeasurableSet B' := measurableSet_Iic.preimage measurable_fst
  have hBsub : B ⊆ B' := fun p hp => hproj p hp
  have hle : (Measure.sum fun n : ℕ =>
      Measure.dirac (Kallenberg.Internal.JumpProcess.timeVal η (n + 1), m n)) B ≤
      (Measure.sum fun n : ℕ =>
      Measure.dirac (Kallenberg.Internal.JumpProcess.timeVal η (n + 1), m n)) B' :=
    measure_mono hBsub
  obtain ⟨k, hk⟩ := hη.simple.1 (Set.Iic (N : ℝ≥0)) measurableSet_Iic
    (Kallenberg.Internal.JumpProcess.isBounded_Iic_nnreal (N : ℝ≥0))
  have hdirac : ∀ n : ℕ,
      Measure.dirac (Kallenberg.Internal.JumpProcess.timeVal η (n + 1), m n) B' =
        if Kallenberg.Internal.JumpProcess.timeVal η (n + 1) ≤ (N : ℝ≥0) then 1 else 0 := by
    intro n
    rw [Measure.dirac_apply' _ hB'meas]
    change (if (Kallenberg.Internal.JumpProcess.timeVal η (n + 1), m n) ∈ B' then
      (1 : ℝ≥0∞) else 0) = _
    simp only [B', Set.mem_preimage, Set.mem_Iic]
  have htsum_le : (∑' n : ℕ,
      Measure.dirac (Kallenberg.Internal.JumpProcess.timeVal η (n + 1), m n) B') ≤ (k : ℝ≥0∞) := by
    calc
      (∑' n : ℕ, Measure.dirac (Kallenberg.Internal.JumpProcess.timeVal η (n + 1), m n) B')
          ≤ ∑' n : ℕ, (Set.Iio k).indicator (fun _ => (1 : ℝ≥0∞)) n := by
            refine ENNReal.tsum_le_tsum fun n => ?_
            rw [hdirac n]
            by_cases hn : n < k
            · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hn)]
              split_ifs <;> simp
            · rw [Set.indicator_of_notMem (by simpa using hn)]
              have hnot : ¬ Kallenberg.Internal.JumpProcess.timeVal η (n + 1) ≤ (N : ℝ≥0) := by
                intro hle'
                have h1 : ((n + 1 : ℕ) : ℝ≥0∞) ≤ η (Set.Iic (N : ℝ≥0)) :=
                  (hη.timeVal_le_iff (n + 1) (N : ℝ≥0)).1 hle'
                rw [hk] at h1
                have h2 : n + 1 ≤ k := by exact_mod_cast h1
                omega
              simp [hnot]
      _ = (k : ℝ≥0∞) := by
            rw [tsum_eq_sum (s := Finset.range k)]
            · have h1 : ∀ n ∈ Finset.range k,
                  (Set.Iio k).indicator (fun _ => (1 : ℝ≥0∞)) n = 1 := by
                intro n hn
                exact Set.indicator_of_mem (Set.mem_Iio.mpr (Finset.mem_range.mp hn)) _
              rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range]
              simp
            · intro n hn
              simp only [Finset.mem_range, not_lt] at hn
              simp [hn]
  rw [Measure.sum_apply _ hB'meas] at hle
  exact lt_of_le_of_lt (hle.trans htsum_le) ENNReal.coe_lt_top

/-! ### Measurability of the strict-monotonicity and divergence event -/

/-- The set of sequences in `ℕ → ℝ≥0` that are strictly increasing and tend to infinity is
measurable. -/
private lemma measurableSet_strictMono_tendsto_atTop :
    MeasurableSet {f : ℕ → ℝ≥0 | StrictMono f ∧ Tendsto f atTop atTop} := by
  have hstrict : MeasurableSet {f : ℕ → ℝ≥0 | StrictMono f} := by
    have hEq : {f : ℕ → ℝ≥0 | StrictMono f} = ⋂ n : ℕ, {f | f n < f (n + 1)} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hf n
        exact hf (Nat.lt_succ_self n)
      · intro h
        exact strictMono_nat_of_lt_succ h
    rw [hEq]
    exact MeasurableSet.iInter fun n =>
      measurableSet_lt (measurable_pi_apply n) (measurable_pi_apply (n + 1))
  have htend : MeasurableSet {f : ℕ → ℝ≥0 | Tendsto f atTop atTop} := by
    have hEq : {f : ℕ → ℝ≥0 | Tendsto f atTop atTop} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, {f : ℕ → ℝ≥0 | n < N ∨ (k : ℝ≥0) ≤ f n} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro hf k
        rw [tendsto_atTop_atTop] at hf
        obtain ⟨N, hN⟩ := hf (k : ℝ≥0)
        refine ⟨N, fun n => ?_⟩
        by_cases hn : n < N
        · exact Or.inl hn
        · exact Or.inr (hN n (le_of_not_gt hn))
      · intro hf
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨k, hk⟩ := exists_nat_ge b
        obtain ⟨N, hN⟩ := hf k
        refine ⟨N, fun n hn => ?_⟩
        rcases hN n with hlt | hle
        · exact absurd hn (not_le_of_gt hlt)
        · exact hk.trans hle
    rw [hEq]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n => ?_
    by_cases hn : n < N
    · have hset : {f : ℕ → ℝ≥0 | n < N ∨ (k : ℝ≥0) ≤ f n} = Set.univ := by
        ext f
        simp [hn]
      rw [hset]
      exact MeasurableSet.univ
    · have hset : {f : ℕ → ℝ≥0 | n < N ∨ (k : ℝ≥0) ≤ f n} =
          {f : ℕ → ℝ≥0 | (k : ℝ≥0) ≤ f n} := by
        ext f
        simp [hn]
      rw [hset]
      exact measurableSet_le measurable_const (measurable_pi_apply n)
  have hEq2 : {f : ℕ → ℝ≥0 | StrictMono f ∧ Tendsto f atTop atTop} =
      {f : ℕ → ℝ≥0 | StrictMono f} ∩ {f : ℕ → ℝ≥0 | Tendsto f atTop atTop} := rfl
  rw [hEq2]
  exact hstrict.inter htend

/-! ### Randomization of a Poisson process by independent marks -/

/-- Given a measurable good version `η` of a point process on `ℝ≥0` and an independent i.i.d.
sequence of marks with law `μ`, the process `∑_n δ_{(pointTime η (n+1), mark n)}` is a randomization
of `η` by the constant kernel with value `μ`. -/
private lemma isRandomization_marked
    {Ω₀ E : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    [MeasurableSpace E] [StandardBorelSpace E] [Bornology E] [LocalizedSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    {η : Ω₀ → Measure ℝ≥0} (hη_meas : Measurable η)
    (hη_good : ∀ ω, Kallenberg.Internal.JumpProcess.IsGoodMeasure (η ω)) :
    IsRandomization
      (fun ω : Ω₀ × (ℕ → E) =>
        points (fun n : ℕ => (pointSpacing (η ω.1) n, ω.2 n)))
      (fun ω : Ω₀ × (ℕ → E) => η ω.1)
      (Kernel.const ℝ≥0 μ)
      (P₀.prod (Measure.infinitePi fun _ : ℕ => μ)) := by
  classical
  let Q : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ => μ
  let P' : Measure (Ω₀ × (ℕ → E)) := P₀.prod Q
  have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have : IsProbabilityMeasure P' := by dsimp [P']; infer_instance
  let ξ : Ω₀ × (ℕ → E) → Measure ℝ≥0 := fun ω => η ω.1
  let ζ : Ω₀ × (ℕ → E) → Measure (ℝ≥0 × E) :=
    fun ω => points (fun n : ℕ => (pointSpacing (η ω.1) n, ω.2 n))
  let ν : Kernel ℝ≥0 (ℝ≥0 × E) := randomizationKernel (Kernel.const ℝ≥0 μ)
  have hνmk : IsMarkovKernel ν := by
    dsimp [ν]
    unfold randomizationKernel
    infer_instance
  have hTK : IsTransformKernel ν (transformKernel ν) :=
    (Kallenberg.isTransformKernel_transformKernel ν).1
  have : IsMarkovKernel (transformKernel ν) := hTK.isMarkovKernel
  have hζ_meas : Measurable ζ := by
    have hseq : Measurable fun ω : Ω₀ × (ℕ → E) =>
        fun n : ℕ => (pointSpacing (η ω.1) n, ω.2 n) := by
      refine measurable_pi_iff.2 fun n => ?_
      exact ((Kallenberg.Internal.JumpProcess.measurable_pointSpacing hη_meas hη_good n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)
    exact measurable_points.comp hseq
  have hζ_eq : ∀ ω : Ω₀ × (ℕ → E),
      ζ ω = Measure.sum fun n : ℕ =>
        Measure.dirac (Kallenberg.Internal.JumpProcess.timeVal (η ω.1) (n + 1), ω.2 n) := by
    intro ω
    dsimp [ζ, points]
    refine Measure.sum_congr fun n => ?_
    rw [arrival_pointSpacing_eq_timeVal (η ω.1) ω.2 n]
  have hζ_bf : ∀ ω : Ω₀ × (ℕ → E), (ζ ω).IsBoundedlyFinite := by
    intro ω
    rw [hζ_eq ω]
    exact isBoundedlyFinite_sum_dirac_timeVal (hη_good ω.1) (fun n => ω.2 n)
  have hζ_pt : ∀ ω : Ω₀ × (ℕ → E), (ζ ω).IsPointMeasure := by
    intro ω
    exact Kallenberg.Internal.PointProcesses.isPointMeasure_sum_dirac _ (hζ_bf ω)
  have hξ_meas : Measurable ξ := hη_meas.comp measurable_fst
  have hsource : IsPointProcess ξ P' :=
    { measurable := hξ_meas
      ae_isBoundedlyFinite := Filter.Eventually.of_forall fun ω =>
        Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure (hη_good ω.1).simple.1
      ae_isPointMeasure := Filter.Eventually.of_forall fun ω => (hη_good ω.1).simple.1 }
  have hfixed : ∀ (ω₁ : Ω₀) (D : Set (Measure (ℝ≥0 × E))), MeasurableSet D →
      Q {ω₂ : ℕ → E | ζ (ω₁, ω₂) ∈ D} =
        transformKernel ν (η ω₁) D := by
    intro ω₁ D hD
    let η₁ := η ω₁
    let s : ℕ → ℝ≥0 := fun n => Kallenberg.Internal.JumpProcess.timeVal η₁ (n + 1)
    let τ : ℕ → (ℕ → E) → ℝ≥0 × E := fun n ω₂ => (s n, ω₂ n)
    let ζs : (ℕ → E) → Measure (ℝ≥0 × E) :=
      fun ω₂ => Measure.sum fun n => Measure.dirac (τ n ω₂)
    have hη₁_good : Kallenberg.Internal.JumpProcess.IsGoodMeasure η₁ := hη_good ω₁
    have hη₁_eq : η₁ = Measure.sum fun n : ℕ => Measure.dirac (s n) := by
      have hspec := (Kallenberg.Internal.JumpProcess.pointTime_spec hη₁_good.simple).1
      let e : ℕ ≃ {n : ℕ // pointTime η₁ (n + 1) ≠ ⊤} :=
        { toFun := fun n => ⟨n, hη₁_good.ne_top (n + 1)⟩
          invFun := fun n => n.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h := Measure.sum_comp_equiv e
        (fun i : {n : ℕ // pointTime η₁ (n + 1) ≠ ⊤} =>
          Measure.dirac ((pointTime η₁ (i.1 + 1)).untopD 0))
      rw [hspec]
      simpa [e, s, Kallenberg.Internal.JumpProcess.timeVal, Function.comp_def] using h.symm
    have hbf : (Measure.sum fun n : ℕ => Measure.dirac (s n)).IsBoundedlyFinite := by
      rw [← hη₁_eq]
      exact Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hη₁_good.simple.1
    have hτmeas : ∀ n, Measurable (τ n) := fun n =>
      measurable_const.prodMk (measurable_pi_apply n)
    have hτlaw : ∀ n, HasLaw (τ n) (ν (s n)) Q := by
      intro n
      have hνs : ν (s n) = (Measure.dirac (s n)).prod μ := by
        dsimp [ν]
        rw [Kallenberg.randomizationKernel_apply, Kernel.const_apply]
      rw [hνs]
      refine ⟨(hτmeas n).aemeasurable, ?_⟩
      rw [Measure.dirac_prod]
      have hQeval : Q.map (fun ω₂ : ℕ → E => ω₂ n) = μ := by
        dsimp [Q]
        exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) n
      calc
        Q.map (fun ω₂ : ℕ → E => (s n, ω₂ n)) =
            Q.map (Prod.mk (s n) ∘ (fun ω₂ : ℕ → E => ω₂ n)) := rfl
        _ = (Q.map (fun ω₂ : ℕ → E => ω₂ n)).map (Prod.mk (s n)) :=
          (Measure.map_map measurable_prodMk_left (measurable_pi_apply n)).symm
        _ = μ.map (Prod.mk (s n)) := by rw [hQeval]
    have hτind : iIndepFun τ Q := by
      have hcoord : iIndepFun (fun n (ω₂ : ℕ → E) => ω₂ n) Q :=
        iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ ω => ω) (by fun_prop)
      have hg : ∀ n : ℕ, Measurable (fun x : E => (s n, x)) := fun n =>
        measurable_const.prodMk measurable_id
      have h := hcoord.comp (fun n : ℕ => fun x : E => (s n, x)) hg
      simpa [τ, Function.comp_def] using h
    have hfin : ∀ᵐ ω₂ ∂Q,
        (Measure.sum fun n : ℕ => Measure.dirac (τ n ω₂)).IsBoundedlyFinite :=
      Filter.Eventually.of_forall fun ω₂ => by
        simpa [τ] using isBoundedlyFinite_sum_dirac_timeVal hη₁_good (fun n => ω₂ n)
    have hkt := Kallenberg.isKernelTransform_sum_dirac (ν := ν) hbf hτmeas hτlaw hτind hfin
    have hζs_meas : Measurable ζs := by
      have hseq : Measurable fun ω₂ : ℕ → E => fun n : ℕ => τ n ω₂ :=
        measurable_pi_iff.2 hτmeas
      exact Kallenberg.Internal.PointProcesses.measurable_sum_dirac.comp hseq
    have hQmap : Q.map ζs = transformKernel ν η₁ := by
      ext D' hD'
      let c : Measure ℝ≥0 := Measure.sum fun n : ℕ => Measure.dirac (s n)
      have hc : c = η₁ := hη₁_eq.symm
      have hLHS : (Q.map (fun ω₂ : ℕ → E => (c, ζs ω₂))) (Set.univ ×ˢ D') =
          Q {ω₂ : ℕ → E | ζs ω₂ ∈ D'} := by
        have hpair : Measurable fun ω₂ : ℕ → E => (c, ζs ω₂) :=
          measurable_const.prodMk hζs_meas
        rw [Measure.map_apply hpair (MeasurableSet.univ.prod hD')]
        congr 1
        ext ω₂
        simp
      have hLHS2 : Q {ω₂ : ℕ → E | ζs ω₂ ∈ D'} = (Q.map ζs) D' := by
        rw [Measure.map_apply hζs_meas hD']
        congr
      have hRHS : (Measure.dirac c ⊗ₘ transformKernel ν) (Set.univ ×ˢ D') =
          transformKernel ν η₁ D' := by
        rw [Measure.compProd_apply_prod MeasurableSet.univ hD', Measure.restrict_univ,
          lintegral_dirac' _ (Kernel.measurable_coe (transformKernel ν) hD')]
        rw [hc]
      have hCD := hkt.hasCondDistrib
      have hmap_eq : Q.map (fun ω₂ : ℕ → E => (c, ζs ω₂)) =
          Measure.dirac c ⊗ₘ transformKernel ν := by
        simpa [c, ζs] using hCD.map_eq
      have hEqD := congrArg (fun μ' : Measure (Measure ℝ≥0 × Measure (ℝ≥0 × E)) =>
        μ' (Set.univ ×ˢ D')) hmap_eq
      rw [hLHS, hRHS] at hEqD
      calc
        (Q.map ζs) D' = Q {ω₂ : ℕ → E | ζs ω₂ ∈ D'} := hLHS2.symm
        _ = transformKernel ν η₁ D' := hEqD
    have hζ_eq_s : ∀ ω₂ : ℕ → E, ζ (ω₁, ω₂) = ζs ω₂ := by
      intro ω₂
      rw [hζ_eq (ω₁, ω₂)]
    have hset : {ω₂ : ℕ → E | ζ (ω₁, ω₂) ∈ D} = {ω₂ : ℕ → E | ζs ω₂ ∈ D} := by
      ext ω₂
      simp only [Set.mem_ofPred_eq]
      rw [hζ_eq_s ω₂]
    calc
      Q {ω₂ : ℕ → E | ζ (ω₁, ω₂) ∈ D}
          = Q {ω₂ : ℕ → E | ζs ω₂ ∈ D} := by rw [hset]
      _ = (Q.map ζs) D := by
            rw [Measure.map_apply hζs_meas hD]
            rfl
      _ = transformKernel ν η₁ D := by rw [hQmap]
  have hCond : HasCondDistrib ζ ξ (transformKernel ν) P' := by
    refine ⟨(hξ_meas.prodMk hζ_meas).aemeasurable, ?_⟩
    refine Measure.ext_prod fun {A D} hA hD => ?_
    let S : Set (Ω₀ × (ℕ → E)) := {ω | ξ ω ∈ A ∧ ζ ω ∈ D}
    have hSmeas : MeasurableSet S := (hξ_meas hA).inter (hζ_meas hD)
    have hpair_meas : Measurable fun ω : Ω₀ × (ℕ → E) => (ξ ω, ζ ω) :=
      hξ_meas.prodMk hζ_meas
    have hLHS : (P'.map (fun ω : Ω₀ × (ℕ → E) => (ξ ω, ζ ω))) (A ×ˢ D) = P' S := by
      rw [Measure.map_apply hpair_meas (hA.prod hD)]
      rfl
    have hLHS_int : P' S =
        ∫⁻ ω₁ in η ⁻¹' A, transformKernel ν (η ω₁) D ∂P₀ := by
      dsimp [P', S]
      rw [Measure.prod_apply hSmeas]
      have hfun : (fun ω₁ : Ω₀ => Q (Prod.mk ω₁ ⁻¹' S)) =
          (η ⁻¹' A).indicator (fun ω₁ => transformKernel ν (η ω₁) D) := by
        funext ω₁
        by_cases h₁ : η ω₁ ∈ A
        · rw [Set.indicator_of_mem (show ω₁ ∈ η ⁻¹' A from h₁)]
          have hsec : Prod.mk ω₁ ⁻¹' S = {ω₂ : ℕ → E | ζ (ω₁, ω₂) ∈ D} := by
            ext ω₂
            simp [S, ξ, h₁]
          rw [hsec, hfixed ω₁ D hD]
        · rw [Set.indicator_of_notMem (show ω₁ ∉ η ⁻¹' A from h₁)]
          have hsec : Prod.mk ω₁ ⁻¹' S = ∅ := by
            ext ω₂
            simp [S, ξ, h₁]
          rw [hsec, measure_empty]
      rw [hfun, lintegral_indicator (measurableSet_preimage hη_meas hA)]
    have hRHS : ((P'.map ξ) ⊗ₘ transformKernel ν) (A ×ˢ D) =
        ∫⁻ m in A, transformKernel ν m D ∂(P'.map ξ) :=
      Measure.compProd_apply_prod hA hD
    have hRHS_int : (∫⁻ m in A, transformKernel ν m D ∂(P'.map ξ)) =
        ∫⁻ ω₁ in η ⁻¹' A, transformKernel ν (η ω₁) D ∂P₀ := by
      have hmapξ : P'.map ξ = P₀.map η := by
        change (P₀.prod Q).map (η ∘ Prod.fst) = P₀.map η
        rw [← Measure.map_map hη_meas measurable_fst, measurePreserving_fst.map_eq]
      rw [hmapξ]
      exact setLIntegral_map hA (Kernel.measurable_coe (transformKernel ν) hD) hη_meas
    calc
      (P'.map (fun ω : Ω₀ × (ℕ → E) => (ξ ω, ζ ω))) (A ×ˢ D)
          = P' S := hLHS
      _ = ∫⁻ ω₁ in η ⁻¹' A, transformKernel ν (η ω₁) D ∂P₀ := hLHS_int
      _ = ∫⁻ m in A, transformKernel ν m D ∂(P'.map ξ) := hRHS_int.symm
      _ = ((P'.map ξ) ⊗ₘ transformKernel ν) (A ×ˢ D) := hRHS.symm
  refine ⟨hνmk, hsource, ?_, hCond⟩
  exact { measurable := hζ_meas
          ae_isBoundedlyFinite := Filter.Eventually.of_forall hζ_bf
          ae_isPointMeasure := Filter.Eventually.of_forall hζ_pt }

/-- Used for [kallenberg2021], Theorem 29.11 (the Poisson law of marked spacings): if `W` is an
i.i.d. sequence of pairs `(spacing, mark)` with law `expMeasure r × μ`, then the point process whose
points are the accumulated spacings with their marks is a Poisson process with intensity
`(r · λ) ⊗ μ`; almost surely the accumulated spacings are strictly increasing and tend to infinity.
-/
theorem poisson_points {E : Type v} [MeasurableSpace E] [StandardBorelSpace E]
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure E} [IsProbabilityMeasure μ] {r : ℝ≥0} (hr : 0 < r)
    {W : ℕ → Ω → ℝ × E} (hm : ∀ i, Measurable (W i)) (hi : iIndepFun W P)
    (hl : ∀ i, HasLaw (W i) ((expMeasure r).prod μ) P) :
    IsPoissonProcess (fun ω ↦ points (fun i ↦ W i ω)) ((r • lebesgueNNReal).prod μ) P ∧
      ∀ᵐ ω ∂P, StrictMono (arrival (fun i ↦ W i ω)) ∧
        Tendsto (arrival (fun i ↦ W i ω)) atTop atTop := by
  classical
  let bornE : Bornology E :=
    Bornology.ofBounded Set.univ trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ => trivial)
  let locE : LocalizedSpace E := by
    refine ⟨fun _ => Set.univ, monotone_const, fun _ => MeasurableSet.univ, fun _ => ?_,
      fun {_} _ => ⟨0, Set.subset_univ _⟩⟩
    exact (Bornology.isBounded_ofBounded_iff Set.univ).2 trivial
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have : SigmaFinite (r • lebesgueNNReal) := SMul.sigmaFinite r
  have : (r • lebesgueNNReal).IsBoundedlyFinite :=
    Kallenberg.Internal.PointProcesses.isBoundedlyFinite_smul_lebesgueNNReal r
  obtain ⟨Ω₀, m₀, P₀, η, hP₀, hη⟩ :=
    Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess (r • lebesgueNNReal)
  have : IsProbabilityMeasure P₀ := hP₀
  obtain ⟨η', hη'meas, hη'good, hη'eq⟩ := Kallenberg.Internal.JumpProcess.exists_good_version hr hη
  have hη'pois : IsPoissonProcess η' (r • lebesgueNNReal) P₀ :=
    Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hη'meas
      (IdentDistrib.of_ae_eq hη'meas.aemeasurable hη'eq) hη
  let Q : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ => μ
  let P' : Measure (Ω₀ × (ℕ → E)) := P₀.prod Q
  have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have : IsProbabilityMeasure P' := by dsimp [P']; infer_instance
  let ξ : Ω₀ × (ℕ → E) → Measure ℝ≥0 := fun ω => η' ω.1
  let M : ℕ → Ω₀ × (ℕ → E) → E := fun n ω => ω.2 n
  let V : ℕ → Ω₀ × (ℕ → E) → ℝ × E := fun n ω => (pointSpacing (ξ ω) n, M n ω)
  let ζ : Ω₀ × (ℕ → E) → Measure (ℝ≥0 × E) := fun ω => points (fun n => V n ω)
  have hπfst : MeasurePreserving Prod.fst P' P₀ := by
    dsimp [P']
    exact measurePreserving_fst
  have hξ_pois : IsPoissonProcess ξ (r • lebesgueNNReal) P' :=
    Kallenberg.Internal.InfinitelyDivisible.IsPoissonProcess.comp_measurePreserving hπfst hη'pois
  have hRand : IsRandomization ζ ξ (Kernel.const ℝ≥0 μ) P' :=
    isRandomization_marked (μ := μ) (η := η') hη'meas hη'good
  have hPoisζ : IsPoissonProcess ζ ((r • lebesgueNNReal).prod μ) P' := by
    have h := (Kallenberg.isPoissonProcess_of_isRandomization hξ_pois hRand).2
    rwa [Measure.compProd_const] at h
  obtain ⟨_, hspacing_law, hspacing_ind⟩ :=
    Kallenberg.Internal.JumpProcess.iid_pointSpacing_of_isPoissonProcess hr hξ_pois
  have hM_meas : ∀ n, Measurable (M n) := fun n => (measurable_pi_apply n).comp measurable_snd
  have hπsnd : MeasurePreserving Prod.snd P' Q := by
    dsimp [P']
    exact measurePreserving_snd
  have hM_ind : iIndepFun M P' := by
    have hQcoord : iIndepFun (fun n (ω₂ : ℕ → E) => ω₂ n) Q :=
      iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ (ω : E) => ω) (by fun_prop)
    exact Kallenberg.Internal.InfinitelyDivisible.iIndepFun.comp_measurePreserving hπsnd
      (fun n => measurable_pi_apply n) hQcoord
  have hVlaw_each : ∀ n, HasLaw (V n) ((expMeasure r).prod μ) P' := by
    intro n
    have hf₁ : Measurable fun ω₁ : Ω₀ => pointSpacing (η' ω₁) n :=
      Kallenberg.Internal.JumpProcess.measurable_pointSpacing hη'meas hη'good n
    have hg₂ : Measurable fun ω₂ : ℕ → E => ω₂ n := measurable_pi_apply n
    have hP₀spacing : P₀.map (fun ω₁ : Ω₀ => pointSpacing (η' ω₁) n) = expMeasure r := by
      calc
        P₀.map (fun ω₁ : Ω₀ => pointSpacing (η' ω₁) n)
            = (P'.map Prod.fst).map (fun ω₁ : Ω₀ => pointSpacing (η' ω₁) n) := by
              rw [hπfst.map_eq]
        _ = P'.map ((fun ω₁ : Ω₀ => pointSpacing (η' ω₁) n) ∘ Prod.fst) :=
          Measure.map_map hf₁ measurable_fst
        _ = expMeasure r := (hspacing_law n).map_eq
    have hmap : P'.map (fun ω : Ω₀ × (ℕ → E) =>
        (pointSpacing (η' ω.1) n, ω.2 n)) = (expMeasure r).prod μ := by
      change (P₀.prod Q).map (Prod.map (fun ω₁ : Ω₀ => pointSpacing (η' ω₁) n)
        (fun ω₂ : ℕ → E => ω₂ n)) = (expMeasure r).prod μ
      have hQeval : Q.map (fun ω₂ : ℕ → E => ω₂ n) = μ := by
        dsimp [Q]
        exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) n
      rw [← Measure.map_prod_map P₀ Q hf₁ hg₂, hP₀spacing, hQeval]
    refine ⟨((hf₁.comp measurable_fst).prodMk (hg₂.comp measurable_snd)).aemeasurable, hmap⟩
  have hVind : iIndepFun V P' := by
    refine (iIndepFun_iff_finset).2 fun s => ?_
    let x : s → Ω₀ × (ℕ → E) → ℝ := fun i ω => pointSpacing (ξ ω) i.1
    let y : s → Ω₀ × (ℕ → E) → E := fun i ω => M i.1 ω
    have hxmeas : ∀ i, Measurable (x i) := fun i =>
      (Kallenberg.Internal.JumpProcess.measurable_pointSpacing hη'meas hη'good i.1).comp measurable_fst
    have hym : ∀ i, Measurable (y i) := fun i =>
      (measurable_pi_apply i.1).comp measurable_snd
    have hxind : iIndepFun x P' := (iIndepFun_iff_finset.1 hspacing_ind) s
    have hyind : iIndepFun y P' := (iIndepFun_iff_finset.1 hM_ind) s
    have hxy : IndepFun (fun ω (i : s) => x i ω) (fun ω (i : s) => y i ω) P' := by
      have hXmeas : Measurable fun ω₁ : Ω₀ => fun i : s => pointSpacing (η' ω₁) i.1 :=
        measurable_pi_iff.2 fun i =>
          Kallenberg.Internal.JumpProcess.measurable_pointSpacing hη'meas hη'good i.1
      have hYmeas : Measurable fun ω₂ : ℕ → E => fun i : s => ω₂ i.1 :=
        measurable_pi_iff.2 fun i => measurable_pi_apply i.1
      have h := indepFun_prod (μ := P₀) (ν := Q) hXmeas hYmeas
      simpa [P', x, y, ξ, M, Function.comp_def] using h
    change iIndepFun (fun i : s => fun ω => (pointSpacing (ξ ω) i.1, M i.1 ω)) P'
    exact Kallenberg.Internal.PointProcesses.iIndepFun_pair_of_indepFun hxmeas hym hxind hyind hxy
  have hVlaw : HasLaw (fun ω i => V i ω)
      (Measure.infinitePi fun _ : ℕ => (expMeasure r).prod μ) P' :=
    hVind.hasLaw_infinitePi hVlaw_each
      (aemeasurable_pi_iff.2 fun n => (hVlaw_each n).aemeasurable)
  have hWlaw : HasLaw (fun ω i => W i ω)
      (Measure.infinitePi fun _ : ℕ => (expMeasure r).prod μ) P :=
    hi.hasLaw_infinitePi hl (aemeasurable_pi_iff.2 fun i => (hl i).aemeasurable)
  have hIdSeq : IdentDistrib (fun ω i => W i ω) (fun ω i => V i ω) P P' :=
    ⟨hWlaw.aemeasurable, hVlaw.aemeasurable, hWlaw.map_eq.trans hVlaw.map_eq.symm⟩
  have hIdPoints : IdentDistrib (fun ω => points (fun i => W i ω))
      (fun ω => points (fun i => V i ω)) P P' :=
    hIdSeq.comp measurable_points
  have hPoisW : IsPoissonProcess (fun ω => points (fun i => W i ω))
      ((r • lebesgueNNReal).prod μ) P :=
    Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib
      (measurable_points.comp (measurable_pi_iff.2 hm)) hIdPoints hPoisζ
  have hVprop : ∀ ω' : Ω₀ × (ℕ → E),
      StrictMono (fun n => arrival (fun i => V i ω') n) ∧
        Tendsto (fun n => arrival (fun i => V i ω') n) atTop atTop := by
    intro ω'
    have hω'good := hη'good ω'.1
    have hEqArr : (fun n : ℕ => arrival (fun i => V i ω') n) =
        fun n : ℕ => Kallenberg.Internal.JumpProcess.timeVal (η' ω'.1) (n + 1) := by
      funext n
      exact arrival_pointSpacing_eq_timeVal (η' ω'.1) ω'.2 n
    rw [hEqArr]
    refine ⟨strictMono_nat_of_lt_succ fun n => ?_, ?_⟩
    · exact hω'good.timeVal_lt_succ (n + 1)
    · exact IsGoodMeasure.tendsto_timeVal_succ_atTop hω'good
  have hIdArr : IdentDistrib
      (fun ω => fun n => arrival (fun i => W i ω) n)
      (fun ω' => fun n => arrival (fun i => V i ω') n) P P' :=
    hIdSeq.comp measurable_arrivalSeq
  have hProp_meas : Measurable (fun f : ℕ → ℝ≥0 => StrictMono f ∧ Tendsto f atTop atTop) :=
    measurableSet_setOfPred.1 measurableSet_strictMono_tendsto_atTop
  have hLawA : HasLaw (fun ω => fun n => arrival (fun i => W i ω) n)
      (P'.map fun ω' => fun n => arrival (fun i => V i ω') n) P :=
    ⟨hIdArr.aemeasurable_fst, hIdArr.map_eq⟩
  have hLawB : HasLaw (fun ω' => fun n => arrival (fun i => V i ω') n)
      (P'.map fun ω' => fun n => arrival (fun i => V i ω') n) P' :=
    ⟨hIdArr.aemeasurable_snd, rfl⟩
  have hTransfer : ∀ᵐ ω ∂P, StrictMono (arrival (fun i => W i ω)) ∧
      Tendsto (arrival (fun i => W i ω)) atTop atTop := by
    refine (hLawA.ae_iff hProp_meas).2 ?_
    exact (hLawB.ae_iff hProp_meas).1 (Filter.Eventually.of_forall hVprop)
  exact ⟨hPoisW, hTransfer⟩

end Kallenberg.Internal.LocalTime

