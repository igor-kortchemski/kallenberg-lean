/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.TransformKernelConstruction
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness
public import Kallenberg.Internal.PointProcesses.MarkingFiltrationChecks
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Kallenberg.Internal.PointProcesses.TransformKernelLaplace

/-! Thinnings of boundedly finite measures: measurable thinning maps, the thinning kernel, and the
law of thinned point processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Classical
open scoped ENNReal NNReal Topology unitInterval symmDiff

namespace Kallenberg.Internal.PointProcesses

/-! ### Thinnings -/

/-- The set of the pairs `(s, u)` with `u < p s`: a thinning with retention probability `p` keeps
the points `s` whose uniform mark `u` is below `p s`. -/
def thinningSet {S : Type*} (p : S → I) : Set (S × I) :=
  {x : S × I | x.2 < p x.1}

/-- The map that keeps the points `(s, u)` with `u < p s` of a measure on `S × [0, 1]`, and forgets
their marks `u`. -/
noncomputable def thinningMap {S : Type*} [MeasurableSpace S] (p : S → I) :
    Measure (S × I) → Measure S :=
  fun η => (η.restrict (thinningSet p)).map Prod.fst

/-- The set `{(s, u) | u < p s}` is measurable. -/
lemma measurable_thinningSet {S : Type*} [MeasurableSpace S] {p : S → I} (hp : Measurable p) :
    MeasurableSet (thinningSet p) := by
  classical
  have hcoer : Measurable fun x : I => (x : ℝ) := measurable_subtype_coe
  have h : MeasurableSet {x : S × I | (x.2 : ℝ) < (p x.1 : ℝ)} :=
    measurableSet_lt (hcoer.comp measurable_snd) (hcoer.comp (hp.comp measurable_fst))
  change MeasurableSet {x : S × I | (x.2 : ℝ) < (p x.1 : ℝ)}
  exact h

/-- The map `thinningMap p` is measurable. -/
lemma measurable_thinningMap {S : Type*} [MeasurableSpace S] {p : S → I} (hp : Measurable p) :
    Measurable (thinningMap p) := by
  classical
  have hA := measurable_thinningSet hp
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hpre : ∀ η, thinningMap p η B = η (Prod.fst ⁻¹' B ∩ thinningSet p) := by
    intro η
    rw [thinningMap]
    rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB)]
  simp_rw [hpre]
  exact Measure.measurable_coe ((measurable_fst hB).inter hA)

private lemma thinningMap_sum_dirac {S : Type*} [MeasurableSpace S] {p : S → I} (hp : Measurable p)
    {ι : Type*} [Countable ι] (u : ι → S × I) :
    thinningMap p (Measure.sum fun i => Measure.dirac (u i)) =
      Measure.sum fun i => if u i ∈ thinningSet p then Measure.dirac (u i).1 else 0 := by
  classical
  have hA := measurable_thinningSet hp
  rw [thinningMap]
  rw [Measure.restrict_sum_of_countable]
  have hrestrict : ∀ i, (Measure.dirac (u i)).restrict (thinningSet p) =
      if u i ∈ thinningSet p then Measure.dirac (u i) else 0 := fun i => by
    classical
    exact restrict_dirac' hA
  simp_rw [hrestrict]
  rw [Measure.map_sum measurable_fst.aemeasurable]
  congr 1
  funext i
  by_cases h : u i ∈ thinningSet p
  · simp [h, Measure.map_dirac' measurable_fst]
  · simp [h]

private lemma thinningKernel_apply_eq_map {S : Type*} [MeasurableSpace S] [Bornology S] {p : S → I}
    (hp : Measurable p) (μ : Measure S) :
    (thinningKernel p) μ =
      (transformKernel (randomizationKernel (Kernel.const S (volume : Measure I))) μ).map
        (thinningMap p) := by
  change ((transformKernel (randomizationKernel (Kernel.const S (volume : Measure I)))).map
    (thinningMap p)) μ = _
  rw [Kernel.map_apply _ (measurable_thinningMap hp)]

private lemma sum_dirac_le_of_le {S : Type*} [MeasurableSpace S] {ι : Type*}
    (s : ι → S) {c : ι → ℝ≥0∞} (hc : ∀ i, c i ≤ 1) :
    Measure.sum (fun i => c i • Measure.dirac (s i)) ≤
      Measure.sum (fun i => Measure.dirac (s i)) := by
  rw [Measure.le_iff]
  intro B hB
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  calc
    c i * (Measure.dirac (s i)) B ≤ 1 * (Measure.dirac (s i)) B :=
      mul_le_mul_of_nonneg_right (hc i) (by exact zero_le)
    _ = (Measure.dirac (s i)) B := one_mul _

private lemma isPointMeasure_sum_subdirac {S : Type*} [MeasurableSpace S] [Bornology S]
    {ι : Type*} {s : ι → S} {c : ι → ℝ≥0∞} (hc0 : ∀ i, c i = 0 ∨ c i = 1)
    (hbf : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite) :
    (Measure.sum fun i => c i • Measure.dirac (s i)).IsPointMeasure := by
  classical
  have _ : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite := hbf
  intro B hB hb
  let a0 : ι → ℝ≥0∞ := fun i => (Measure.dirac (s i)) B
  have ha0_01 : ∀ i, a0 i = 0 ∨ a0 i = 1 := by
    intro i
    rw [show a0 i = if s i ∈ B then (1 : ℝ≥0∞) else 0 from Measure.dirac_apply' _ hB]
    split_ifs <;> simp
  have hμB : ∑' i, a0 i < ∞ := by
    have hEq : ∑' i, a0 i = (Measure.sum fun i => Measure.dirac (s i)) B := by
      rw [Measure.sum_apply _ hB]
    rw [hEq]
    exact Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded hb
  let a : ι → ℝ≥0∞ := fun i => c i * a0 i
  have ha_01 : ∀ i, a i = 0 ∨ a i = 1 := by
    intro i
    rcases hc0 i with h0 | h1
    · exact Or.inl (by simp [a, h0])
    · rw [show a i = 1 * a0 i by simp [a, h1]]
      rw [one_mul]
      exact ha0_01 i
  have hle : ∑' i, a i ≤ ∑' i, a0 i := by
    refine ENNReal.tsum_le_tsum fun i => ?_
    have hc1 : c i ≤ 1 := by
      rcases hc0 i with h0 | h1
      · simp [h0]
      · simp [h1]
    calc
      a i = c i * a0 i := rfl
      _ ≤ 1 * a0 i := mul_le_mul_of_nonneg_right hc1 (by exact zero_le)
      _ = a0 i := one_mul _
  obtain ⟨n, hn⟩ := exists_natCast_eq_tsum_of_zero_or_one ha_01 (hle.trans_lt hμB).ne
  refine ⟨n, ?_⟩
  have hsum : (Measure.sum fun i => c i • Measure.dirac (s i)) B = ∑' i, a i := by
    rw [Measure.sum_apply _ hB]
    exact tsum_congr fun i => by simp [a, a0, Measure.smul_apply, smul_eq_mul]
  rw [hsum]
  exact hn

private lemma measurableSet_ring_le_fixed {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {R : Set (Set S)} (hRcount : R.Countable)
    (hRgen : ‹MeasurableSpace S› = MeasurableSpace.generateFrom R) (μ : Measure S) :
    MeasurableSet {ν : Measure S | ∀ B ∈ R, ∀ n : ℕ,
      ν (B ∩ LocalizedSpace.seq S n) ≤ μ (B ∩ LocalizedSpace.seq S n)} := by
  have hRmeas : ∀ B ∈ R, MeasurableSet B := fun B hB =>
    hRgen ▸ MeasurableSpace.measurableSet_generateFrom hB
  have hEq : {ν : Measure S | ∀ B ∈ R, ∀ n : ℕ,
      ν (B ∩ LocalizedSpace.seq S n) ≤ μ (B ∩ LocalizedSpace.seq S n)} =
      ⋂ (B : R), ⋂ n : ℕ, {ν : Measure S |
        ν ((B : Set S) ∩ LocalizedSpace.seq S n) ≤ μ ((B : Set S) ∩ LocalizedSpace.seq S n)} := by
    ext ν
    simp
  change MeasurableSet {ν : Measure S | ∀ B ∈ R, ∀ n : ℕ,
      ν (B ∩ LocalizedSpace.seq S n) ≤ μ (B ∩ LocalizedSpace.seq S n)}
  rw [hEq]
  have _ : Countable R := hRcount.to_subtype
  refine MeasurableSet.iInter fun B : R => MeasurableSet.iInter fun n : ℕ => ?_
  have hBm : MeasurableSet ((B : Set S) ∩ LocalizedSpace.seq S n) :=
    (hRmeas B B.2).inter (LocalizedSpace.measurableSet_seq n)
  exact measurableSet_le (Measure.measurable_coe hBm) measurable_const

private lemma measurableSet_le_fixed {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] [MeasurableSpace.CountablyGenerated S] {μ : Measure S}
    (hμ : μ.IsBoundedlyFinite) :
    MeasurableSet {ν : Measure S | ν ≤ μ} := by
  obtain ⟨R, hRcount, hRalg, hRgen⟩ := exists_countable_setAlgebra (S := S)
  have hEq : {ν : Measure S | ν ≤ μ} =
      {ν : Measure S | ∀ B ∈ R, ∀ n : ℕ,
        ν (B ∩ LocalizedSpace.seq S n) ≤ μ (B ∩ LocalizedSpace.seq S n)} := by
    ext ν
    constructor
    · intro hν B hB n
      have hBm : MeasurableSet B := hRgen ▸ MeasurableSpace.measurableSet_generateFrom hB
      exact Measure.le_iff.mp hν (B ∩ LocalizedSpace.seq S n)
        (hBm.inter (LocalizedSpace.measurableSet_seq n))
    · intro hν
      exact le_of_ring_le_of_isBoundedlyFinite hRalg hRgen hμ hν
  rw [hEq]
  exact measurableSet_ring_le_fixed hRcount hRgen μ

private lemma thinningKernel_apply_sum_dirac {S : Type*} [MeasurableSpace S] [Bornology S]
    [StandardBorelSpace S] [LocalizedSpace S] {p : S → I} (hp : Measurable p)
    {ι : Type} [Countable ι] {s : ι → S}
    (hs : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite) :
    (thinningKernel p) (Measure.sum fun i => Measure.dirac (s i)) =
      (Measure.infinitePi fun _ : ι => (volume : Measure I)).map
        (fun v : ι → I => Measure.sum fun i =>
          if v i < p (s i) then Measure.dirac (s i) else 0) := by
  classical
  let ρ₀ : Kernel S (S × I) := randomizationKernel (Kernel.const S (volume : Measure I))
  have hρmarkov : IsMarkovKernel ρ₀ := by
    change IsMarkovKernel (Kernel.id ×ₖ Kernel.const S (volume : Measure I))
    infer_instance
  let Φ : (ι → S × I) → Measure (S × I) := fun u => Measure.sum fun i => Measure.dirac (u i)
  let Ψ : (ι → I) → Measure S := fun v => Measure.sum fun i =>
    if v i < p (s i) then Measure.dirac (s i) else 0
  have hTK : IsTransformKernel ρ₀ (transformKernel ρ₀) := (isTransformKernel_transformKernel ρ₀).1
  have htk : transformKernel ρ₀ (Measure.sum fun i => Measure.dirac (s i)) = transformLaw s ρ₀ :=
    hTK.apply_sum_dirac ι s hs
  have hΦ_meas : Measurable Φ := measurable_sum_dirac
  have hΨ_meas : Measurable Ψ := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hEq : ∀ v, Ψ v B = ∑' i, Set.indicator
        ((fun v : ι → I => (s i, v i)) ⁻¹' thinningSet p)
        (fun _ : ι → I => (Measure.dirac (s i)) B) v := by
      intro v
      rw [show Ψ v = Measure.sum (fun i => if v i < p (s i) then Measure.dirac (s i) else 0) from rfl]
      rw [Measure.sum_apply _ hB]
      refine tsum_congr fun i => ?_
      by_cases h : v i < p (s i)
      · rw [ite_eq_left h, Set.indicator_of_mem (show v ∈ ((fun v : ι → I => (s i, v i)) ⁻¹' thinningSet p) from h)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (show v ∉ ((fun v : ι → I => (s i, v i)) ⁻¹' thinningSet p) from h)]
        rfl
    simp_rw [hEq]
    refine Measurable.tsum fun i => ?_
    have hmeas_i : Measurable fun v : ι → I => (s i, v i) :=
      measurable_const.prodMk (measurable_pi_apply i)
    have hconst : Measurable (fun _ : ι → I => (Measure.dirac (s i)) B) := measurable_const
    exact hconst.indicator (hmeas_i (measurable_thinningSet hp))
  have hmap1 : (thinningKernel p) (Measure.sum fun i => Measure.dirac (s i)) =
      ((Measure.infinitePi fun i => ρ₀ (s i)).map Φ).map (thinningMap p) := by
    rw [thinningKernel_apply_eq_map hp]
    rw [htk]
    rfl
  have hρ : ∀ i, ρ₀ (s i) = (Measure.dirac (s i)).prod (volume : Measure I) := fun i =>
    randomizationKernel_apply _ (s i)
  simp_rw [hρ] at hmap1
  rw [hmap1]
  -- combine maps and replace product of Diracs by pushforward of uniform product
  have hJ_meas : Measurable (fun v : ι → I => fun i => (s i, v i)) :=
    measurable_pi_iff.2 fun i => measurable_const.prodMk (measurable_pi_apply i)
  have hpi : Measure.infinitePi (fun i => (Measure.dirac (s i)).prod (volume : Measure I)) =
      (Measure.infinitePi fun _ : ι => (volume : Measure I)).map
        (fun v : ι → I => fun i => (s i, v i)) := by
    have hleft : Measure.infinitePi (fun i => (Measure.dirac (s i)).prod (volume : Measure I)) =
        Measure.infinitePi (fun i => Measure.map (fun v : I => (s i, v)) (volume : Measure I)) := by
      congr 1
      funext i
      exact Measure.dirac_prod (s i) (ν := (volume : Measure I))
    rw [hleft]
    exact (Measure.infinitePi_map_pi (μ := fun _ : ι => (volume : Measure I))
      (f := fun i (v : I) => (s i, v))
      (fun i => measurable_const.prodMk measurable_id)).symm
  rw [hpi]
  rw [Measure.map_map (measurable_thinningMap hp) hΦ_meas]
  rw [Measure.map_map ((measurable_thinningMap hp).comp hΦ_meas) hJ_meas]
  have hfun : (thinningMap p ∘ Φ) ∘ (fun v : ι → I => fun i => (s i, v i)) = Ψ := by
    funext v
    change thinningMap p (Φ (fun i => (s i, v i))) = Ψ v
    rw [show Φ (fun i => (s i, v i)) = Measure.sum fun i => Measure.dirac (s i, v i) from rfl]
    rw [thinningMap_sum_dirac hp]
    change Measure.sum (fun i => if (s i, v i) ∈ thinningSet p then Measure.dirac (s i) else 0) =
      Measure.sum (fun i => if v i < p (s i) then Measure.dirac (s i) else 0)
    rfl
  rw [hfun]

private lemma measurable_thinningSum {S : Type*} [MeasurableSpace S] {p : S → I}
    (hp : Measurable p) {ι : Type} [Countable ι] {s : ι → S} :
    Measurable fun v : ι → I => Measure.sum fun i =>
      if v i < p (s i) then Measure.dirac (s i) else 0 := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hEq : ∀ v : ι → I, (Measure.sum fun i =>
        if v i < p (s i) then Measure.dirac (s i) else 0) B =
      ∑' i, Set.indicator ((fun v : ι → I => (s i, v i)) ⁻¹' thinningSet p)
        (fun _ : ι → I => (Measure.dirac (s i)) B) v := by
    intro v
    rw [Measure.sum_apply _ hB]
    refine tsum_congr fun i => ?_
    by_cases h : v i < p (s i)
    · rw [ite_eq_left h, Set.indicator_of_mem
        (show v ∈ ((fun v : ι → I => (s i, v i)) ⁻¹' thinningSet p) from h)]
    · rw [ite_eq_right h, Set.indicator_of_notMem
        (show v ∉ ((fun v : ι → I => (s i, v i)) ⁻¹' thinningSet p) from h)]
      rfl
  simp_rw [hEq]
  refine Measurable.tsum fun i => ?_
  have hmeas_i : Measurable fun v : ι → I => (s i, v i) :=
    measurable_const.prodMk (measurable_pi_apply i)
  have hconst : Measurable (fun _ : ι → I => (Measure.dirac (s i)) B) := measurable_const
  exact hconst.indicator (hmeas_i (measurable_thinningSet hp))

private lemma thinningKernel_apply_concentrated {S : Type*} [MeasurableSpace S] [Bornology S]
    [StandardBorelSpace S] [LocalizedSpace S] {p : S → I} (hp : Measurable p)
    {μ : Measure S} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) :
    (thinningKernel p) μ {ν : Measure S | ν.IsPointMeasure ∧ ν ≤ μ} = 1 := by
  classical
  obtain ⟨ι, hι, s, hs⟩ := exists_sum_dirac_of_isPointMeasure hbf hpt
  have _ : Countable ι := hι
  have hbf_sum : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite := by
    rw [hs]; exact hbf
  let Ψ : (ι → I) → Measure S := fun v => Measure.sum fun i =>
    if v i < p (s i) then Measure.dirac (s i) else 0
  have hEq : (thinningKernel p) μ =
      (Measure.infinitePi fun _ : ι => (volume : Measure I)).map Ψ := by
    have h := thinningKernel_apply_sum_dirac (S := S) (p := p) hp (ι := ι) (s := s) hbf_sum
    rw [hs] at h
    exact h
  have hΨ_meas : Measurable Ψ := measurable_thinningSum hp
  have hSet_meas : MeasurableSet {ν : Measure S | ν.IsPointMeasure ∧ ν ≤ μ} :=
    measurableSet_isPointMeasure.inter (measurableSet_le_fixed hbf)
  have hmem : ∀ v : ι → I, Ψ v ∈ {ν : Measure S | ν.IsPointMeasure ∧ ν ≤ μ} := by
    intro v
    let c : ι → ℝ≥0∞ := fun i => if v i < p (s i) then 1 else 0
    have hΨ_eq : Ψ v = Measure.sum fun i => c i • Measure.dirac (s i) := by
      change Measure.sum (fun i => if v i < p (s i) then Measure.dirac (s i) else 0) =
        Measure.sum (fun i => c i • Measure.dirac (s i))
      congr 1
      funext i
      by_cases h : v i < p (s i) <;> simp [c, h]
    have hc01 : ∀ i, c i = 0 ∨ c i = 1 := by
      intro i
      by_cases h : v i < p (s i) <;> simp [c, h]
    have hc1 : ∀ i, c i ≤ 1 := by
      intro i
      rcases hc01 i with h0 | h1
      · simp [h0]
      · simp [h1]
    constructor
    · rw [hΨ_eq]
      exact isPointMeasure_sum_subdirac (s := s) (c := c) hc01 hbf_sum
    · rw [hΨ_eq, ← hs]
      exact sum_dirac_le_of_le s hc1
  rw [hEq, Measure.map_apply hΨ_meas hSet_meas]
  have hpre : Ψ ⁻¹' {ν : Measure S | ν.IsPointMeasure ∧ ν ≤ μ} = Set.univ := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hmem v
  rw [hpre, measure_univ]

/-- For a measurable `p`, the kernel of the `p`-thinnings is a Markov kernel. -/
lemma isMarkovKernel_thinningKernel {S : Type*} [MeasurableSpace S] [Bornology S]
    [StandardBorelSpace S] [LocalizedSpace S] {p : S → I} (hp : Measurable p) :
    IsMarkovKernel (thinningKernel p) := by
  let ρ₀ : Kernel S (S × I) := randomizationKernel (Kernel.const S (volume : Measure I))
  have hρmarkov : IsMarkovKernel ρ₀ := by
    change IsMarkovKernel (Kernel.id ×ₖ Kernel.const S (volume : Measure I))
    infer_instance
  have hTK : IsMarkovKernel (transformKernel ρ₀) :=
    (isTransformKernel_transformKernel ρ₀).1.isMarkovKernel
  change IsMarkovKernel (((transformKernel ρ₀).map (thinningMap p)))
  exact Kernel.IsMarkovKernel.map (transformKernel ρ₀) (measurable_thinningMap hp)

/-- Check of `IsThinning`: a thinning of `ξ` is a point process, and almost surely it is at most
`ξ`. -/
theorem isPointProcess_and_ae_le_of_isThinning {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [StandardBorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ζ ξ : Ω → Measure S} {p : S → I}
    (hζ : IsThinning ζ ξ p P) :
    IsPointProcess ζ P ∧ ∀ᵐ ω ∂P, ζ ω ≤ ξ ω := by
  classical
  have hAmarkov : IsMarkovKernel (thinningKernel p) := isMarkovKernel_thinningKernel hζ.measurable_retention
  let pair : Ω → Measure S × Measure S := fun ω => (ξ ω, ζ ω)
  have hpair_meas : Measurable pair := hζ.source.measurable.prodMk hζ.measurable
  have hLaw : HasLaw pair ((P.map ξ) ⊗ₘ thinningKernel p) P := hζ.hasCondDistrib
  have hpair_pre : ∀ {B : Set (Measure S × Measure S)}, MeasurableSet B → P (pair ⁻¹' B) =
      ((P.map ξ) ⊗ₘ thinningKernel p) B := by
    intro B hB
    rw [← Measure.map_apply hpair_meas hB, hLaw.map_eq]
  -- auxiliary: for a.e. μ under P.map ξ, the thinning kernel gives mass 1 to a measurable set
  have haeV := ae_isBoundedlyFinite_and_isPointMeasure_map hζ.source
  -- point measure
  let Apt : Set (Measure S × Measure S) := {q | q.2.IsPointMeasure}
  have hApt_meas : MeasurableSet Apt := measurableSet_isPointMeasure.preimage measurable_snd
  have hQ_Apt : ((P.map ξ) ⊗ₘ thinningKernel p) Apt = 1 := by
    rw [Measure.compProd_apply hApt_meas]
    have hfun_ae : (fun μ => (thinningKernel p) μ (Prod.mk μ ⁻¹' Apt)) =ᵐ[P.map ξ]
        fun _ => (1 : ℝ≥0∞) := by
      filter_upwards [haeV] with μ hμ
      have hle1 : (thinningKernel p) μ {ν : Measure S | ν.IsPointMeasure} ≤ 1 := by
        calc
          (thinningKernel p) μ {ν : Measure S | ν.IsPointMeasure}
              ≤ (thinningKernel p) μ Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := by simp
      have hge1 : 1 ≤ (thinningKernel p) μ {ν : Measure S | ν.IsPointMeasure} := by
        have hsub : {ν : Measure S | ν.IsPointMeasure ∧ ν ≤ μ} ⊆
            {ν : Measure S | ν.IsPointMeasure} := fun ν hν => hν.1
        calc
          1 = (thinningKernel p) μ {ν : Measure S | ν.IsPointMeasure ∧ ν ≤ μ} :=
            (thinningKernel_apply_concentrated hζ.measurable_retention hμ.1 hμ.2).symm
          _ ≤ (thinningKernel p) μ {ν : Measure S | ν.IsPointMeasure} := measure_mono hsub
      exact le_antisymm hle1 hge1
    rw [lintegral_congr_ae hfun_ae]
    simp
  have hP_Apt : P {ω : Ω | (ζ ω).IsPointMeasure} = 1 := by
    have hset : pair ⁻¹' Apt = {ω : Ω | (ζ ω).IsPointMeasure} := rfl
    rw [← hset, hpair_pre hApt_meas, hQ_Apt]
  have hToPoint : ∀ᵐ ω ∂P, (ζ ω).IsPointMeasure := by
    rw [ae_iff]
    have hcompl : {ω : Ω | ¬ (ζ ω).IsPointMeasure} = (pair ⁻¹' Apt)ᶜ := by
      ext ω; simp [pair, Apt]
    rw [hcompl, measure_compl (hpair_meas hApt_meas) (by rw [hpair_pre hApt_meas, hQ_Apt]; exact ENNReal.one_ne_top)]
    rw [hpair_pre hApt_meas, hQ_Apt, measure_univ, tsub_self]
  have hPoint : IsPointProcess ζ P :=
    (isPointProcess_iff).2 ⟨hζ.measurable, hToPoint⟩
  -- domination
  obtain ⟨R, hRcount, hRalg, hRgen⟩ := exists_countable_setAlgebra (S := S)
  let C : Set (Measure S × Measure S) := {q | q.1.IsBoundedlyFinite ∧
    ∀ B ∈ R, ∀ n : ℕ, q.2 (B ∩ LocalizedSpace.seq S n) ≤ q.1 (B ∩ LocalizedSpace.seq S n)}
  have hC_meas : MeasurableSet C := measurableSet_order_ring hRcount hRgen
  have hC_le : ∀ q ∈ C, q.2 ≤ q.1 := fun q hq =>
    le_of_ring_le_of_isBoundedlyFinite hRalg hRgen hq.1 hq.2
  have hQ_C : ((P.map ξ) ⊗ₘ thinningKernel p) C = 1 := by
    rw [Measure.compProd_apply hC_meas]
    have hfun_ae : (fun μ => (thinningKernel p) μ (Prod.mk μ ⁻¹' C)) =ᵐ[P.map ξ]
        fun _ => (1 : ℝ≥0∞) := by
      filter_upwards [haeV] with μ hμ
      have hsub : {ν : Measure S | ν.IsPointMeasure ∧ ν ≤ μ} ⊆ Prod.mk μ ⁻¹' C := by
        intro ν hν
        refine ⟨hμ.1, ?_⟩
        intro B hB n
        have hBm : MeasurableSet B := hRgen ▸ MeasurableSpace.measurableSet_generateFrom hB
        exact Measure.le_iff.mp hν.2 (B ∩ LocalizedSpace.seq S n)
          (hBm.inter (LocalizedSpace.measurableSet_seq n))
      have hge1 : 1 ≤ (thinningKernel p) μ (Prod.mk μ ⁻¹' C) := by
        calc
          1 = (thinningKernel p) μ {ν : Measure S | ν.IsPointMeasure ∧ ν ≤ μ} :=
            (thinningKernel_apply_concentrated hζ.measurable_retention hμ.1 hμ.2).symm
          _ ≤ (thinningKernel p) μ (Prod.mk μ ⁻¹' C) := measure_mono hsub
      have hle1 : (thinningKernel p) μ (Prod.mk μ ⁻¹' C) ≤ 1 := by
        calc
          (thinningKernel p) μ (Prod.mk μ ⁻¹' C) ≤ (thinningKernel p) μ Set.univ :=
            measure_mono (Set.subset_univ _)
          _ = 1 := by simp
      exact le_antisymm hle1 hge1
    rw [lintegral_congr_ae hfun_ae]
    simp
  have hP_C : P (pair ⁻¹' C) = 1 := by
    rw [hpair_pre hC_meas, hQ_C]
  have hLe : ∀ᵐ ω ∂P, ζ ω ≤ ξ ω := by
    rw [ae_iff]
    have hcomp : {ω : Ω | ¬ ζ ω ≤ ξ ω} ⊆ (pair ⁻¹' C)ᶜ := by
      intro ω hω hmem
      exact hω (hC_le (pair ω) hmem)
    refine measure_mono_null hcomp ?_
    rw [measure_compl (hpair_meas hC_meas) (by rw [hP_C]; exact ENNReal.one_ne_top), hP_C,
      measure_univ, tsub_self]
  exact ⟨hPoint, hLe⟩

private lemma hasLaw_indicator_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) {p : I}
    (hPA : P A = ENNReal.ofReal (p : ℝ)) :
    HasLaw (fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) ω)
      (bernoulliMeasure (1 : ℝ≥0∞) 0 p) P := by
  classical
  have hcoe : ∀ q : I, (unitInterval.toNNReal q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
    intro q
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  have hAc : P Aᶜ = (unitInterval.toNNReal (σ p) : ℝ≥0∞) := by
    rw [measure_compl hA (measure_ne_top _ _), hPA, measure_univ]
    have hsum : (unitInterval.toNNReal p : ℝ≥0∞) + (unitInterval.toNNReal (σ p) : ℝ≥0∞) = 1 := by
      exact_mod_cast unitInterval.toNNReal_add_toNNReal_symm p
    calc
      1 - ENNReal.ofReal (p : ℝ) = 1 - (unitInterval.toNNReal p : ℝ≥0∞) := by rw [hcoe p]
      _ = (unitInterval.toNNReal (σ p) : ℝ≥0∞) := by
        exact ENNReal.sub_eq_of_eq_add ENNReal.coe_ne_top (by rw [← hsum, add_comm])
  refine ⟨?_, ?_⟩
  · exact (measurable_const.indicator hA).aemeasurable
  refine eq_bernoulliMeasure (x := (1 : ℝ≥0∞)) (y := 0) (p := p) ?_ ?_ ?_ ?_
  · intro s hs h1 h0
    rw [Measure.map_apply (measurable_const.indicator hA) hs]
    have hpre : (fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) ω) ⁻¹' s = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      by_cases hω : ω ∈ A <;> simp [Set.indicator, hω, h1, h0]
    rw [hpre, measure_univ]
  · intro s hs h1 h0
    rw [Measure.map_apply (measurable_const.indicator hA) hs]
    have hpre : (fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) ω) ⁻¹' s = A := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [Set.indicator, hω, h1, h0]
    rw [hpre, hPA, hcoe]
  · intro s hs h1 h0
    rw [Measure.map_apply (measurable_const.indicator hA) hs]
    have hpre : (fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) ω) ⁻¹' s = Aᶜ := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [Set.indicator, hω, h1, h0]
    rw [hpre, hAc]
  · intro s hs h1 h0
    rw [Measure.map_apply (measurable_const.indicator hA) hs]
    have hpre : (fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) ω) ⁻¹' s = ∅ := by
      ext ω
      by_cases hω : ω ∈ A <;> simp [Set.indicator, hω, h1, h0]
    rw [hpre, measure_empty]

private lemma hasLaw_uniform_bernoulli {p : I} :
    HasLaw (fun u : I => if u < p then (1 : ℝ≥0∞) else 0)
      (bernoulliMeasure (1 : ℝ≥0∞) 0 p) (volume : Measure I) := by
  classical
  have hcoe : ∀ q : I, (unitInterval.toNNReal q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := by
    intro q
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  have hmeas : Measurable fun u : I => if u < p then (1 : ℝ≥0∞) else 0 :=
    measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
  refine ⟨hmeas.aemeasurable, ?_⟩
  refine eq_bernoulliMeasure (x := (1 : ℝ≥0∞)) (y := 0) (p := p) ?_ ?_ ?_ ?_
  · intro s hs h1 h0
    rw [Measure.map_apply hmeas hs]
    have hpre : (fun u : I => if u < p then (1 : ℝ≥0∞) else 0) ⁻¹' s = Set.univ := by
      ext u; by_cases hu : u < p <;> simp [hu, h1, h0]
    rw [hpre, measure_univ]
  · intro s hs h1 h0
    rw [Measure.map_apply hmeas hs]
    have hpre : (fun u : I => if u < p then (1 : ℝ≥0∞) else 0) ⁻¹' s = Set.Iio p := by
      ext u; by_cases hu : u < p <;> simp [hu, h1, h0]
    rw [hpre, unitInterval.volume_Iio, hcoe]
  · intro s hs h1 h0
    rw [Measure.map_apply hmeas hs]
    have hpre : (fun u : I => if u < p then (1 : ℝ≥0∞) else 0) ⁻¹' s = Set.Ici p := by
      ext u
      by_cases hu : u < p
      · simp [hu, h1]
      · simp [hu, h0, not_lt.mp hu]
    rw [hpre, unitInterval.volume_Ici, hcoe, unitInterval.coe_symm_eq]
  · intro s hs h1 h0
    rw [Measure.map_apply hmeas hs]
    have hpre : (fun u : I => if u < p then (1 : ℝ≥0∞) else 0) ⁻¹' s = ∅ := by
      ext u; by_cases hu : u < p <;> simp [hu, h1, h0]
    rw [hpre, measure_empty]

/-- Check of `IsThinning`: if the events `A i` are independent, with probabilities `p (s i)`, then
keeping the point `s_i` on `A i` only gives a `p`-thinning of `∑ δ_{s_i}`. -/
theorem isThinning_sum_indicator_smul_dirac {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [StandardBorelSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : S → I} (hp : Measurable p)
    {ι : Type} [Countable ι] {s : ι → S}
    (hs : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite)
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hPA : ∀ i, P (A i) = ENNReal.ofReal (p (s i))) (hind : iIndepSet A P) :
    IsThinning (fun ω ↦ Measure.sum fun i ↦ (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω • Measure.dirac (s i))
      (fun _ ↦ Measure.sum fun i ↦ Measure.dirac (s i)) p P := by
  classical
  let μ : Measure S := Measure.sum fun i => Measure.dirac (s i)
  let ζ : Ω → Measure S := fun ω => Measure.sum fun i =>
    (A i).indicator (fun _ => (1 : ℝ≥0∞)) ω • Measure.dirac (s i)
  let ξ : Ω → Measure S := fun _ => μ
  let E : (ι → ℝ≥0∞) → Measure S := fun ε => Measure.sum fun i => ε i • Measure.dirac (s i)
  have hE : Measurable E := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hEq : ∀ ε : ι → ℝ≥0∞, E ε B = ∑' i, ε i * (Measure.dirac (s i)) B := by
      intro ε
      rw [show E ε = Measure.sum (fun i => ε i • Measure.dirac (s i)) from rfl]
      rw [Measure.sum_apply _ hB]
      exact tsum_congr fun i => by rw [Measure.smul_apply, smul_eq_mul]
    simp_rw [hEq]
    exact Measurable.tsum fun i => (measurable_pi_apply i).mul measurable_const
  let XA : ι → Ω → ℝ≥0∞ := fun i ω => (A i).indicator (fun _ => (1 : ℝ≥0∞)) ω
  have hXA_meas : ∀ i, Measurable (XA i) :=
    fun i => measurable_const.indicator (hA i)
  have hζ_meas : Measurable ζ := by
    change Measurable fun ω => E (fun i => XA i ω)
    exact hE.comp (measurable_pi_iff.2 hXA_meas)
  have hPointμ : μ.IsPointMeasure := isPointMeasure_sum_dirac _ hs
  have hSource : IsPointProcess ξ P :=
    { measurable := measurable_const
      ae_isBoundedlyFinite := Filter.Eventually.of_forall fun _ => hs
      ae_isPointMeasure := Filter.Eventually.of_forall fun _ => hPointμ }
  let Ber : ι → Measure ℝ≥0∞ := fun i => bernoulliMeasure (1 : ℝ≥0∞) 0 (p (s i))
  have hBer : ∀ i, HasLaw (XA i) (Ber i) P :=
    fun i => hasLaw_indicator_bernoulli (hA i) (hPA i)
  have hIndA : iIndepFun XA P := hind.iIndepFun_indicator (β := ℝ≥0∞)
  have hLaw_A : HasLaw (fun ω i => XA i ω) (Measure.infinitePi Ber) P :=
    iIndepFun.hasLaw_infinitePi (X := XA) (μ := Ber) hBer hIndA
      (measurable_pi_iff.2 hXA_meas).aemeasurable
  let XU : ι → (ι → I) → ℝ≥0∞ := fun i u =>
    if u i < p (s i) then (1 : ℝ≥0∞) else 0
  have hXU_meas : ∀ i, Measurable (XU i) :=
    fun i => measurable_const.ite
      (measurableSet_lt (measurable_pi_apply i) measurable_const) measurable_const
  let πU : Measure (ι → I) := Measure.infinitePi fun _ : ι => (volume : Measure I)
  have hLaw_U : HasLaw (fun u i => XU i u) (Measure.infinitePi Ber) πU := by
    refine ⟨(measurable_pi_iff.2 hXU_meas).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_pi (μ := fun _ : ι => (volume : Measure I))
      (f := fun i (u : I) => if u < p (s i) then (1 : ℝ≥0∞) else 0)
      (fun i => measurable_const.ite
        (measurableSet_lt measurable_id measurable_const) measurable_const)]
    congr 1
    funext i
    exact (hasLaw_uniform_bernoulli (p := p (s i))).map_eq
  have hmap_ζ : P.map ζ = (Measure.infinitePi Ber).map E := by
    have hcomp : ζ = E ∘ (fun ω i => XA i ω) := by
      funext ω
      rfl
    have hmeas_pi : Measurable fun ω : Ω => fun i : ι => XA i ω :=
      measurable_pi_iff.2 hXA_meas
    rw [hcomp, ← Measure.map_map hE hmeas_pi, hLaw_A.map_eq]
  let Ψ : (ι → I) → Measure S := fun u => Measure.sum fun i =>
    if u i < p (s i) then Measure.dirac (s i) else 0
  have hKernel0 : (thinningKernel p) μ = πU.map Ψ :=
    thinningKernel_apply_sum_dirac (S := S) (p := p) hp (ι := ι) (s := s) hs
  have hΨ_eq : Ψ = E ∘ (fun u i => XU i u) := by
    funext u
    change Measure.sum (fun i => if u i < p (s i) then Measure.dirac (s i) else 0) =
      Measure.sum (fun i => XU i u • Measure.dirac (s i))
    congr 1
    funext i
    by_cases h : u i < p (s i) <;> simp [XU, h]
  have hmap_kernel : (thinningKernel p) μ = (Measure.infinitePi Ber).map E := by
    have hmeas_pi : Measurable fun u : (ι → I) => fun i : ι => XU i u :=
      measurable_pi_iff.2 hXU_meas
    rw [hKernel0, hΨ_eq, ← Measure.map_map hE hmeas_pi, hLaw_U.map_eq]
  have hLaw : HasLaw ζ ((thinningKernel p) μ) P := by
    refine ⟨hζ_meas.aemeasurable, ?_⟩
    rw [hmap_ζ, hmap_kernel]
  have hmarkov : IsMarkovKernel (thinningKernel p) := isMarkovKernel_thinningKernel hp
  have hCond : HasCondDistrib ζ ξ (thinningKernel p) P :=
    hasCondDistrib_const_of_hasLaw (x := μ) hLaw
  exact
    { source := hSource
      measurable_retention := hp
      measurable := hζ_meas
      hasCondDistrib := hCond }

end Kallenberg.Internal.PointProcesses
