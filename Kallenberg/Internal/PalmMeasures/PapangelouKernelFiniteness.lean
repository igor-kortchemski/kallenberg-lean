/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.ReducedCampbellMeasure

/-! # Finiteness of the Papangelou kernel

Proof of the first assertions of Corollary 31.16 of [kallenberg2021], stated in
`Kallenberg.PalmMeasures.GibbsKernels`. The Papangelou kernel is bounded by the reduced Campbell
measure, and the masses of the sets where it should be finite, or zero, are computed for this
measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- For a natural number `n` and `m`, the truncated subtraction by `1` and the indicator of equality
with `m` satisfy the arithmetic identity needed when deleting one point from a point measure. -/
private theorem natCast_mul_tsub_one_indicator (n m : ℕ) :
    (n : ℝ≥0∞) * (if (n : ℝ≥0∞) - 1 = (m : ℝ≥0∞) then 1 else 0) =
      if (n : ℝ≥0∞) = (m : ℝ≥0∞) + 1 then (m : ℝ≥0∞) + 1 else 0 := by
  cases n with
  | zero => simp
  | succ k =>
    have hsub : ((k + 1 : ℕ) : ℝ≥0∞) - 1 = (k : ℝ≥0∞) := by
      rw [Nat.cast_add, Nat.cast_one, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
    rw [hsub]
    by_cases hk : k = m
    · subst hk
      simp
    · simp [hk]

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]

/-- For a boundedly finite point measure `μ`, the integral over `s ∈ K` of the indicator that
`(μ - δ_s) K = m` equals `m + 1` when `μ K = m + 1` and `0` otherwise. -/
private theorem lintegral_sub_dirac_indicator_of_pointMeasure
    {μ : Measure S} (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure)
    {K : Set S} (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) (m : ℕ) :
    ∫⁻ s, (K.indicator (1 : S → ℝ≥0∞)) s *
        (if (μ - Measure.dirac s) K = (m : ℝ≥0∞) then 1 else 0) ∂μ =
      if μ K = (m : ℝ≥0∞) + 1 then (m : ℝ≥0∞) + 1 else 0 := by
  classical
  obtain ⟨ι, _, σ, hσ⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf hpt
  obtain ⟨n, hn⟩ := hpt K hK hKb
  let μ' : Measure S := Measure.sum fun i ↦ Measure.dirac (σ i)
  have hμ' : μ' = μ := hσ
  have hμ'K : μ' K = (n : ℝ≥0∞) := by
    rw [hμ']
    exact hn
  change ∫⁻ s, (K.indicator (1 : S → ℝ≥0∞)) s *
      (if (μ - Measure.dirac s) K = (m : ℝ≥0∞) then 1 else 0) ∂μ = _
  rw [← hμ']
  rw [lintegral_sum_measure]
  simp_rw [lintegral_dirac]
  let c : ℝ≥0∞ := if μ' K - 1 = (m : ℝ≥0∞) then 1 else 0
  have hterm : ∀ i : ι, (K.indicator (1 : S → ℝ≥0∞)) (σ i) *
      (if (μ' - Measure.dirac (σ i)) K = (m : ℝ≥0∞) then 1 else 0) =
        (K.indicator (1 : S → ℝ≥0∞)) (σ i) * c := by
    intro i
    by_cases hi : σ i ∈ K
    · have hle : Measure.dirac (σ i) ≤ μ' := by
        rw [Measure.le_iff]
        intro A hA
        rw [Measure.sum_apply _ hA]
        exact ENNReal.le_tsum (f := fun j : ι ↦ (Measure.dirac (σ j)) A) i
      have hsub : (μ' - Measure.dirac (σ i)) K = μ' K - 1 := by
        rw [Measure.sub_apply hK hle, Measure.dirac_apply_of_mem hi]
      simp only [Set.indicator_of_mem hi, Pi.one_apply, one_mul, c, hsub]
    · simp only [Set.indicator_of_notMem hi, zero_mul]
  calc
    ∑' i : ι, (K.indicator (1 : S → ℝ≥0∞)) (σ i) *
        (if (μ' - Measure.dirac (σ i)) K = (m : ℝ≥0∞) then 1 else 0)
        = ∑' i : ι, (K.indicator (1 : S → ℝ≥0∞)) (σ i) * c := tsum_congr hterm
    _ = (∑' i : ι, (K.indicator (1 : S → ℝ≥0∞)) (σ i)) * c := ENNReal.tsum_mul_right
    _ = μ' K * c := by
      congr 1
      rw [Measure.sum_apply _ hK]
      refine tsum_congr fun i ↦ ?_
      rw [Measure.dirac_apply' _ hK]
    _ = (n : ℝ≥0∞) * (if (n : ℝ≥0∞) - 1 = (m : ℝ≥0∞) then 1 else 0) := by
      dsimp [c]
      rw [hμ'K]
    _ = if (n : ℝ≥0∞) = (m : ℝ≥0∞) + 1 then (m : ℝ≥0∞) + 1 else 0 :=
      natCast_mul_tsub_one_indicator n m
    _ = if μ' K = (m : ℝ≥0∞) + 1 then (m : ℝ≥0∞) + 1 else 0 := by rw [hμ'K]

/-- For a Papangelou kernel `g` of a point process `ξ`, the mass of `g` on a bounded measurable
set `K`, restricted to the event `{ξ K = m}`, is bounded by `(m + 1) P{ξ K = m + 1}`. -/
private theorem lintegral_papangelouKernel_apply_le
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure S} {g : Kernel (BoundedlyFiniteMeasure S) S}
    (hξ : IsPointProcess ξ P) (hg : IsPapangelouKernel g ξ P)
    {K : Set S} (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) (m : ℕ) :
    ∫⁻ ω, (if ((ξ ω).boundedlyFiniteVersion : Measure S) K = (m : ℝ≥0∞)
        then (g ((ξ ω).boundedlyFiniteVersion)) K else 0) ∂P ≤
      ((m : ℝ≥0∞) + 1) * P {ω | (ξ ω) K = (m : ℝ≥0∞) + 1} := by
  classical
  have : IsSFiniteKernel g := hg.isSFiniteKernel
  let V : Ω → BoundedlyFiniteMeasure S := fun ω ↦ (ξ ω).boundedlyFiniteVersion
  have hV : Measurable V :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  let A : Set (BoundedlyFiniteMeasure S × S) :=
    {z | (z.1 : Measure S) K = (m : ℝ≥0∞) ∧ z.2 ∈ K}
  have hval : Measurable fun z : BoundedlyFiniteMeasure S × S ↦ (z.1 : Measure S) K :=
    (Measure.measurable_coe hK).comp (measurable_subtype_coe.comp measurable_fst)
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun hval measurable_const).inter (hK.preimage measurable_snd)
  have hInner : ∀ μ : BoundedlyFiniteMeasure S,
      ∫⁻ s, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) (μ, s) ∂(g μ) =
        if (μ : Measure S) K = (m : ℝ≥0∞) then (g μ) K else 0 := by
    intro μ
    by_cases hμ : (μ : Measure S) K = (m : ℝ≥0∞)
    · have hfun : (fun s : S ↦
          A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) (μ, s)) =
            K.indicator (1 : S → ℝ≥0∞) := by
        funext s
        by_cases hs : s ∈ K <;> simp [Set.indicator, A, hμ, hs]
      rw [hfun, lintegral_indicator_one hK]
      simp [hμ]
    · have hfun : (fun s : S ↦
          A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) (μ, s)) = 0 := by
        funext s
        by_cases hs : s ∈ K <;> simp [Set.indicator, A, hμ, hs]
      rw [hfun, lintegral_zero_fun]
      simp [hμ]
  have hset : MeasurableSet {μ : BoundedlyFiniteMeasure S | (μ : Measure S) K = (m : ℝ≥0∞)} :=
    measurableSet_eq_fun ((Measure.measurable_coe hK).comp measurable_subtype_coe) measurable_const
  have hf : Measurable fun μ : BoundedlyFiniteMeasure S ↦
      (if (μ : Measure S) K = (m : ℝ≥0∞) then (g μ) K else 0) := by
    have heq : (fun μ : BoundedlyFiniteMeasure S ↦
        (if (μ : Measure S) K = (m : ℝ≥0∞) then (g μ) K else 0)) =
        {μ : BoundedlyFiniteMeasure S | (μ : Measure S) K = (m : ℝ≥0∞)}.indicator
          (fun μ ↦ (g μ) K) := by
      funext μ
      by_cases hμ : (μ : Measure S) K = (m : ℝ≥0∞) <;> simp [Set.indicator, hμ]
    rw [heq]
    exact (g.measurable_coe hK).indicator hset
  have hLHS : ((P.map V) ⊗ₘ g) A =
      ∫⁻ ω, (if (V ω : Measure S) K = (m : ℝ≥0∞) then (g (V ω)) K else 0) ∂P := by
    calc ((P.map V) ⊗ₘ g) A
        = ∫⁻ z, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) z ∂((P.map V) ⊗ₘ g) :=
            (lintegral_indicator_one hA).symm
    _ = ∫⁻ μ, ∫⁻ s, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) (μ, s) ∂(g μ) ∂(P.map V) :=
          Measure.lintegral_compProd (measurable_const.indicator hA)
    _ = ∫⁻ μ, (if (μ : Measure S) K = (m : ℝ≥0∞) then (g μ) K else 0) ∂(P.map V) :=
          lintegral_congr hInner
    _ = ∫⁻ ω, (if (V ω : Measure S) K = (m : ℝ≥0∞) then (g (V ω)) K else 0) ∂P :=
          lintegral_map hf hV
  have hFmeas : Measurable fun z : S × BoundedlyFiniteMeasure S ↦
      A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) z.swap :=
    (measurable_const.indicator hA).comp measurable_swap
  have hR : ((reducedCampbellMeasure ξ P).map Prod.swap) A =
      ∫⁻ ω, (if (ξ ω) K = (m : ℝ≥0∞) + 1 then (m : ℝ≥0∞) + 1 else 0) ∂P := by
    calc ((reducedCampbellMeasure ξ P).map Prod.swap) A
        = ∫⁻ z, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) z
            ∂((reducedCampbellMeasure ξ P).map Prod.swap) :=
            (lintegral_indicator_one hA).symm
    _ = ∫⁻ z, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) z.swap
            ∂(reducedCampbellMeasure ξ P) :=
          lintegral_map (measurable_const.indicator hA) measurable_swap
    _ = ∫⁻ ω, ∫⁻ s, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞)
            ((s, (ξ ω - Measure.dirac s).boundedlyFiniteVersion).swap) ∂(ξ ω) ∂P :=
          lintegral_reducedCampbellMeasure hξ hFmeas
    _ = ∫⁻ ω, ∫⁻ s, (K.indicator (1 : S → ℝ≥0∞)) s *
            (if (ξ ω - Measure.dirac s) K = (m : ℝ≥0∞) then 1 else 0) ∂(ξ ω) ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure] with ω hb hp
          have hfun : (fun s : S ↦ A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞)
              ((s, (ξ ω - Measure.dirac s).boundedlyFiniteVersion).swap)) =
              fun s : S ↦ (K.indicator (1 : S → ℝ≥0∞)) s *
                (if (ξ ω - Measure.dirac s) K = (m : ℝ≥0∞) then 1 else 0) := by
            funext s
            have hsubbf : (ξ ω - Measure.dirac s).IsBoundedlyFinite := isBoundedlyFinite_sub_dirac hb s
            have hcoe := Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hsubbf
            by_cases hs : s ∈ K <;>
              by_cases hm : (ξ ω - Measure.dirac s) K = (m : ℝ≥0∞) <;>
              simp [Set.indicator, A, hcoe, Prod.swap, hs, hm]
          rw [hfun]
    _ = ∫⁻ ω, (if (ξ ω) K = (m : ℝ≥0∞) + 1 then (m : ℝ≥0∞) + 1 else 0) ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure] with ω hb hp
          rw [lintegral_sub_dirac_indicator_of_pointMeasure hb hp hK hKb m]
  calc ∫⁻ ω, (if (V ω : Measure S) K = (m : ℝ≥0∞) then (g (V ω)) K else 0) ∂P
      = ((P.map V) ⊗ₘ g) A := hLHS.symm
    _ ≤ ((reducedCampbellMeasure ξ P).map Prod.swap) A := hg.compProd_le A
    _ = ∫⁻ ω, (if (ξ ω) K = (m : ℝ≥0∞) + 1 then (m : ℝ≥0∞) + 1 else 0) ∂P := hR
    _ = ((m : ℝ≥0∞) + 1) * P {ω | (ξ ω) K = (m : ℝ≥0∞) + 1} := by
          have hB : MeasurableSet {ω | (ξ ω) K = (m : ℝ≥0∞) + 1} :=
            measurableSet_eq_fun ((Measure.measurable_coe hK).comp hξ.measurable) measurable_const
          have hfun : (fun ω ↦ (if (ξ ω) K = (m : ℝ≥0∞) + 1 then (m : ℝ≥0∞) + 1 else 0)) =
              {ω | (ξ ω) K = (m : ℝ≥0∞) + 1}.indicator (fun _ ↦ (m : ℝ≥0∞) + 1) := by
            funext ω
            by_cases h : (ξ ω) K = (m : ℝ≥0∞) + 1 <;> simp [Set.indicator, h]
          rw [hfun, lintegral_indicator_const hB]

/-- The Papangelou kernel of a point process is almost surely finite on the bounded sets. -/
private theorem ae_isBoundedlyFinite_of_isPapangelouKernel
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure S} {g : Kernel (BoundedlyFiniteMeasure S) S}
    (hξ : IsPointProcess ξ P) (hg : IsPapangelouKernel g ξ P) :
    ∀ᵐ ω ∂P, (g (ξ ω).boundedlyFiniteVersion).IsBoundedlyFinite := by
  have hK : ∀ k : ℕ, ∀ᵐ ω ∂P,
      (g (ξ ω).boundedlyFiniteVersion) (LocalizedSpace.seq S k) < ∞ := by
    intro k
    have hfin : ∀ m : ℕ, ∀ᵐ ω ∂P,
        ((ξ ω).boundedlyFiniteVersion : Measure S) (LocalizedSpace.seq S k) = (m : ℝ≥0∞) →
          (g ((ξ ω).boundedlyFiniteVersion)) (LocalizedSpace.seq S k) < ∞ := by
      intro m
      have hle := lintegral_papangelouKernel_apply_le hξ hg
        (K := LocalizedSpace.seq S k) (LocalizedSpace.measurableSet_seq k)
        (LocalizedSpace.isBounded_seq k) m
      have hprob : P {ω : Ω | (ξ ω) (LocalizedSpace.seq S k) = (m : ℝ≥0∞) + 1} ≤ 1 := by
        have h : P {ω : Ω | (ξ ω) (LocalizedSpace.seq S k) = (m : ℝ≥0∞) + 1} ≤ P Set.univ :=
          measure_mono (Set.subset_univ _)
        simpa using h
      have hbn : ((m : ℝ≥0∞) + 1) *
          P {ω : Ω | (ξ ω) (LocalizedSpace.seq S k) = (m : ℝ≥0∞) + 1} < ∞ := by
        calc ((m : ℝ≥0∞) + 1) * P {ω : Ω | (ξ ω) (LocalizedSpace.seq S k) = (m : ℝ≥0∞) + 1}
            ≤ ((m : ℝ≥0∞) + 1) * 1 := by gcongr
          _ = (m : ℝ≥0∞) + 1 := mul_one _
          _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top m, ENNReal.one_lt_top⟩
      have hlt : ∫⁻ ω, (if ((ξ ω).boundedlyFiniteVersion : Measure S) (LocalizedSpace.seq S k) = (m : ℝ≥0∞)
          then (g ((ξ ω).boundedlyFiniteVersion)) (LocalizedSpace.seq S k) else 0) ∂P < ∞ :=
        hle.trans_lt hbn
      have hmeas_f : Measurable fun ω : Ω ↦
          (if ((ξ ω).boundedlyFiniteVersion : Measure S) (LocalizedSpace.seq S k) = (m : ℝ≥0∞)
            then (g ((ξ ω).boundedlyFiniteVersion)) (LocalizedSpace.seq S k) else 0) := by
        have hV : Measurable fun ω : Ω ↦ (ξ ω).boundedlyFiniteVersion :=
          Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
        have hset : MeasurableSet {μ : BoundedlyFiniteMeasure S |
            (μ : Measure S) (LocalizedSpace.seq S k) = (m : ℝ≥0∞)} :=
          measurableSet_eq_fun
            ((Measure.measurable_coe (LocalizedSpace.measurableSet_seq k)).comp measurable_subtype_coe)
            measurable_const
        have hf : Measurable fun μ : BoundedlyFiniteMeasure S ↦
            (if (μ : Measure S) (LocalizedSpace.seq S k) = (m : ℝ≥0∞)
              then (g μ) (LocalizedSpace.seq S k) else 0) := by
          have heq : (fun μ : BoundedlyFiniteMeasure S ↦
              (if (μ : Measure S) (LocalizedSpace.seq S k) = (m : ℝ≥0∞)
                then (g μ) (LocalizedSpace.seq S k) else 0)) =
              {μ : BoundedlyFiniteMeasure S |
                (μ : Measure S) (LocalizedSpace.seq S k) = (m : ℝ≥0∞)}.indicator
                (fun μ ↦ (g μ) (LocalizedSpace.seq S k)) := by
            funext μ
            by_cases hμ : (μ : Measure S) (LocalizedSpace.seq S k) = (m : ℝ≥0∞) <;>
              simp [Set.indicator, hμ]
          rw [heq]
          exact (g.measurable_coe (LocalizedSpace.measurableSet_seq k)).indicator hset
        exact hf.comp hV
      filter_upwards [ae_lt_top hmeas_f hlt.ne] with ω hω hmem
      simpa [hmem] using hω
    have hall := ae_all_iff.2 hfin
    filter_upwards [hall, hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure] with ω hω hb hp
    obtain ⟨n, hn⟩ := hp (LocalizedSpace.seq S k) (LocalizedSpace.measurableSet_seq k)
      (LocalizedSpace.isBounded_seq k)
    refine hω n ?_
    rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hb]
    exact hn
  have hall := ae_all_iff.2 hK
  filter_upwards [hall] with ω hω
  exact Measure.isBoundedlyFinite_iff_seq.2 hω

/-- For a simple point process, the Papangelou kernel almost surely gives no mass to its atoms. -/
private theorem ae_apply_atoms_eq_zero_of_isPapangelouKernel
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure S} {g : Kernel (BoundedlyFiniteMeasure S) S}
    (hξ : IsPointProcess ξ P) (hg : IsPapangelouKernel g ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) :
    ∀ᵐ ω ∂P, g (ξ ω).boundedlyFiniteVersion (ξ ω).atoms = 0 := by
  classical
  have : IsSFiniteKernel g := hg.isSFiniteKernel
  let V : Ω → BoundedlyFiniteMeasure S := fun ω ↦ (ξ ω).boundedlyFiniteVersion
  have hV : Measurable V :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  let A : Set (BoundedlyFiniteMeasure S × S) := {z | 0 < (z.1 : Measure S) {z.2}}
  have happly : Measurable fun p : BoundedlyFiniteMeasure S × S ↦ (p.1 : Measure S) {p.2} :=
    Kallenberg.Internal.Measure.measurable_apply_singleton (S := S)
  have hA : MeasurableSet A :=
    measurableSet_lt (measurable_const : Measurable fun _ : BoundedlyFiniteMeasure S × S ↦
      (0 : ℝ≥0∞)) happly
  have hf : Measurable fun μ : BoundedlyFiniteMeasure S ↦
      (g μ) (Measure.atoms (μ : Measure S)) := by
    have h := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := g) hA
    convert h using 1
    funext μ
    congr 1
  have hLHS : ((P.map V) ⊗ₘ g) A =
      ∫⁻ ω, (g (V ω)) (Measure.atoms (V ω : Measure S)) ∂P := by
    have hinner : ∀ μ : BoundedlyFiniteMeasure S,
        ∫⁻ s, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) (μ, s) ∂(g μ) =
          (g μ) (Measure.atoms (μ : Measure S)) := by
      intro μ
      have hpre : Prod.mk μ ⁻¹' A = Measure.atoms (μ : Measure S) := by
        ext s
        simp [A, Measure.atoms]
      have hmeas_atoms : MeasurableSet (Measure.atoms (μ : Measure S)) := by
        rw [← hpre]
        exact measurable_prodMk_left hA
      have hfun : (fun s : S ↦
          A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) (μ, s)) =
            (Measure.atoms (μ : Measure S)).indicator (1 : S → ℝ≥0∞) := by
        funext s
        by_cases hs : s ∈ Measure.atoms (μ : Measure S)
        · have hmem : (μ, s) ∈ A := by simpa [A, Measure.atoms] using hs
          rw [Set.indicator_of_mem hs, Set.indicator_of_mem hmem]
          simp
        · have hmem : (μ, s) ∉ A := by simpa [A, Measure.atoms] using hs
          rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hmem]
      rw [hfun, lintegral_indicator_one hmeas_atoms]
    calc ((P.map V) ⊗ₘ g) A
        = ∫⁻ z, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) z
            ∂((P.map V) ⊗ₘ g) :=
            (lintegral_indicator_one hA).symm
    _ = ∫⁻ μ, ∫⁻ s, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) (μ, s)
            ∂(g μ) ∂(P.map V) :=
          Measure.lintegral_compProd (measurable_const.indicator hA)
    _ = ∫⁻ μ, (g μ) (Measure.atoms (μ : Measure S)) ∂(P.map V) :=
          lintegral_congr hinner
    _ = ∫⁻ ω, (g (V ω)) (Measure.atoms (V ω : Measure S)) ∂P :=
          lintegral_map hf hV
  have hFmeas : Measurable fun z : S × BoundedlyFiniteMeasure S ↦
      A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) z.swap :=
    (measurable_const.indicator hA).comp measurable_swap
  have hR : ((reducedCampbellMeasure ξ P).map Prod.swap) A =
      ∫⁻ ω, ∫⁻ s, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞)
        ((s, (ξ ω - Measure.dirac s).boundedlyFiniteVersion).swap) ∂(ξ ω) ∂P := by
    calc ((reducedCampbellMeasure ξ P).map Prod.swap) A
        = ∫⁻ z, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) z
            ∂((reducedCampbellMeasure ξ P).map Prod.swap) :=
            (lintegral_indicator_one hA).symm
    _ = ∫⁻ z, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞) z.swap
            ∂(reducedCampbellMeasure ξ P) :=
          lintegral_map (measurable_const.indicator hA) measurable_swap
    _ = ∫⁻ ω, ∫⁻ s, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞)
            ((s, (ξ ω - Measure.dirac s).boundedlyFiniteVersion).swap) ∂(ξ ω) ∂P :=
          lintegral_reducedCampbellMeasure hξ hFmeas
  have hRzero : ((reducedCampbellMeasure ξ P).map Prod.swap) A = 0 := by
    rw [hR]
    have hzero : ∀ᵐ ω ∂P, ∫⁻ s, A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞)
        ((s, (ξ ω - Measure.dirac s).boundedlyFiniteVersion).swap) ∂(ξ ω) = 0 := by
      filter_upwards [hξ.ae_isBoundedlyFinite, hsimple] with ω hb hs
      have hfun : (fun s : S ↦ A.indicator (1 : BoundedlyFiniteMeasure S × S → ℝ≥0∞)
          ((s, (ξ ω - Measure.dirac s).boundedlyFiniteVersion).swap)) = 0 := by
        funext s
        have hsubbf : (ξ ω - Measure.dirac s).IsBoundedlyFinite := isBoundedlyFinite_sub_dirac hb s
        have hcoe := Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hsubbf
        have hsingleton : (ξ ω - Measure.dirac s) {s} = 0 := by
          rw [sub_dirac_eq_restrict_compl_add_smul (ξ ω) s, Measure.add_apply,
            Measure.restrict_apply (measurableSet_singleton s), Set.inter_compl_self, measure_empty,
            zero_add, Measure.smul_apply, smul_eq_mul,
            Measure.dirac_apply_of_mem (Set.mem_singleton s), mul_one]
          rcases hs.2 s with h0 | h1
          · rw [h0]; simp
          · rw [h1]; simp
        simp [Set.indicator, A, hcoe, hsingleton, Prod.swap]
      rw [hfun]
      exact lintegral_zero_fun
    rw [lintegral_congr_ae hzero]
    simp
  have hle : ((P.map V) ⊗ₘ g) A ≤ ((reducedCampbellMeasure ξ P).map Prod.swap) A :=
    hg.compProd_le A
  rw [hLHS, hRzero] at hle
  have hzero_int : ∫⁻ ω, (g (V ω)) (Measure.atoms (V ω : Measure S)) ∂P = 0 :=
    le_antisymm hle zero_le
  have hae : ∀ᵐ ω ∂P, (g (V ω)) (Measure.atoms (V ω : Measure S)) = 0 :=
    (lintegral_eq_zero_iff (hf.comp hV)).1 hzero_int
  filter_upwards [hae, hξ.ae_isBoundedlyFinite] with ω hω hb
  rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hb] at hω
  exact hω

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : Ω → Measure S} {g : Kernel (BoundedlyFiniteMeasure S) S}

/-- [kallenberg2021], Corollary 31.16, first assertions: the Papangelou kernel of a point process
is almost surely finite on bounded sets, and, if the process is simple, it almost surely gives no
mass to the points of `ξ`. -/
theorem ae_isBoundedlyFinite_papangelouKernel_and_apply_atoms
    (hξ : IsPointProcess ξ P) (hg : IsPapangelouKernel g ξ P) :
    (∀ᵐ ω ∂P, (g (ξ ω).boundedlyFiniteVersion).IsBoundedlyFinite) ∧
      ((∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) →
        ∀ᵐ ω ∂P, g (ξ ω).boundedlyFiniteVersion (ξ ω).atoms = 0) :=
  ⟨ae_isBoundedlyFinite_of_isPapangelouKernel hξ hg,
    fun hsimple ↦ ae_apply_atoms_eq_zero_of_isPapangelouKernel hξ hg hsimple⟩

end Kallenberg.Internal.PalmMeasures
