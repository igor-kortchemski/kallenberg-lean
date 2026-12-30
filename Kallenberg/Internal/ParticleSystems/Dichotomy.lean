/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.StableMeans
public import Kallenberg.Internal.ParticleSystems.SpinePermutations
public import Kallenberg.Internal.ParticleSystems.VanishingFields
public import Kallenberg.Internal.ParticleSystems.PoissonOrbit
public import Kallenberg.Internal.ParticleSystems.HitDecay

/-! # Auxiliary results: Hitting and truncation alternatives

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterStability`: the
hitting and truncation alternatives. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

variable {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-- Under decay at every truncation level `k`, the infimum over the successor generation of the
mean truncated mass is `0`. -/
private lemma iInf_succ_eq_zero_of_tendsto_zero {r : ℝ}
    (hdec : ∀ k : ℕ, Tendsto (fun n : ℕ =>
      ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν n 0) atTop (𝓝 0)) (k : ℕ) :
    (⨅ n : ℕ, ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν (n + 1) 0) = 0 := by
  have hshift : Tendsto (fun n : ℕ =>
      ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν (n + 1) 0) atTop (𝓝 0) :=
    (hdec k).comp (Filter.tendsto_add_atTop_nat 1)
  refine le_antisymm ?_ bot_le
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hshift (fun n => iInf_le _ n)

/-- Under decay at every truncation level `k`, the infima over the successor generation of the
mean truncated masses tend to `0`. -/
private lemma tendsto_iInf_succ_eq_zero {r : ℝ}
    (hdec : ∀ k : ℕ, Tendsto (fun n : ℕ =>
      ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν n 0) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ =>
      ⨅ n : ℕ, ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν (n + 1) 0) atTop (𝓝 0) := by
  have h := iInf_succ_eq_zero_of_tendsto_zero (ν := ν) (r := r) hdec
  simpa only [h] using tendsto_const_nhds (x := (0 : ℝ≥0∞))

/-- [kallenberg2021], Lemma 30.22 (Matthes et al.): a critical, invariant cluster kernel on `ℝ^d`
is stable iff `L_r > 0` for every `r > 0`. -/
theorem isStableCluster_iff_clusterHitLimit_pos (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) :
    IsStableCluster ν ↔ ∀ r : ℝ, 0 < r → 0 < clusterHitLimit ν r := by
  constructor
  · intro hstable
    rcases clusterHitLimit_eq_zero_or_pos hν hcrit hinv with hz | hpos
    · exfalso
      have hvan : IsVanishingCluster ν := VanishingFields.vanish hν hcrit hinv hz
      obtain ⟨hQ0, hjoin0⟩ := PoissonOrbit.isStationaryPointLaw_poissonStart (d := d) (1 : ℝ≥0)
      have hfin0 : (PoissonOrbit.poissonStart d (1 : ℝ≥0)).join (euclideanCube 1) < ∞ := by
        rw [hjoin0]
        exact ENNReal.coe_lt_top
      have hp0 : 0 < (PoissonOrbit.poissonStart d (1 : ℝ≥0)).join (euclideanCube 1) := by
        rw [hjoin0]
        norm_num
      exact (VanishingFields.exclude hQ0 hfin0 hp0 hvan).1 hstable
    · exact hpos
  · intro hl
    exact (isStableCluster_iff_tendsto_iSup_lintegral hν hcrit hinv).mpr
      (StableMeans.positive hν hcrit hinv hl)

/-- [kallenberg2021], proof of Theorem 30.20: property (ii) of this theorem holds iff `L_r = 0`
for every `r > 0`. -/
theorem isVanishingCluster_iff_clusterHitLimit_eq_zero (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) :
    IsVanishingCluster ν ↔ ∀ r : ℝ, 0 < r → clusterHitLimit ν r = 0 := by
  constructor
  · intro hvan
    rcases clusterHitLimit_eq_zero_or_pos hν hcrit hinv with hz | hpos
    · exact hz
    · exfalso
      have hstable : IsStableCluster ν :=
        (isStableCluster_iff_clusterHitLimit_pos hν hcrit hinv).mpr hpos
      obtain ⟨hQ0, hjoin0⟩ := PoissonOrbit.isStationaryPointLaw_poissonStart (d := d) (1 : ℝ≥0)
      have hfin0 : (PoissonOrbit.poissonStart d (1 : ℝ≥0)).join (euclideanCube 1) < ∞ := by
        rw [hjoin0]
        exact ENNReal.coe_lt_top
      have hp0 : 0 < (PoissonOrbit.poissonStart d (1 : ℝ≥0)).join (euclideanCube 1) := by
        rw [hjoin0]
        norm_num
      exact (VanishingFields.exclude hQ0 hfin0 hp0 hvan).1 hstable
  · exact VanishingFields.vanish hν hcrit hinv

/-- [kallenberg2021], Theorem 30.20 (Matthes et al.), the dichotomy: a critical, invariant cluster
kernel `ν` on `ℝ^d` has one and only one of two properties: stability or vanishing. -/
theorem xor_isStableCluster_isVanishingCluster (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) :
    Xor (IsStableCluster ν) (IsVanishingCluster ν) := by
  rcases clusterHitLimit_eq_zero_or_pos hν hcrit hinv with hz | hpos
  · have hvan : IsVanishingCluster ν :=
      (isVanishingCluster_iff_clusterHitLimit_eq_zero hν hcrit hinv).mpr hz
    have hnot : ¬ IsStableCluster ν := by
      intro hstable
      have hpos := (isStableCluster_iff_clusterHitLimit_pos hν hcrit hinv).mp hstable
      exact (ne_of_gt (hpos 1 one_pos)) (hz 1 one_pos)
    exact Or.inr ⟨hvan, hnot⟩
  · have hstable : IsStableCluster ν :=
      (isStableCluster_iff_clusterHitLimit_pos hν hcrit hinv).mpr hpos
    have hnot : ¬ IsVanishingCluster ν := by
      intro hvan
      have hz := (isVanishingCluster_iff_clusterHitLimit_eq_zero hν hcrit hinv).mp hvan
      exact (ne_of_gt (hpos 1 one_pos)) (hz 1 one_pos)
    exact Or.inl ⟨hstable, hnot⟩

/-- [kallenberg2021], Lemma 30.23 (i) (Matthes et al.): for a critical and invariant cluster kernel
`ν` on `ℝ^d` and any radius `r > 0`, stability of `ν` is equivalent to
`inf_{n ≥ 1} E ‖χ_n^{r,k}‖ → 1` as `k → ∞`. -/
theorem isStableCluster_iff_tendsto_iInf_sparsePart (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) {r : ℝ} (hr : 0 < r) :
    IsStableCluster ν ↔
      Tendsto (fun k : ℕ ↦ ⨅ n : ℕ, ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν (n + 1) 0) atTop (𝓝 1) := by
  constructor
  · intro hstable
    have hL : 0 < clusterHitLimit ν r :=
      (isStableCluster_iff_clusterHitLimit_pos hν hcrit hinv).mp hstable r hr
    exact (SpinePermutations.alternatives hν hcrit hinv hr).1 hL
  · intro hlim
    rcases clusterHitLimit_eq_zero_or_pos hν hcrit hinv with hz | hpos
    · have hL0 : clusterHitLimit ν r = 0 := hz r hr
      have hdec : ∀ k : ℕ, Tendsto (fun n : ℕ =>
          ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν n 0) atTop (𝓝 0) :=
        fun k => (SpinePermutations.alternatives hν hcrit hinv hr).2 hL0 k
      have hzero := tendsto_iInf_succ_eq_zero (ν := ν) (r := r) hdec
      exact absurd (tendsto_nhds_unique hlim hzero) one_ne_zero
    · exact (isStableCluster_iff_clusterHitLimit_pos hν hcrit hinv).mpr hpos

/-- [kallenberg2021], Lemma 30.23 (ii) (Matthes et al.): for a critical and invariant cluster kernel
`ν` on `ℝ^d` and any radius `r > 0`, instability of `ν` is equivalent to `E ‖χ_n^{r,k}‖ → 0` as
`n → ∞`, for every `k`. -/
theorem not_isStableCluster_iff_tendsto_sparsePart (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) {r : ℝ} (hr : 0 < r) :
    ¬ IsStableCluster ν ↔ ∀ k : ℕ, Tendsto (fun n ↦ ∫⁻ χ, χ.sparsePart r k Set.univ ∂clusterIterate ν n 0) atTop (𝓝 0) := by
  constructor
  · intro hnot k
    have hL0 : clusterHitLimit ν r = 0 := by
      rcases clusterHitLimit_eq_zero_or_pos hν hcrit hinv with hz | hpos
      · exact hz r hr
      · exfalso
        exact hnot ((isStableCluster_iff_clusterHitLimit_pos hν hcrit hinv).mpr hpos)
    exact (SpinePermutations.alternatives hν hcrit hinv hr).2 hL0 k
  · intro hdec hstable
    have hLpos : 0 < clusterHitLimit ν r :=
      (isStableCluster_iff_clusterHitLimit_pos hν hcrit hinv).mp hstable r hr
    have hlim1 := (SpinePermutations.alternatives hν hcrit hinv hr).1 hLpos
    have hlim0 := tendsto_iInf_succ_eq_zero (ν := ν) (r := r) hdec
    exact absurd (tendsto_nhds_unique hlim1 hlim0) one_ne_zero

end Kallenberg.Internal.ParticleSystems
