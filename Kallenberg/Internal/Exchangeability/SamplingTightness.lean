/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.ExchangeableLimits
public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Kallenberg.Internal.FunctionalConvergence.ContinuousProcessDistribution
-- `import all` for the private `isTightMeasureSet_range_map_of_tendstoInDistribution`
import all Kallenberg.Internal.FunctionalConvergence.ContinuousProcessDistribution
import Kallenberg.Internal.FunctionalConvergence.ProhorovTightness
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria

/-! # Auxiliary results: Tightness and convergence under time alignment

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.SamplingLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability.SamplingTightness

/-- If a sequence of random paths converges in distribution, then the laws of the paths are tight.
-/
theorem of_limit {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → CadlagMap I ℝ}
    {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → CadlagMap I ℝ} (h : TendstoInDistribution X atTop Z P P') :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) := by
  let : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace (CadlagMap I ℝ) :=
    TopologicalSpace.upgradeIsCompletelyMetrizable (CadlagMap I ℝ)
  exact Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_range_map_of_tendstoInDistribution h

/-- The closeness hypothesis is symmetric in the two sequences of paths. -/
private lemma hc_swap {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → CadlagMap I ℝ} {Y : ∀ n, Ω n → CadlagMap I ℝ}
    (hc : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {w | ¬ ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ δ ∧ |X n w (φ t) - Y n w t| ≤ δ}) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {w | ¬ ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ δ ∧ |Y n w (φ t) - X n w t| ≤ δ}) atTop (𝓝 0) := by
  intro δ hδ
  have h_eq : (fun n ↦ P n {w | ¬ ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ δ ∧ |Y n w (φ t) - X n w t| ≤ δ}) =
      (fun n ↦ P n {w | ¬ ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ δ ∧ |X n w (φ t) - Y n w t| ≤ δ}) := by
    funext n
    congr 1
    ext w
    constructor
    · intro hbad hgood
      obtain ⟨φ, hφ⟩ := hgood
      apply hbad
      refine ⟨φ.symm, fun t ↦ ?_⟩
      have h1 := hφ (φ.symm t)
      rw [OrderIso.apply_symm_apply] at h1
      exact ⟨by rw [dist_comm]; exact h1.1, by rw [abs_sub_comm]; exact h1.2⟩
    · intro hbad hgood
      obtain ⟨φ, hφ⟩ := hgood
      apply hbad
      refine ⟨φ.symm, fun t ↦ ?_⟩
      have h1 := hφ (φ.symm t)
      rw [OrderIso.apply_symm_apply] at h1
      exact ⟨by rw [dist_comm]; exact h1.1, by rw [abs_sub_comm]; exact h1.2⟩
  rw [h_eq]
  exact hc δ hδ

/-- If the clocks `ψ k` of `[0, 1]` tend locally uniformly to the identity and `x k ∘ ψ k` tends
locally uniformly to `x0`, then for large `k`, uniformly in the time, `ψ k` is close to the identity
and `x k ∘ ψ k` is close to `x0`. -/
private lemma uniform_clock_bounds_of_tendstoLocallyUniformly {ψ : ℕ → I ≃o I}
    {x : ℕ → CadlagMap I ℝ} {x0 : CadlagMap I ℝ}
    (hψid : TendstoLocallyUniformly (fun k t ↦ ψ k t) id atTop)
    (hψx : TendstoLocallyUniformly (fun k t ↦ x k (ψ k t)) x0 atTop) :
    (∀ η > 0, ∀ᶠ k in atTop, ∀ t : I, dist (ψ k t) t < η) ∧
      ∀ η > 0, ∀ᶠ k in atTop, ∀ t : I, dist (x0 t) (x k (ψ k t)) < η := by
  constructor
  · intro η hη
    have h1 := (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace
      (F := fun k t ↦ (ψ k) t) (f := id) (p := atTop)).mp hψid
    have h2 := (Metric.tendstoUniformly_iff.mp h1) η hη
    filter_upwards [h2] with k hk t
    have hkt : dist t (ψ k t) < η := hk t
    rwa [dist_comm] at hkt
  · intro η hη
    have h1 := (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace
      (F := fun k t ↦ x k ((ψ k) t)) (f := x0) (p := atTop)).mp hψx
    have h2 := (Metric.tendstoUniformly_iff.mp h1) η hη
    simpa [Function.comp_def] using h2

/-- On a compact set of càdlàg paths, the test functions of the Skorohod topology are uniformly
continuous for the time-alignment relation: if a path in a compact set can be brought close to
another path by a clock that is close to the identity, then the two paths have close values under
any bounded continuous test function. -/
private lemma exists_delta_of_isCompact {K : Set (CadlagMap I ℝ)} (hK : IsCompact K)
    (F : BoundedContinuousFunction (CadlagMap I ℝ) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y : CadlagMap I ℝ,
      (∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ δ ∧ |x (φ t) - y t| ≤ δ) → |F x - F y| ≤ ε := by
  by_contra h
  push Not at h
  have hstep : ∀ k : ℕ, ∃ (x : CadlagMap I ℝ), x ∈ K ∧ ∃ (y : CadlagMap I ℝ) (φ : I ≃o I),
      (∀ t, dist (φ t) t ≤ 1 / (k + 1 : ℝ) ∧ |x (φ t) - y t| ≤ 1 / (k + 1 : ℝ)) ∧
        ε < |F x - F y| := by
    intro k
    obtain ⟨x, hxK, y, ⟨φ, hφ⟩, hgt⟩ := h (1 / (k + 1 : ℝ)) (by positivity)
    exact ⟨x, hxK, y, φ, hφ, hgt⟩
  choose x hxK y φ hφ hgt using hstep
  obtain ⟨x0, hx0K, u, hu, hxu⟩ := hK.tendsto_subseq hxK
  have hxu_conv : Tendsto (fun k ↦ x (u k)) atTop (𝓝 x0) := hxu
  rw [tendsto_cadlagMap_iff_exists_orderIso] at hxu
  obtain ⟨ψ, hψid, hψx⟩ := hxu
  obtain ⟨hψid_u, hψx_u⟩ :=
    uniform_clock_bounds_of_tendstoLocallyUniformly (x := x ∘ u) hψid hψx
  simp only [Function.comp_apply] at hψx_u
  have hu_top : Tendsto u atTop atTop := hu.tendsto_atTop
  have hcast : Tendsto (fun k : ℕ ↦ ((u k : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop.comp hu_top)
  have hδ : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((u k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  let θ : ℕ → I ≃o I := fun k ↦ (ψ k).trans (φ (u k)).symm
  have hθid : TendstoUniformly (fun k t ↦ θ k t) id atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    filter_upwards [hψid_u (η / 2) (by positivity),
      hδ.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 2))] with k hk1 hk2 t
    have hsymm : dist (ψ k t) (θ k t) ≤ (1 : ℝ) / ((u k : ℝ) + 1) := by
      have hh := (hφ (u k) ((φ (u k)).symm (ψ k t))).1
      rw [OrderIso.apply_symm_apply] at hh
      simpa [θ, OrderIso.trans_apply] using hh
    have htψ : dist t (ψ k t) < η / 2 := by
      rw [dist_comm]
      exact hk1 t
    calc dist t (θ k t)
        ≤ dist t (ψ k t) + dist (ψ k t) (θ k t) := dist_triangle _ _ _
      _ < η / 2 + (1 / ((u k : ℝ) + 1)) := by linarith [htψ, hsymm, hk2]
      _ < η / 2 + η / 2 := by linarith [hk2]
      _ = η := by ring
  have hθy : TendstoUniformly (fun k t ↦ y (u k) (θ k t)) x0 atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    filter_upwards [hψx_u (η / 2) (by positivity),
      hδ.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 2))] with k hk1 hk2 t
    have hclose : dist (x (u k) (ψ k t)) (y (u k) (θ k t)) ≤ (1 : ℝ) / ((u k : ℝ) + 1) := by
      have hh := (hφ (u k) ((φ (u k)).symm (ψ k t))).2
      rw [OrderIso.apply_symm_apply] at hh
      simpa [θ, OrderIso.trans_apply, Real.dist_eq] using hh
    calc dist (x0 t) (y (u k) (θ k t))
        ≤ dist (x0 t) (x (u k) (ψ k t)) + dist (x (u k) (ψ k t)) (y (u k) (θ k t)) :=
          dist_triangle _ _ _
      _ < η / 2 + (1 / ((u k : ℝ) + 1)) := by linarith [hk1 t, hclose]
      _ < η / 2 + η / 2 := by linarith [hk2]
      _ = η := by ring
  have hyu : Tendsto (fun k ↦ y (u k)) atTop (𝓝 x0) :=
    (tendsto_cadlagMap_iff_exists_orderIso).mpr
      ⟨θ, hθid.tendstoLocallyUniformly, hθy.tendstoLocallyUniformly⟩
  have hfx : Tendsto (fun k ↦ F (x (u k))) atTop (𝓝 (F x0)) :=
    (F.continuous.tendsto x0).comp hxu_conv
  have hfy : Tendsto (fun k ↦ F (y (u k))) atTop (𝓝 (F x0)) :=
    (F.continuous.tendsto x0).comp hyu
  have hdiff : Tendsto (fun k ↦ |F (x (u k)) - F (y (u k))|) atTop (𝓝 0) := by
    have hsub := hfx.sub hfy
    simpa [sub_self] using hsub.abs
  obtain ⟨k, hk⟩ := (hdiff.eventually (Iio_mem_nhds hε)).exists
  linarith [hgt (u k), hk]

/-- One direction of the transfer of convergence in distribution when the two sequences are close in
probability for the time-alignment relation. -/
private theorem transfer_direction {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → CadlagMap I ℝ} {Y : ∀ n, Ω n → CadlagMap I ℝ}
    (hx : ∀ n, AEMeasurable (X n) (P n)) (hy : ∀ n, AEMeasurable (Y n) (P n))
    (hc : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {w | ¬ ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ δ ∧ |X n w (φ t) - Y n w t| ≤ δ}) atTop (𝓝 0))
    {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → CadlagMap I ℝ} (h : TendstoInDistribution X atTop Z P P') :
    TendstoInDistribution Y atTop Z P P' := by
  have hX_law : TendstoInLaw X atTop Z P P' :=
    (Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution hx h.aemeasurable_limit).mpr h
  suffices hY_law : TendstoInLaw Y atTop Z P P' by
    exact (Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution hy h.aemeasurable_limit).mp hY_law
  intro F
  let X' : ∀ n, Ω n → CadlagMap I ℝ := fun n ↦ (hx n).mk (X n)
  let Y' : ∀ n, Ω n → CadlagMap I ℝ := fun n ↦ (hy n).mk (Y n)
  have hX'm : ∀ n, Measurable (X' n) := fun n ↦ (hx n).measurable_mk
  have hY'm : ∀ n, Measurable (Y' n) := fun n ↦ (hy n).measurable_mk
  have hX'ae : ∀ n, X' n =ᵐ[P n] X n := fun n ↦ (hx n).ae_eq_mk.symm
  have hY'ae : ∀ n, Y' n =ᵐ[P n] Y n := fun n ↦ (hy n).ae_eq_mk.symm
  let C : ℝ := ‖F‖
  have hC0 : 0 ≤ C := norm_nonneg F
  suffices hdiff : Tendsto (fun n ↦ (∫ ω, F (Y n ω) ∂P n) - (∫ ω, F (X n ω) ∂P n)) atTop (𝓝 0) by
    have hsum := hdiff.add (hX_law F)
    simpa [sub_add_cancel] using hsum
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp_rw [Real.dist_eq, sub_zero]
  have hεf_pos : 0 < ε / 2 := by positivity
  let εf : ℝ := ε / 2
  have hηK_pos : 0 < ε / (16 * (C + 1)) := by positivity
  let ηK : ℝ := ε / (16 * (C + 1))
  have htight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) := of_limit h
  obtain ⟨K, hK, hKle⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight) (ENNReal.ofReal ηK)
      (ENNReal.ofReal_pos.mpr hηK_pos)
  obtain ⟨δ, hδpos, hdelta⟩ := exists_delta_of_isCompact hK F hεf_pos
  let D : (n : ℕ) → Set (Ω n) := fun n ↦
    {w | ¬ ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ δ ∧ |X n w (φ t) - Y n w t| ≤ δ}
  have hD_real : Tendsto (fun n ↦ (P n).real (D n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun n ↦ measure_ne_top (P n) (D n))).mpr (hc δ hδpos)
  let E : (n : ℕ) → Set (Ω n) := fun n ↦ {ω | εf < |F (X' n ω) - F (Y' n ω)|}
  have hE_meas : ∀ n, MeasurableSet (E n) := by
    intro n
    have hm : Measurable fun ω : Ω n ↦ |F (X' n ω) - F (Y' n ω)| :=
      continuous_abs.measurable.comp
        ((F.continuous.measurable.comp (hX'm n)).sub (F.continuous.measurable.comp (hY'm n)))
    exact measurableSet_lt measurable_const hm
  let N : (n : ℕ) → Set (Ω n) := fun n ↦ {ω | X' n ω ≠ X n ω ∨ Y' n ω ≠ Y n ω}
  have hN_null : ∀ n, P n (N n) = 0 := by
    intro n
    have h1 : P n {ω | X' n ω ≠ X n ω} = 0 := aeEq_iff.mp (hX'ae n)
    have h2 : P n {ω | Y' n ω ≠ Y n ω} = 0 := aeEq_iff.mp (hY'ae n)
    have hsub : N n = {ω | X' n ω ≠ X n ω} ∪ {ω | Y' n ω ≠ Y n ω} := rfl
    rw [hsub]
    exact measure_union_null h1 h2
  let B : (n : ℕ) → Set (Ω n) := fun n ↦ {ω | X' n ω ∉ K}
  have hB_le : ∀ n, (P n).real (B n) ≤ ηK := by
    intro n
    have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
    have hB_eq : P n (B n) = (P n).map (X' n) Kᶜ := by
      rw [Measure.map_apply (hX'm n) hKmeas.compl]
      rfl
    have hmap' : (P n).map (X' n) = (P n).map (X n) := Measure.map_congr (hX'ae n)
    have hB_enn : P n (B n) ≤ ENNReal.ofReal ηK := by
      rw [hB_eq, hmap']
      exact hKle ((P n).map (X n)) ⟨n, rfl⟩
    calc (P n).real (B n) = (P n (B n)).toReal := rfl
      _ ≤ (ENNReal.ofReal ηK).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_enn
      _ = ηK := ENNReal.toReal_ofReal hηK_pos.le
  have hE_subset : ∀ n, E n ⊆ (D n ∪ B n) ∪ N n := by
    intro n ω hω
    by_contra hmem
    have hD : ω ∉ D n := fun h ↦ hmem (Or.inl (Or.inl h))
    have hB : ω ∉ B n := fun h ↦ hmem (Or.inl (Or.inr h))
    have hN : ω ∉ N n := fun h ↦ hmem (Or.inr h)
    obtain ⟨φ, hφ⟩ := not_not.mp hD
    simp only [N, Set.mem_ofPred_eq, not_or, ne_eq, not_not] at hN
    obtain ⟨hXeq, hYeq⟩ := hN
    have hxK : X n ω ∈ K := by
      have : X' n ω ∈ K := not_not.mp hB
      rwa [hXeq] at this
    have hdiff : |F (X n ω) - F (Y n ω)| ≤ εf :=
      hdelta (X n ω) hxK (Y n ω) ⟨φ, hφ⟩
    have hdiff' : |F (X' n ω) - F (Y' n ω)| ≤ εf := by simpa [hXeq, hYeq] using hdiff
    have hω' : εf < |F (X' n ω) - F (Y' n ω)| := hω
    linarith [hω', hdiff']
  have hE_real_le : ∀ n, (P n).real (E n) ≤ (P n).real (D n) + (P n).real (B n) := by
    intro n
    have h_enn : P n (E n) ≤ P n (D n) + P n (B n) := by
      calc P n (E n) ≤ P n ((D n ∪ B n) ∪ N n) := measure_mono (hE_subset n)
        _ ≤ P n (D n ∪ B n) + P n (N n) := measure_union_le _ _
        _ = P n (D n ∪ B n) := by rw [hN_null n]; exact add_zero _
        _ ≤ P n (D n) + P n (B n) := measure_union_le _ _
    have hDfin : P n (D n) ≠ ∞ := measure_ne_top (P n) (D n)
    have hBfin : P n (B n) ≠ ∞ := measure_ne_top (P n) (B n)
    have hsumfin : P n (D n) + P n (B n) ≠ ∞ := by simp [hDfin, hBfin]
    calc (P n).real (E n) = (P n (E n)).toReal := rfl
      _ ≤ (P n (D n) + P n (B n)).toReal := ENNReal.toReal_mono hsumfin h_enn
      _ = (P n (D n)).toReal + (P n (B n)).toReal := ENNReal.toReal_add hDfin hBfin
      _ = (P n).real (D n) + (P n).real (B n) := rfl
  have h_point_bound : ∀ n, |(∫ ω, F (Y n ω) ∂P n) - (∫ ω, F (X n ω) ∂P n)|
      ≤ εf + 2 * C * (P n).real (E n) := by
    intro n
    have hFY_int : Integrable (fun ω ↦ F (Y n ω)) (P n) :=
      Integrable.of_bound
        ((F.continuous.measurable.comp_aemeasurable (hy n)).aestronglyMeasurable) C
        (Eventually.of_forall fun ω ↦ F.norm_coe_le_norm (Y n ω))
    have hFX_int : Integrable (fun ω ↦ F (X n ω)) (P n) :=
      Integrable.of_bound
        ((F.continuous.measurable.comp_aemeasurable (hx n)).aestronglyMeasurable) C
        (Eventually.of_forall fun ω ↦ F.norm_coe_le_norm (X n ω))
    have h_sub_eq : ∫ ω, (F (Y n ω) - F (X n ω)) ∂P n =
        (∫ ω, F (Y n ω) ∂P n) - (∫ ω, F (X n ω) ∂P n) :=
      integral_sub hFY_int hFX_int
    have h_ind_int : Integrable (fun ω ↦ (E n).indicator (fun _ : Ω n ↦ (1 : ℝ)) ω) (P n) :=
      (integrable_const (1 : ℝ)).indicator (hE_meas n)
    have h_g_int : Integrable
        (fun ω ↦ εf + (2 * C) * (E n).indicator (fun _ : Ω n ↦ (1 : ℝ)) ω) (P n) :=
      (integrable_const εf).add (h_ind_int.const_mul (2 * C))
    have h_ae : ∀ᵐ ω ∂P n,
        ‖F (Y n ω) - F (X n ω)‖ ≤ εf + (2 * C) * (E n).indicator (fun _ : Ω n ↦ (1 : ℝ)) ω := by
      filter_upwards [(hx n).ae_eq_mk, (hy n).ae_eq_mk] with ω hXh hYh
      by_cases hω : ω ∈ E n
      · have hC2 : ‖F (Y' n ω) - F (X' n ω)‖ ≤ 2 * C := by
          calc ‖F (Y' n ω) - F (X' n ω)‖
              ≤ ‖F (Y' n ω)‖ + ‖F (X' n ω)‖ := norm_sub_le _ _
            _ ≤ C + C := add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _)
            _ = 2 * C := by ring
        rw [Set.indicator_of_mem hω, mul_one]
        have : ‖F (Y n ω) - F (X n ω)‖ = ‖F (Y' n ω) - F (X' n ω)‖ := by
          rw [hYh, hXh]
        rw [this]
        have hεf0 : 0 ≤ εf := hεf_pos.le
        linarith [hC2, hεf0]
      · have hnot' : ¬ (εf < |F (X' n ω) - F (Y' n ω)|) := by simpa [E] using hω
        have hnot : |F (X' n ω) - F (Y' n ω)| ≤ εf := not_lt.mp hnot' 
        rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
        have : ‖F (Y n ω) - F (X n ω)‖ = |F (X' n ω) - F (Y' n ω)| := by
          rw [hYh, hXh, Real.norm_eq_abs, abs_sub_comm]
        rw [this]
        exact hnot
    have h_norm := norm_integral_le_of_norm_le h_g_int h_ae
    have h_left : ‖∫ ω, F (Y n ω) - F (X n ω) ∂P n‖ =
        |(∫ ω, F (Y n ω) ∂P n) - (∫ ω, F (X n ω) ∂P n)| := by
      rw [h_sub_eq, Real.norm_eq_abs]
    have h_g_val : ∫ ω, (εf + (2 * C) * (E n).indicator (fun _ : Ω n ↦ (1 : ℝ)) ω) ∂P n =
        εf + 2 * C * (P n).real (E n) := by
      rw [integral_add (integrable_const εf) (h_ind_int.const_mul (2 * C))]
      rw [integral_const_mul, integral_const, integral_indicator_const (1 : ℝ) (hE_meas n)]
      simp [Measure.real, smul_eq_mul]
    rw [h_left, h_g_val] at h_norm
    exact h_norm
  have h4 : 4 * C * ηK ≤ ε / 4 := by
    have hC1 : 0 < C + 1 := by linarith
    have h3 : C / (C + 1) ≤ 1 := (div_le_one hC1).mpr (by linarith)
    have hηK_def : ηK = ε / (16 * (C + 1)) := rfl
    rw [hηK_def]
    have : 4 * C * (ε / (16 * (C + 1))) = (C / (C + 1)) * (ε / 4) := by
      field_simp
      ring
    rw [this]
    nlinarith [h3, hε]
  filter_upwards [hD_real.eventually (Iio_mem_nhds hηK_pos)] with n hDn
  have hsum_lt : (P n).real (D n) + (P n).real (B n) < 2 * ηK := by
    have := hB_le n
    linarith
  calc |(∫ ω, F (Y n ω) ∂P n) - (∫ ω, F (X n ω) ∂P n)|
      ≤ εf + 2 * C * (P n).real (E n) := h_point_bound n
    _ ≤ εf + 2 * C * ((P n).real (D n) + (P n).real (B n)) := by
        gcongr
        exact hE_real_le n
    _ ≤ εf + 2 * C * (2 * ηK) := by
        nlinarith [hsum_lt.le, hC0]
    _ = ε / 2 + 4 * C * ηK := by
        dsimp [εf]
        ring
    _ ≤ ε / 2 + ε / 4 := by linarith [h4]
    _ < ε := by linarith [hε]

/-- If `u (φ n) = k` for all `n`, then the variables `Y (u (φ n))`, on the varying probability
spaces `P (u (φ n))`, converge in distribution to the identity on the law of `Y k`. -/
private lemma tendstoInDistribution_of_eq_index {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {Y : ∀ n, Ω n → S} {u φ : ℕ → ℕ} {k : ℕ}
    (hφ : ∀ n, u (φ n) = k) (hY : AEMeasurable (Y k) (P k)) :
    TendstoInDistribution (fun n ↦ Y (u (φ n))) atTop id (fun n ↦ P (u (φ n))) ((P k).map (Y k)) := by
  refine
    { forall_aemeasurable := fun n ↦ by rw [hφ n]; exact hY
      aemeasurable_limit := aemeasurable_id
      tendsto := ?_ }
  have h_eq : (fun n ↦ (⟨(P (u (φ n))).map (Y (u (φ n))), inferInstance⟩ : ProbabilityMeasure S)) =
      fun _ ↦ (⟨((P k).map (Y k)).map id, inferInstance⟩ : ProbabilityMeasure S) := by
    funext n
    rw [hφ n]
    congr 1
    exact Measure.map_id.symm
  rw [h_eq]
  exact tendsto_const_nhds

section Transfer

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {X : ∀ n, Ω n → CadlagMap I ℝ} {Y : ∀ n, Ω n → CadlagMap I ℝ}
  (hx : ∀ n, AEMeasurable (X n) (P n)) (hy : ∀ n, AEMeasurable (Y n) (P n))
  (hc : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {w | ¬ ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ δ ∧ |X n w (φ t) - Y n w t| ≤ δ}) atTop (𝓝 0))

include hx hy hc in
/-- Transfer of convergence in distribution between two sequences of càdlàg paths that are close in
probability for the time-alignment relation. -/
theorem transfer {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → CadlagMap I ℝ} :
    TendstoInDistribution X atTop Z P P' ↔ TendstoInDistribution Y atTop Z P P' := by
  constructor
  · exact transfer_direction hx hy hc
  · exact transfer_direction hy hx (hc_swap hc)

end Transfer

/-- One direction of the transfer of tightness when the two sequences are close in probability for
the time-alignment relation. -/
private theorem tight_direction {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → CadlagMap I ℝ} {Y : ∀ n, Ω n → CadlagMap I ℝ}
    (hx : ∀ n, AEMeasurable (X n) (P n)) (hy : ∀ n, AEMeasurable (Y n) (P n))
    (hc : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {w | ¬ ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ δ ∧ |X n w (φ t) - Y n w t| ≤ δ}) atTop (𝓝 0))
    (htight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n))) :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (Y n)) := by
  rw [Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_iff_isRelativelyCompactInDistribution hy]
  rw [Kallenberg.Internal.FunctionalConvergence.isTightMeasureSet_iff_isRelativelyCompactInDistribution hx] at htight
  intro u
  by_cases hfiber : ∃ k : ℕ, Set.Infinite {n : ℕ | u n = k}
  · obtain ⟨k, hk⟩ := hfiber
    have hP : ∀ N : ℕ, ∃ n > N, u n = k := by
      intro N
      obtain ⟨b, hb, hNb⟩ := hk.exists_gt N
      exact ⟨b, hNb, hb⟩
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := Nat.exists_strictMono_subsequence hP
    exact ⟨φ, hφ_mono, (P k).map (Y k), inferInstance,
      tendstoInDistribution_of_eq_index hφ_eq (hy k)⟩
  · have hfin_fiber : ∀ k : ℕ, {n : ℕ | u n = k}.Finite := by
      intro k
      by_contra h
      exact hfiber ⟨k, h⟩
    have hu_top : Tendsto u atTop atTop :=
      Nat.cofinite_eq_atTop ▸ Filter.Tendsto.cofinite_of_finite_preimage_singleton
        (fun k ↦ by
          have h : u ⁻¹' {k} = {n : ℕ | u n = k} := by
            ext n
            simp
          rw [h]
          exact hfin_fiber k)
    obtain ⟨φ, hφ_mono, ν, hν_prob, hconvX⟩ := htight u
    let : IsProbabilityMeasure ν := hν_prob
    have hv_top : Tendsto (fun n ↦ u (φ n)) atTop atTop :=
      hu_top.comp hφ_mono.tendsto_atTop
    have hc' : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P (u (φ n)) {w | ¬ ∃ ψ : I ≃o I, ∀ t, dist (ψ t) t ≤ δ ∧ |X (u (φ n)) w (ψ t) - Y (u (φ n)) w t| ≤ δ}) atTop (𝓝 0) := by
      intro δ hδ
      exact (hc δ hδ).comp hv_top
    have htr := transfer (Ω := fun n ↦ Ω (u (φ n))) (P := fun n ↦ P (u (φ n)))
      (X := fun n ↦ X (u (φ n))) (Y := fun n ↦ Y (u (φ n)))
      (hx := fun n ↦ hx (u (φ n))) (hy := fun n ↦ hy (u (φ n))) (hc := hc')
      (Ω' := CadlagMap I ℝ) (P' := ν) (Z := id)
    exact ⟨φ, hφ_mono, ν, hν_prob, htr.mp hconvX⟩

section Tight

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {X : ∀ n, Ω n → CadlagMap I ℝ} {Y : ∀ n, Ω n → CadlagMap I ℝ}
  (hx : ∀ n, AEMeasurable (X n) (P n)) (hy : ∀ n, AEMeasurable (Y n) (P n))
  (hc : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {w | ¬ ∃ φ : I ≃o I, ∀ t, dist (φ t) t ≤ δ ∧ |X n w (φ t) - Y n w t| ≤ δ}) atTop (𝓝 0))

include hx hy hc in
/-- Tightness of the laws of a sequence of càdlàg paths is invariant under convergence in
probability for the time-alignment relation. -/
theorem tight :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) ↔
      IsTightMeasureSet (Set.range fun n ↦ (P n).map (Y n)) := by
  constructor
  · exact tight_direction hx hy hc
  · exact tight_direction hy hx (hc_swap hc)

end Tight

end Kallenberg.Internal.Exchangeability.SamplingTightness
