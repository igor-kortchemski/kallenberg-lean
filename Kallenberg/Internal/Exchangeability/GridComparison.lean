/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.ExchangeableLimits
public import Kallenberg.Internal.Exchangeability.SparreAndersenIdentity
-- `import all` for the private `aemeasurable_fin_family_of_isExchangeable`
import all Kallenberg.Internal.Exchangeability.SparreAndersenIdentity
-- `import all` for the private `identDistrib_self_comp_measurePreserving`
import all Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
-- `import all` for the private `uniform_clock_bounds_of_tendstoLocallyUniformly`
import all Kallenberg.Internal.Exchangeability.SamplingTightness
import Kallenberg.Internal.Exchangeability.UniformRows
import Kallenberg.Internal.Exchangeability.JointLimit
import Kallenberg.FunctionalConvergence.SkorohodSpace
import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
import Kallenberg.Internal.VagueConvergence.WeakVagueTopology

/-! # Auxiliary results: Vanishing row error and necessity

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.SamplingLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-- The first grid time `1 / m n` as a point of `[0, 1]`, with value `0` when `m n = 0`. -/
private noncomputable def gridInvTime (m : ℕ → ℕ) (n : ℕ) : I :=
  ⟨(m n : ℝ)⁻¹, by positivity, by
    by_cases h : m n = 0
    · simp [h]
    · have h1 : (1 : ℝ) ≤ m n := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      exact inv_le_one_of_one_le₀ h1⟩

private lemma gridInvTime_coe (m : ℕ → ℕ) (n : ℕ) : (gridInvTime m n : ℝ) = (m n : ℝ)⁻¹ := rfl

/-- On a compact set of càdlàg paths, the displacement from time `0` to the first grid time tends to
`0` uniformly. -/
private lemma exists_eventually_uniform_gridInvTime {K : Set (CadlagMap I ℝ)} (hK : IsCompact K)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, |x (gridInvTime m n) - x 0| ≤ δ := by
  by_contra h
  push Not at h
  choose u hu x hxK hviol using h
  obtain ⟨x0, hx0K, φ, hφ, hconv⟩ := hK.tendsto_subseq hxK
  rw [tendsto_cadlagMap_iff_exists_orderIso] at hconv
  obtain ⟨ψ, hψid, hψx⟩ := hconv
  obtain ⟨hψid_u, hψx_u⟩ := SamplingTightness.uniform_clock_bounds_of_tendstoLocallyUniformly
    (x := fun k ↦ x (φ k)) hψid hψx
  have hu_top : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  have huφ_top : Tendsto (fun k ↦ u (φ k)) atTop atTop := hu_top.comp hφ.tendsto_atTop
  have ht : Tendsto (fun k ↦ (gridInvTime m (u (φ k)) : ℝ)) atTop (𝓝 0) := by
    simpa [gridInvTime_coe, Function.comp_def] using
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm).comp huφ_top
  have hs_t : Tendsto (fun k ↦ (ψ k).symm (gridInvTime m (u (φ k)))) atTop (𝓝 (0 : I)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hψid_u (η / 2) (by positivity),
      (Metric.tendsto_nhds.mp ht) (η / 2) (by positivity)] with k hk htk
    have h1 : dist ((ψ k).symm (gridInvTime m (u (φ k)))) ((gridInvTime m (u (φ k)))) < η / 2 := by
      have := hk ((ψ k).symm (gridInvTime m (u (φ k))))
      rw [OrderIso.apply_symm_apply] at this
      rwa [dist_comm]
    have h2 : dist (gridInvTime m (u (φ k))) (0 : I) < η / 2 := by
      simpa [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (gridInvTime m (u (φ k))).2.1] using htk
    calc dist ((ψ k).symm (gridInvTime m (u (φ k)))) (0 : I)
        ≤ dist ((ψ k).symm (gridInvTime m (u (φ k)))) (gridInvTime m (u (φ k))) +
            dist (gridInvTime m (u (φ k))) (0 : I) := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := by ring
  have hright : Tendsto (fun t : I ↦ x0 t) (𝓝[>] (0 : I)) (𝓝 (x0 0)) :=
    (x0.isCadlag).isRightContinuous 0
  obtain ⟨δ₀, hδ₀, hrightδ⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hright) (δ / 4) (by linarith)
  have hη1 : ∀ᶠ k in atTop, ∀ t : I, dist (ψ k t) t < δ / 8 := hψid_u _ (by linarith)
  have hη2 : ∀ᶠ k in atTop, ∀ t : I, dist (x0 t) (x (φ k) (ψ k t)) < δ / 4 := hψx_u _ (by linarith)
  have htk_dist : ∀ᶠ k in atTop, dist ((gridInvTime m (u (φ k)) : ℝ)) 0 < δ / 8 :=
    (Metric.tendsto_nhds.mp ht) (δ / 8) (by linarith)
  have htk : ∀ᶠ k in atTop, (gridInvTime m (u (φ k)) : ℝ) < δ / 8 := by
    filter_upwards [htk_dist] with k hk
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg (gridInvTime m (u (φ k))).2.1] using hk
  have hsk : ∀ᶠ k in atTop, dist ((ψ k).symm (gridInvTime m (u (φ k)))) (0 : I) < δ₀ :=
    (Metric.tendsto_nhds.mp hs_t) δ₀ hδ₀
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (hη1.and (hη2.and (htk.and hsk))).exists
  let t : I := gridInvTime m (u (φ k))
  let s : I := (ψ k).symm t
  let y : CadlagMap I ℝ := x (φ k)
  have hψs : (ψ k) s = t := (ψ k).apply_symm_apply t
  have hfirst : |y t - x0 s| < δ / 4 := by
    have := hk2 s
    rw [hψs] at this
    simpa [y, Real.dist_eq, abs_sub_comm] using this
  have hthird : |x0 0 - y 0| < δ / 4 := by
    have h0 : (ψ k) (0 : I) = 0 := (ψ k).map_bot
    have := hk2 0
    rw [h0] at this
    simpa [Real.dist_eq] using this
  have hsecond : |x0 s - x0 0| < δ / 4 := by
    by_cases hs0 : (s : ℝ) = 0
    · have hs_eq : s = 0 := Subtype.ext hs0
      rw [hs_eq, sub_self, abs_zero]
      linarith
    · have hsp : (0 : I) < s := lt_of_le_of_ne s.2.1
        (fun h ↦ hs0 (congrArg (fun x : I ↦ (x : ℝ)) h.symm))
      have hdist : dist s (0 : I) < δ₀ := by
        simpa [Real.dist_eq, sub_zero, abs_of_nonneg s.2.1] using hk4
      have := hrightδ hsp hdist
      simpa [Real.dist_eq] using this
  have hbound : |y t - y 0| < δ := by
    calc |y t - y 0|
        = |(y t - x0 s) + (x0 s - y 0)| := by
          congr 1
          ring
      _ ≤ |y t - x0 s| + |x0 s - y 0| := abs_add_le _ _
      _ ≤ |y t - x0 s| + (|x0 s - x0 0| + |x0 0 - y 0|) := by
          gcongr
          exact abs_sub_le _ _ _
      _ < δ := by linarith
  have hviolk : δ < |y t - y 0| := hviol (φ k)
  linarith

private lemma gridPartialSum_zero {m : ℕ} (x : Fin m → ℝ) : gridPartialSum x (0 : I) = 0 := by
  unfold gridPartialSum
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h : ¬ ((j : ℕ) : ℝ) + 1 ≤ (m : ℝ) * ((0 : I) : ℝ) := by
    simp only [Set.Icc.coe_zero, mul_zero]
    have := Nat.cast_nonneg (α := ℝ) (j : ℕ)
    linarith
  rw [ite_eq_right h]

private lemma gridPartialSum_gridInvTime {m : ℕ → ℕ} {n : ℕ} (hm : 0 < m n) (x : Fin (m n) → ℝ) :
    gridPartialSum x (gridInvTime m n) = x ⟨0, hm⟩ := by
  unfold gridPartialSum
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin (m n))]
  · have hval : (((⟨0, hm⟩ : Fin (m n)) : ℕ) : ℝ) + 1 ≤ (m n : ℝ) * (gridInvTime m n : ℝ) := by
      have hmposR : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm
      simp [gridInvTime_coe, mul_inv_cancel₀ hmposR.ne']
    rw [ite_eq_left hval]
  · intro b _ hb
    have hbne : b.val ≠ 0 := by
      intro h0
      exact hb (Fin.ext (by simpa using h0))
    have hbge : 1 ≤ b.val := Nat.one_le_iff_ne_zero.2 hbne
    have hnot : ¬ ((b : ℕ) : ℝ) + 1 ≤ (m n : ℝ) * (gridInvTime m n : ℝ) := by
      rw [gridInvTime_coe]
      have hmposR : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm
      rw [mul_inv_cancel₀ hmposR.ne']
      have hbgeR : (1 : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hbge
      linarith
    rw [ite_eq_right hnot]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma aemeasurable_cadlagMap_of_ae_gridPartialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ξ : Fin m → Ω → ℝ} {X : Ω → CadlagMap I ℝ} (hξ : IsExchangeable ξ P)
    (hX : ∀ᵐ ω ∂P, ∀ t, X ω t = gridPartialSum (fun j ↦ ξ j ω) t) :
    AEMeasurable X P := by
  rw [Kallenberg.Internal.FunctionalConvergence.aemeasurable_cadlagMap_iff]
  intro t
  obtain ⟨F, hFm, hF⟩ := (exists_measurable_cadlagMap_eq_gridPartialSum m).1
  have hvec : AEMeasurable (fun ω ↦ fun j ↦ ξ j ω) P :=
    aemeasurable_fin_family_of_isExchangeable hξ
  have hFvec : AEMeasurable (fun ω ↦ F (fun j ↦ ξ j ω)) P := hFm.comp_aemeasurable hvec
  have heval : Measurable (fun z : CadlagMap I ℝ ↦ z t) :=
    (measurable_pi_apply t).comp (comap_measurable _)
  have hgrid : AEMeasurable (fun ω ↦ gridPartialSum (fun j ↦ ξ j ω) t) P := by
    have hcomp : AEMeasurable (fun ω ↦ (fun z : CadlagMap I ℝ ↦ z t) (F (fun j ↦ ξ j ω))) P :=
      heval.comp_aemeasurable hFvec
    refine hcomp.congr ?_
    filter_upwards with ω
    exact hF _ t
  refine hgrid.congr ?_
  filter_upwards [hX] with ω hω
  exact (hω t).symm

private lemma isExchangeable_coord_measure_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ξ : Fin m → Ω → ℝ} (hξ : IsExchangeable ξ P) {i j : Fin m}
    {s : Set ℝ} (hs : MeasurableSet s) :
    P {ω | ξ i ω ∈ s} = P {ω | ξ j ω ∈ s} := by
  have h := hξ (Equiv.swap i j) ⟨Equiv.swap i j, rfl⟩ (Equiv.refl _) ⟨Equiv.refl _, rfl⟩
  have hcoord : IdentDistrib (fun ω ↦ ξ i ω) (fun ω ↦ ξ j ω) P P := by
    have hc := h.comp (measurable_pi_apply j)
    simpa [Function.comp_def, Equiv.swap_apply_right] using hc
  exact hcoord.measure_mem_eq hs

/-- The coordinates of an exchangeable family all exceed `ε` in absolute value with the same
probability. -/
private lemma measure_lt_abs_coord_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ξ : Fin m → Ω → ℝ} (hξ : IsExchangeable ξ P) {ε : ℝ} (i j : Fin m) :
    P {ω | ε < |ξ i ω|} = P {ω | ε < |ξ j ω|} :=
  isExchangeable_coord_measure_eq hξ (measurableSet_lt measurable_const continuous_abs.measurable)

/-- For an exchangeable family, the largest of the probabilities `P (ε < |ξ j|)` is that of any
coordinate. -/
private lemma iSup_measure_lt_abs_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ξ : Fin m → Ω → ℝ} (hξ : IsExchangeable ξ P) {ε : ℝ} (j₀ : Fin m) :
    (⨆ j : Fin m, P {ω | ε < |ξ j ω|}) = P {ω | ε < |ξ j₀ ω|} := by
  apply le_antisymm
  · exact iSup_le fun j ↦ (measure_lt_abs_coord_eq hξ j j₀).le
  · exact le_iSup (fun j : Fin m ↦ P {ω | ε < |ξ j ω|}) j₀

private lemma small_of_tight_paths {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → CadlagMap I ℝ} {m : ℕ → ℕ} {ξ : ∀ n, Fin (m n) → Ω n → ℝ}
    (hξ : ∀ n, IsExchangeable (ξ n) (P n)) (hm : Tendsto m atTop atTop)
    (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = gridPartialSum (fun j ↦ ξ n j ω) t)
    (ht : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n))) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ⨆ j : Fin (m n), P n {w | ε < |ξ n j w|}) atTop (𝓝 0) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨K, hK, hKle⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht (η / 2) (ENNReal.half_pos hη.ne')
  obtain ⟨N, hN⟩ := exists_eventually_uniform_gridInvTime hK hm hε
  filter_upwards [eventually_ge_atTop N, hm.eventually_gt_atTop 0] with n hn hmnpos
  let j₀ : Fin (m n) := ⟨0, hmnpos⟩
  have hXaem : AEMeasurable (X n) (P n) :=
    aemeasurable_cadlagMap_of_ae_gridPartialSum (hξ n) (hX n)
  have hKmeas : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  have hbad : P n {w | ε < |ξ n j₀ w|} ≤ η / 2 := by
    let bad : Set (Ω n) := {w | X n w ∉ K} ∪ {w | ¬ ∀ t, X n w t = gridPartialSum (fun j ↦ ξ n j w) t}
    have hsub : {w | ε < |ξ n j₀ w|} ⊆ bad := by
      intro w hw
      by_contra hwb
      simp only [bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hwb
      obtain ⟨hwK, hweq⟩ := hwb
      have hdisp := hN n hn (X n w) hwK
      have h1 : gridPartialSum (fun j ↦ ξ n j w) (gridInvTime m n) = ξ n j₀ w :=
        gridPartialSum_gridInvTime hmnpos (fun j ↦ ξ n j w)
      have h0 : gridPartialSum (fun j ↦ ξ n j w) (0 : I) = 0 :=
        gridPartialSum_zero (fun j ↦ ξ n j w)
      have hval : X n w (gridInvTime m n) - X n w 0 = ξ n j₀ w := by
        rw [hweq (gridInvTime m n), hweq (0 : I), h1, h0, sub_zero]
      have : |ξ n j₀ w| ≤ ε := by
        simpa [hval] using hdisp
      exact not_lt_of_ge this hw
    calc P n {w | ε < |ξ n j₀ w|}
        ≤ P n bad := measure_mono hsub
      _ ≤ P n {w | X n w ∉ K} + P n {w | ¬ ∀ t, X n w t = gridPartialSum (fun j ↦ ξ n j w) t} :=
          measure_union_le _ _
      _ = P n {w | X n w ∉ K} := by
          have hzero : P n {w | ¬ ∀ t, X n w t = gridPartialSum (fun j ↦ ξ n j w) t} = 0 :=
            ae_iff.1 (hX n)
          rw [hzero, add_zero]
      _ = (P n).map (X n) Kᶜ := by
          rw [Measure.map_apply_of_aemeasurable hXaem hKmeas]
          rfl
      _ ≤ η / 2 := hKle ((P n).map (X n)) (Set.mem_range_self n)
  rw [iSup_measure_lt_abs_eq (hξ n) j₀]
  exact hbad.trans ENNReal.half_le_self

private lemma small_of_tight_squareSums {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ} {ξ : ∀ n, Fin (m n) → Ω n → ℝ}
    (hξ : ∀ n, IsExchangeable (ξ n) (P n)) (hm : Tendsto m atTop atTop)
    (ht : IsTightMeasureSet (Set.range fun n ↦ (P n).map (fun w ↦ ∑ j, (ξ n j w) ^ 2))) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ⨆ j : Fin (m n), P n {w | ε < |ξ n j w|}) atTop (𝓝 0) := by
  classical
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨K, hK, hKle⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht (η / 2) (ENNReal.half_pos hη.ne')
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let Rpos : ℝ := max R 0 + 1
  have hRpos : 0 < Rpos := by
    have := le_max_right R 0
    linarith
  have hKRpos : K ⊆ Metric.closedBall (0 : ℝ) Rpos :=
    hKR.trans (Metric.closedBall_subset_closedBall (by
      have := le_max_left R 0
      linarith))
  let C : ℝ≥0∞ := ENNReal.ofReal (Rpos / ε ^ 2)
  have hCsmall : ∀ᶠ n : ℕ in atTop, C / (m n : ℝ≥0∞) < η / 2 := by
    have hdiv : Tendsto (fun n : ℕ ↦ C / (m n : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa [C] using ENNReal.Tendsto.const_div
        (ENNReal.tendsto_nat_nhds_top.comp hm) (Or.inr ENNReal.ofReal_ne_top)
    exact hdiv.eventually (gt_mem_nhds (ENNReal.half_pos hη.ne'))
  filter_upwards [hm.eventually_gt_atTop 0, hCsmall] with n hmnpos hCsmall_n
  let j₀ : Fin (m n) := ⟨0, hmnpos⟩
  have hξm : AEMeasurable (fun ω j ↦ ξ n j ω) (P n) :=
    aemeasurable_fin_family_of_isExchangeable (hξ n)
  let x : Ω n → Fin (m n) → ℝ := hξm.mk
  have hxm : Measurable x := hξm.measurable_mk
  have hxξ : (fun ω j ↦ ξ n j ω) =ᵐ[P n] x := hξm.ae_eq_mk
  let B : Fin (m n) → Set (Ω n) := fun j ↦ {ω | ε < |x ω j|}
  have hBmeas : ∀ j, MeasurableSet (B j) := fun j ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp ((measurable_pi_apply j).comp hxm))
  let S : Ω n → ℝ≥0∞ := fun ω ↦
    ∑ j : Fin (m n), (B j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
  have hSmeas : Measurable S := by
    refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
    exact measurable_const.indicator (hBmeas j)
  let g : Ω n → ℝ := fun ω ↦ ∑ j : Fin (m n), (x ω j) ^ 2
  have hgm : Measurable g := by
    refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
    exact ((measurable_pi_apply j).comp hxm).pow_const 2
  let E : Set (Ω n) := g ⁻¹' Metric.closedBall (0 : ℝ) Rpos
  have hEmeas : MeasurableSet E :=
    Metric.isClosed_closedBall.measurableSet.preimage hgm
  have hEc_le : P n Eᶜ ≤ η / 2 := by
    have hmap_eq : (P n).map g = (P n).map (fun ω ↦ ∑ j : Fin (m n), (ξ n j ω) ^ 2) := by
      refine Measure.map_congr ?_
      filter_upwards [hxξ] with ω hω
      have hs : (∑ j : Fin (m n), (x ω j) ^ 2) =
          ∑ j : Fin (m n), (ξ n j ω) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [congrFun hω j]
      exact hs
    have hEcomp : P n Eᶜ = (P n).map g (Metric.closedBall (0 : ℝ) Rpos)ᶜ := by
      rw [Measure.map_apply_of_aemeasurable hgm.aemeasurable Metric.isClosed_closedBall.measurableSet.compl]
      rfl
    have hsub : (Metric.closedBall (0 : ℝ) Rpos)ᶜ ⊆ Kᶜ := by
      intro y hy hKmem
      exact hy (hKRpos hKmem)
    calc P n Eᶜ
        = (P n).map g (Metric.closedBall (0 : ℝ) Rpos)ᶜ := hEcomp
      _ ≤ (P n).map g Kᶜ := measure_mono hsub
      _ = (P n).map (fun ω ↦ ∑ j : Fin (m n), (ξ n j ω) ^ 2) Kᶜ := by rw [hmap_eq]
      _ ≤ η / 2 := hKle _ (Set.mem_range_self n)
  have hint_eq : ∫⁻ ω, S ω ∂P n = (m n : ℝ≥0∞) * P n {ω | ε < |ξ n j₀ ω|} := by
    have hterm (j : Fin (m n)) :
        ∫⁻ ω, (B j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P n =
          P n {ω | ε < |ξ n j₀ ω|} := by
      rw [show (fun _ : Ω n ↦ (1 : ℝ≥0∞)) = 1 by rfl]
      rw [lintegral_indicator_one (hBmeas j)]
      have hBξ : P n (B j) = P n {ω | ε < |ξ n j ω|} := by
        refine measure_congr (eventuallyEqSet_iff.2 ?_)
        filter_upwards [hxξ] with ω hω
        have := congrFun hω j
        simp [B, this]
      rw [hBξ, measure_lt_abs_coord_eq (hξ n) j j₀]
    calc ∫⁻ ω, S ω ∂P n
        = ∫⁻ ω, ∑ j : Fin (m n), (B j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P n := rfl
      _ = ∑ j : Fin (m n), ∫⁻ ω, (B j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P n := by
          rw [lintegral_finsetSum]
          intro j _
          exact measurable_const.indicator (hBmeas j)
      _ = ∑ j : Fin (m n), P n {ω | ε < |ξ n j₀ ω|} := by
          refine Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = (m n : ℝ≥0∞) * P n {ω | ε < |ξ n j₀ ω|} := by simp
  have hS_le (ω : Ω n) : S ω ≤ C + (m n : ℝ≥0∞) * Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    by_cases hω : ω ∈ E
    · have hωc : ω ∉ Eᶜ := by simpa using hω
      rw [Set.indicator_of_notMem hωc, mul_zero, add_zero]
      let F : Finset (Fin (m n)) := Finset.univ.filter (fun j ↦ ω ∈ B j)
      have hScard : S ω = (F.card : ℝ≥0∞) := by
        dsimp [S, F]
        simp only [Set.indicator]
        exact Finset.sum_boole _ Finset.univ
      rw [hScard]
      have hEsum : (∑ j : Fin (m n), (x ω j) ^ 2) ≤ Rpos := by
        have hdist := Metric.mem_closedBall.mp hω
        calc (∑ j : Fin (m n), (x ω j) ^ 2)
            ≤ |∑ j : Fin (m n), (x ω j) ^ 2| := le_abs_self _
          _ = dist (∑ j : Fin (m n), (x ω j) ^ 2) (0 : ℝ) := by
              rw [Real.dist_eq, sub_zero]
          _ ≤ Rpos := hdist
      have hsum_bound : (∑ j : Fin (m n), if ω ∈ B j then (1 : ℝ) else 0) * ε ^ 2 ≤
          ∑ j : Fin (m n), (x ω j) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : ω ∈ B j
        · simp only [hj, ite_true, one_mul]
          have hxlt : ε < |x ω j| := hj
          have hsq : ε ^ 2 ≤ |x ω j| ^ 2 := pow_le_pow_left₀ hε.le hxlt.le 2
          simpa [sq_abs] using hsq
        · simp only [hj, ite_false, zero_mul]
          positivity
      have hcard_eq : ((F.card : ℕ) : ℝ) =
          ∑ j : Fin (m n), if ω ∈ B j then (1 : ℝ) else 0 := by
        dsimp [F]
        simp
      have hcard_le : ((F.card : ℕ) : ℝ) ≤ Rpos / ε ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hε)]
        rw [hcard_eq]
        exact hsum_bound.trans hEsum
      calc (F.card : ℝ≥0∞)
          = ENNReal.ofReal ((F.card : ℕ) : ℝ) := by simp
        _ ≤ ENNReal.ofReal (Rpos / ε ^ 2) := ENNReal.ofReal_mono hcard_le
    · have hωc : ω ∈ Eᶜ := hω
      rw [Set.indicator_of_mem hωc, mul_one]
      have hSm : S ω ≤ (m n : ℝ≥0∞) := by
        calc S ω = ∑ j : Fin (m n), (B j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := rfl
          _ ≤ ∑ _j : Fin (m n), (1 : ℝ≥0∞) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              by_cases hj : ω ∈ B j <;> simp [hj]
          _ = (m n : ℝ≥0∞) := by simp
      exact hSm.trans (by simp [add_comm])
  have hint_le : (m n : ℝ≥0∞) * P n {ω | ε < |ξ n j₀ ω|} ≤
      C + (m n : ℝ≥0∞) * (η / 2) := by
    rw [← hint_eq]
    calc ∫⁻ ω, S ω ∂P n
        ≤ ∫⁻ ω, C + (m n : ℝ≥0∞) * Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P n :=
          lintegral_mono hS_le
      _ = ∫⁻ _, C ∂P n +
            ∫⁻ ω, (m n : ℝ≥0∞) * Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P n := by
          rw [lintegral_add_left measurable_const]
      _ = C + (m n : ℝ≥0∞) * P n Eᶜ := by
          rw [lintegral_const, lintegral_const_mul]
          · have hInd : ∫⁻ a, Eᶜ.indicator (fun _ : Ω n ↦ (1 : ℝ≥0∞)) a ∂P n = P n Eᶜ := by
              rw [show (fun _ : Ω n ↦ (1 : ℝ≥0∞)) = 1 by rfl]
              exact lintegral_indicator_one hEmeas.compl
            rw [hInd]
            simp
          · exact measurable_const.indicator hEmeas.compl
      _ ≤ C + (m n : ℝ≥0∞) * (η / 2) := by gcongr
  have hm_ne0 : (m n : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hmnpos.ne'
  have hm_netop : (m n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hp_le : P n {ω | ε < |ξ n j₀ ω|} ≤ C / (m n : ℝ≥0∞) + η / 2 := by
    rw [← ENNReal.mul_le_mul_iff_right hm_ne0 hm_netop]
    calc (m n : ℝ≥0∞) * P n {ω | ε < |ξ n j₀ ω|}
        ≤ C + (m n : ℝ≥0∞) * (η / 2) := hint_le
      _ = (m n : ℝ≥0∞) * (C / (m n : ℝ≥0∞)) + (m n : ℝ≥0∞) * (η / 2) := by
          rw [ENNReal.mul_div_cancel hm_ne0 hm_netop]
      _ = (m n : ℝ≥0∞) * (C / (m n : ℝ≥0∞) + η / 2) := by rw [mul_add]
  have hhalf : C / (m n : ℝ≥0∞) + η / 2 ≤ η := by
    calc C / (m n : ℝ≥0∞) + η / 2
        ≤ η / 2 + η / 2 := add_le_add hCsmall_n.le le_rfl
      _ = η := ENNReal.add_halves η
  rw [iSup_measure_lt_abs_eq (hξ n) j₀]
  exact hp_le.trans hhalf

private lemma measurable_squareWeightedAtoms (m : ℕ) :
    Measurable fun x : Fin m → ℝ ↦ squareWeightedAtoms x := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [squareWeightedAtoms, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  exact Finset.measurable_sum _ fun j _ ↦
    ((measurable_pi_apply j).pow_const 2).ennreal_ofReal.mul
      ((measurable_const.indicator hs).comp (measurable_pi_apply j))

/-- The pair formed by the sum of an exchangeable family and its measure `∑ j, ξ j ^ 2 δ_{ξ j}` is
a.e. measurable. -/
private lemma aemeasurable_pair_sum_squareWeightedAtoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {ξ : Fin m → Ω → ℝ} (hξ : IsExchangeable ξ P) :
    AEMeasurable (fun ω ↦ ((∑ j, ξ j ω), (squareWeightedAtoms fun j ↦ ξ j ω).finiteVersion)) P := by
  have hvec : AEMeasurable (fun ω j ↦ ξ j ω) P :=
    aemeasurable_fin_family_of_isExchangeable hξ
  have hsumm : Measurable (fun x : Fin m → ℝ ↦ ∑ j, x j) :=
    Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j
  have hsum_aem : AEMeasurable (fun ω ↦ ∑ j, ξ j ω) P := hsumm.comp_aemeasurable hvec
  have hsq_aem : AEMeasurable (fun ω ↦ squareWeightedAtoms fun j ↦ ξ j ω) P :=
    (measurable_squareWeightedAtoms m).comp_aemeasurable hvec
  have hfin_aem : AEMeasurable
      (fun ω ↦ (squareWeightedAtoms fun j ↦ ξ j ω).finiteVersion) P :=
    Kallenberg.Internal.VagueConvergence.measurable_finiteVersion.comp_aemeasurable hsq_aem
  exact hsum_aem.prodMk hfin_aem

namespace GridComparison

/-- The entries of an exchangeable row are uniformly small in probability, when either the laws of
the grid partial-sum processes or the laws of the squared-row sums are tight. -/
theorem small_entries_of_tight {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → CadlagMap I ℝ} {m : ℕ → ℕ}
    {ξ : ∀ n, Fin (m n) → Ω n → ℝ} (hξ : ∀ n, IsExchangeable (ξ n) (P n))
    (hm : Tendsto m atTop atTop)
    (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = gridPartialSum (fun j ↦ ξ n j ω) t)
    (ht : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) ∨
      IsTightMeasureSet (Set.range fun n ↦ (P n).map (fun w ↦ ∑ j, (ξ n j w) ^ 2))) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ⨆ j : Fin (m n), P n {w | ε < |ξ n j w|}) atTop (𝓝 0) := by
  rcases ht with ht | ht
  · exact small_of_tight_paths hξ hm hX ht
  · exact small_of_tight_squareSums hξ hm ht

end GridComparison

/-- [kallenberg2021], Theorem 27.14 (Hagberg), first implication: the limit of exchangeable grid
partial-sum processes is directed by a pair that is the joint limit in distribution of the row sums
and squared-atom measures. -/
theorem exists_isExchangeableProcessDirectedBy_and_tendstoInLawProdWeak_sum {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ} {ξ : ∀ n, Fin (m n) → Ω n → ℝ}
    {X : ∀ n, Ω n → CadlagMap I ℝ} {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (hξ : ∀ n, IsExchangeable (ξ n) (P n))
    (hm : Tendsto m atTop atTop)
    (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = gridPartialSum (fun j ↦ ξ n j ω) t)
    {Z : Ω' → CadlagMap I ℝ} (h : TendstoInDistribution X atTop Z P P') :
    ∃ (α' : Ω' → ℝ) (ν' : Ω' → Measure ℝ),
      IsExchangeableProcessDirectedBy (fun t ω ↦ Z ω t) α' ν' P' ∧
        TendstoInLawProdWeak (fun n ω ↦ ∑ j, ξ n j ω)
          (fun n ω ↦ squareWeightedAtoms fun j ↦ ξ n j ω) atTop α' ν' P P' := by
  have htight_path : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) :=
    SamplingTightness.of_limit h
  have hsmall : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ⨆ j : Fin (m n), P n {w | ε < |ξ n j w|}) atTop (𝓝 0) :=
    GridComparison.small_entries_of_tight hξ hm hX (Or.inl htight_path)
  obtain ⟨Λ, mΛ, Q, hQprob, π, G, Y, hπmp, hGdist, hYdir, hclose⟩ :=
    UniformRows.couple hξ hm hX hsmall
  let gridComparisonMeasurableSpace : ∀ n, MeasurableSpace (Λ n) := mΛ
  let gridComparisonProbability : ∀ n, IsProbabilityMeasure (Q n) := hQprob
  let gridComparisonMetrizableSpace : TopologicalSpace.MetrizableSpace (FiniteMeasure ℝ) :=
    Kallenberg.Internal.VagueConvergence.metrizableSpace_finiteMeasure
  let gridComparisonSecondCountableTopology : SecondCountableTopology (FiniteMeasure ℝ) :=
    Kallenberg.Internal.VagueConvergence.secondCountableTopology_finiteMeasure
  let gridComparisonBorelSpace : BorelSpace (FiniteMeasure ℝ) :=
    Kallenberg.Internal.VagueConvergence.borelSpace_finiteMeasure
  have hG_aem : ∀ n, AEMeasurable (G n) (Q n) := fun n ↦ (hGdist n).aemeasurable_fst
  have hG_law : TendstoInLaw G atTop Z Q P' := by
    intro F
    have hXint : Tendsto (fun n ↦ ∫ ω, F (X n ω) ∂P n) atTop
        (𝓝 (∫ ω, F (Z ω) ∂P')) :=
      (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
        h.aemeasurable_limit).mp h F
    have heq : (fun n ↦ ∫ ω, F (X n ω) ∂P n) =ᶠ[atTop]
        (fun n ↦ ∫ w, F (G n w) ∂Q n) := by
      filter_upwards with n
      have hFG : IdentDistrib (fun w ↦ F (G n w)) (fun ω ↦ F (X n ω)) (Q n) (P n) :=
        (hGdist n).comp F.continuous.measurable
      exact hFG.integral_eq.symm
    simpa using hXint.congr' heq
  have hG : TendstoInDistribution G atTop Z Q P' :=
    (Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution hG_aem
      h.aemeasurable_limit).mp hG_law
  have hY_aem : ∀ n, AEMeasurable (Y n) (Q n) := by
    intro n
    rw [Kallenberg.Internal.FunctionalConvergence.aemeasurable_cadlagMap_iff]
    intro t
    exact (hYdir n).aemeasurable t
  have hY : TendstoInDistribution Y atTop Z Q P' :=
    (SamplingTightness.transfer hG_aem hY_aem hclose).mp hG
  obtain ⟨α', ν', hZdir, hpair_Q⟩ := exists_isExchangeableProcessDirectedBy_and_tendstoInLawProdWeak hYdir hY
  let pairP : ∀ n, Ω n → ℝ × FiniteMeasure ℝ := fun n ω ↦
    ((∑ j, ξ n j ω), (squareWeightedAtoms fun j ↦ ξ n j ω).finiteVersion)
  let pairQ : ∀ n, Λ n → ℝ × FiniteMeasure ℝ := fun n w ↦ pairP n (π n w)
  let pairLim : Ω' → ℝ × FiniteMeasure ℝ := fun ω ↦ (α' ω, (ν' ω).finiteVersion)
  have hpair_Q' : TendstoInLaw pairQ atTop pairLim Q P' := by
    simpa [TendstoInLawProdWeak, pairQ, pairLim] using hpair_Q
  have hpairP_aem (n : ℕ) : AEMeasurable (pairP n) (P n) :=
    aemeasurable_pair_sum_squareWeightedAtoms (hξ n)
  have hpair_P : TendstoInLaw pairP atTop pairLim P P' := by
    intro F
    have hQint := hpair_Q' F
    refine hQint.congr' ?_
    filter_upwards with n
    have hdist : IdentDistrib (pairP n) (pairQ n) (P n) (Q n) := by
      simpa [Function.comp_def, pairP, pairQ] using
        identDistrib_self_comp_measurePreserving (hπmp n) (hpairP_aem n)
    have hFG : IdentDistrib (fun ω ↦ F (pairP n ω)) (fun w ↦ F (pairQ n w)) (P n) (Q n) :=
      hdist.comp F.continuous.measurable
    exact hFG.integral_eq.symm
  refine ⟨α', ν', hZdir, ?_⟩
  simpa [TendstoInLawProdWeak, pairP, pairLim] using hpair_P

end Kallenberg.Internal.Exchangeability
