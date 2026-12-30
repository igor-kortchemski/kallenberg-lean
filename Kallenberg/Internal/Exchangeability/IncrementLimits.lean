/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DirectingPairs
public import Kallenberg.Internal.Exchangeability.JumpClosure
public import Kallenberg.Internal.Exchangeability.PairRecovery
public import Kallenberg.Internal.Exchangeability.TransformLimit
public import Kallenberg.FunctionalConvergence.SkorohodSpace
import Kallenberg.Internal.LimitTheorems.SkorohodCoupling
import Kallenberg.Internal.Exchangeability.BridgePartitions
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Uniformity

/-! # Auxiliary results: Partition laws and small deterministic times

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ExchangeableLimits`. Let
`X n` be exchangeable processes on `[0, 1]`, directed by pairs that converge in distribution, for
the weak topology of the finite measures, to the pair that directs the exchangeable process `Z`.
* `IncrementLimits.tendstoInDistribution_increments`: the increments of `X n` over partitions of
  `[0, 1]` that converge pointwise tend in distribution to the increments of `Z` over the limit
  partition.
* `IncrementLimits.converge`: the finite-dimensional distributions of `X n` tend to those of `Z`,
  and `X n (s n) → 0` in probability for deterministic times `s n → 0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability.IncrementLimits

/-! ### The directing pair -/

section Pair

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ} {α : Ω → ℝ} {ν : Ω → Measure ℝ}

private lemma aemeasurable_pair (hα : AEMeasurable α P) (hν : AEMeasurable ν P) :
    AEMeasurable (fun ω ↦ (α ω, (ν ω).finiteVersion)) P :=
  hα.prodMk (Kallenberg.Internal.VagueConvergence.measurable_finiteVersion.comp_aemeasurable hν)

private lemma ae_mem_bridgeJumpMeasureSet (h : IsExchangeableProcessDirectedBy X α ν P) : ∀ᵐ ω ∂P, (ν ω).finiteVersion ∈ JumpClosure.bridgeJumpMeasureSet := by
  filter_upwards [ae_exists_eq_bridgeJumpMeasure_of_isExchangeableProcessDirectedBy h] with ω ⟨hfin, s, b, hb, hν⟩
  exact ⟨s, b, hb, (Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure hfin).trans hν⟩

/-- The characteristic function of the increments over a partition, as the integral of a function of
the directing pair. -/
private lemma integral_exp_increments (h : IsExchangeableProcessDirectedBy X α ν P) {K : ℕ} {t : Fin (K + 1) → I} (ht : Monotone t)
    (ht0 : t 0 = 0) (htK : t (Fin.last K) = 1) (u : Fin K → ℝ) {F : ℝ × FiniteMeasure ℝ → ℂ} (hF : Measurable F)
    (hFeq : ∀ (a s : ℝ) (b : ℕ → ℝ), Summable (fun j ↦ b j ^ 2) →
      F (a, (bridgeJumpMeasure s b).finiteVersion) = bridgeJumpCharFunReal (bridgeWeight t) u a s b) :
    ∫ ω, Complex.exp (Complex.I * ((∑ k, u k * (X (t k.succ) ω - X (t k.castSucc) ω) : ℝ) : ℂ)) ∂P =
      ∫ ω, F (α ω, (ν ω).finiteVersion) ∂P := by
  have hleft : AEStronglyMeasurable
      (fun ω ↦ Complex.exp (Complex.I * ((∑ k, u k * (X (t k.succ) ω - X (t k.castSucc) ω) : ℝ) : ℂ))) P := by
    refine (Complex.measurable_exp.comp_aemeasurable ((Complex.measurable_ofReal.comp_aemeasurable ?_).const_mul _)).aestronglyMeasurable
    exact Finset.aemeasurable_fun_sum _ fun k _ ↦ ((h.aemeasurable _).sub (h.aemeasurable _)).const_mul _
  have hright : AEStronglyMeasurable (fun ω ↦ F (α ω, (ν ω).finiteVersion)) P :=
    (hF.comp_aemeasurable (aemeasurable_pair h.aemeasurable_drift h.aemeasurable_measure)).aestronglyMeasurable
  obtain ⟨Ω', m', P', π, Z, α', σ, β, B, τ, hπ, -, hZ, hver, hae⟩ := h.exists_isBridgeJumpRepresentation
  have hpull {f : Ω → ℂ} (hf : AEStronglyMeasurable f P) : ∫ ω, f ω ∂P = ∫ ω', f (π ω') ∂P' := by
    have hf' : AEStronglyMeasurable f (P'.map π) := by rwa [hπ.map_eq]
    rw [← integral_map hπ.measurable.aemeasurable hf', hπ.map_eq]
  rw [hpull hleft, hpull hright]
  have hmain := integral_mul_exp_sum_mul_sub_of_isBridgeJumpRepresentation hZ (φ := fun _ ↦ 1) measurable_const (C := 1)
    (fun _ ↦ by simp) ht ht0 htK u
  simp only [one_mul] at hmain
  refine Eq.trans (integral_congr_ae ?_) (hmain.trans (integral_congr_ae ?_))
  · filter_upwards [ae_all_iff.2 fun k ↦ hver (t k)] with ω hω
    simp only [hω]
  · filter_upwards [hae, hZ.ae_summable] with ω h1 h2
    rw [h1.1, h1.2, hFeq _ _ _ h2]

end Pair

/-! ### Increments over convergent partitions -/

section Increments

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, I → Ω n → ℝ}
  {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : I → Ω' → ℝ} {α : ∀ n, Ω n → ℝ}
  {ν : ∀ n, Ω n → Measure ℝ} {a : Ω' → ℝ} {ρ : Ω' → Measure ℝ}

/-- Convergence of the integrals of functions of the directing pairs, through an almost surely
convergent coupling. -/
private lemma tendsto_integral_pair (hX : ∀ n, IsExchangeableProcessDirectedBy (X n) (α n) (ν n) (P n))
    (hz : IsExchangeableProcessDirectedBy Z a ρ P') (h : TendstoInLawProdWeak α ν atTop a ρ P P')
    {F : ℕ → ℝ × FiniteMeasure ℝ → ℂ} {G : ℝ × FiniteMeasure ℝ → ℂ} (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hF1 : ∀ n z, ‖F n z‖ ≤ 1)
    (hFG : ∀ (z : ℕ → ℝ × FiniteMeasure ℝ) (w : ℝ × FiniteMeasure ℝ), (∀ n, (z n).2 ∈ JumpClosure.bridgeJumpMeasureSet) →
      Tendsto z atTop (𝓝 w) → Tendsto (fun n ↦ F n (z n)) atTop (𝓝 (G w))) :
    Tendsto (fun n ↦ ∫ ω, F n (α n ω, (ν n ω).finiteVersion) ∂(P n)) atTop (𝓝 (∫ ω, G (a ω, (ρ ω).finiteVersion) ∂P')) := by
  have : BorelSpace (FiniteMeasure ℝ) := Kallenberg.Internal.VagueConvergence.borelSpace_finiteMeasure
  have : SecondCountableTopology (FiniteMeasure ℝ) := Kallenberg.Internal.VagueConvergence.secondCountableTopology_finiteMeasure
  have : TopologicalSpace.MetrizableSpace (FiniteMeasure ℝ) := Kallenberg.Internal.VagueConvergence.metrizableSpace_finiteMeasure
  let _ : MetricSpace (FiniteMeasure ℝ) := TopologicalSpace.metrizableSpaceMetric (FiniteMeasure ℝ)
  have hXm := fun n ↦ aemeasurable_pair (hX n).aemeasurable_drift (hX n).aemeasurable_measure
  have hzm := aemeasurable_pair hz.aemeasurable_drift hz.aemeasurable_measure
  have hd := (Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution hXm hzm).1 h
  obtain ⟨Ω'', m'', P'', hP'', Y, W, hY, hW, hWl, hYl, hlim⟩ := Kallenberg.Internal.LimitTheorems.exists_skorohod_coupling _ _ hd.tendsto
  simp only [ProbabilityMeasure.coe_mk] at hWl hYl
  have hgood : MeasurableSet {z : ℝ × FiniteMeasure ℝ | z.2 ∈ JumpClosure.bridgeJumpMeasureSet} :=
    (JumpClosure.closed.preimage continuous_snd).measurableSet
  have hYg : ∀ᵐ ω ∂P'', ∀ n, (Y n ω).2 ∈ JumpClosure.bridgeJumpMeasureSet := by
    refine ae_all_iff.2 fun n ↦ (ae_map_iff (hY n).aemeasurable hgood).1 ?_
    rw [hYl n]
    exact (ae_map_iff (hXm n) hgood).2 (ae_mem_bridgeJumpMeasureSet (hX n))
  have hXeq (n : ℕ) : ∫ ω, F n (α n ω, (ν n ω).finiteVersion) ∂(P n) = ∫ ω, F n (Y n ω) ∂P'' := by
    rw [← integral_map (hXm n) (hF n).aestronglyMeasurable, ← hYl n, integral_map (hY n).aemeasurable (hF n).aestronglyMeasurable]
  have hzeq : ∫ ω, G (a ω, (ρ ω).finiteVersion) ∂P' = ∫ ω, G (W ω) ∂P'' := by
    rw [← integral_map hzm hG.aestronglyMeasurable, ← hWl, integral_map hW.aemeasurable hG.aestronglyMeasurable]
  simp only [hXeq, hzeq]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ((hF n).comp (hY n)).aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ Eventually.of_forall fun ω ↦ hF1 n _) ?_
  filter_upwards [hlim, hYg] with ω h1 h2
  exact hFG _ _ h2 h1

omit [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P'] in
private lemma aemeasurable_increments {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} {Y : I → Ω₀ → ℝ} (hY : ∀ t, AEMeasurable (Y t) P₀)
    {K : ℕ} (t : Fin (K + 1) → I) :
    AEMeasurable (fun ω ↦ WithLp.toLp 2 fun k : Fin K ↦ Y (t k.succ) ω - Y (t k.castSucc) ω) P₀ :=
  (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.2 fun k ↦ (hY (t k.succ)).sub (hY (t k.castSucc)))

private lemma charFun_increments {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} {Y : I → Ω₀ → ℝ} (hY : ∀ t, AEMeasurable (Y t) P₀)
    {K : ℕ} (t : Fin (K + 1) → I) (u : EuclideanSpace ℝ (Fin K)) :
    charFun (P₀.map fun ω ↦ WithLp.toLp 2 fun k : Fin K ↦ Y (t k.succ) ω - Y (t k.castSucc) ω) u =
      ∫ ω, Complex.exp (Complex.I * ((∑ k, u k * (Y (t k.succ) ω - Y (t k.castSucc) ω) : ℝ) : ℂ)) ∂P₀ := by
  rw [charFun_apply, integral_map (aemeasurable_increments hY t) (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm Complex.I]

/-- Let `X n` be exchangeable processes on `[0, 1]`, directed by pairs that converge in distribution
to the pair that directs the exchangeable process `Z`. If the partitions `0 = t n 0 ≤ ⋯ ≤ t n K = 1`
converge pointwise to `t'`, then the vectors of the increments of `X n` over the intervals of `t n`
tend in distribution to the vector of the increments of `Z` over the intervals of `t'`. Points of
the partitions may be repeated. -/
theorem tendstoInDistribution_increments (hX : ∀ n, IsExchangeableProcessDirectedBy (X n) (α n) (ν n) (P n))
    (hz : IsExchangeableProcessDirectedBy Z a ρ P') (h : TendstoInLawProdWeak α ν atTop a ρ P P') {K : ℕ} {t : ℕ → Fin (K + 1) → I}
    {t' : Fin (K + 1) → I} (ht : ∀ n, Monotone (t n)) (ht0 : ∀ n, t n 0 = 0) (htK : ∀ n, t n (Fin.last K) = 1)
    (htt : ∀ k, Tendsto (fun n ↦ t n k) atTop (𝓝 (t' k))) :
    TendstoInDistribution (fun n ω ↦ WithLp.toLp 2 fun k : Fin K ↦ X n (t n k.succ) ω - X n (t n k.castSucc) ω) atTop
      (fun ω ↦ WithLp.toLp 2 fun k : Fin K ↦ Z (t' k.succ) ω - Z (t' k.castSucc) ω) P P' := by
  have ht' : Monotone t' := fun i j hij ↦ le_of_tendsto_of_tendsto' (htt i) (htt j) fun n ↦ ht n hij
  have ht0' : t' 0 = 0 := tendsto_nhds_unique (htt 0) (by simp only [ht0, tendsto_const_nhds])
  have htK' : t' (Fin.last K) = 1 := tendsto_nhds_unique (htt _) (by simp only [htK, tendsto_const_nhds])
  refine (tendstoInDistribution_iff_tendsto_charFun (fun n ↦ aemeasurable_increments (hX n).aemeasurable (t n))
    (aemeasurable_increments hz.aemeasurable t')).2 fun u ↦ ?_
  obtain ⟨F, hF, hFlim⟩ := TransformLimit.exists_transform fun k ↦ u k
  have hFn := fun n ↦ hF (bridgeWeight (t n)) (bridgeWeight_nonneg (ht n)) (sum_bridgeWeight (ht0 n) (htK n))
  have hF' := hF (bridgeWeight t') (bridgeWeight_nonneg ht') (sum_bridgeWeight ht0' htK')
  simp only [charFun_increments (hX _).aemeasurable, charFun_increments hz.aemeasurable]
  rw [integral_exp_increments hz ht' ht0' htK' (fun k ↦ u k) hF'.1 hF'.2.2]
  simp only [fun n ↦ integral_exp_increments (hX n) (ht n) (ht0 n) (htK n) (fun k ↦ u k) (hFn n).1 (hFn n).2.2]
  refine tendsto_integral_pair hX hz h (fun n ↦ (hFn n).1) hF'.1 (fun n ↦ (hFn n).2.1) fun z w hzg hzw ↦ ?_
  refine hFlim _ _ z w (fun n ↦ bridgeWeight_nonneg (ht n)) (fun n ↦ sum_bridgeWeight (ht0 n) (htK n)) hzg ?_ hzw
  refine tendsto_pi_nhds.2 fun k ↦ ?_
  exact ((continuous_subtype_val.tendsto _).comp (htt k.succ)).sub ((continuous_subtype_val.tendsto _).comp (htt k.castSucc))

/-! ### Finite-dimensional distributions and small times -/

private lemma ae_zero {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Y : I → Ω₀ → ℝ} {α₀ : Ω₀ → ℝ}
    {ν₀ : Ω₀ → Measure ℝ} (h : IsExchangeableProcessDirectedBy Y α₀ ν₀ P₀) : ∀ᵐ ω ∂P₀, Y 0 ω = 0 :=
  ((isExchangeableProcess_iff_exists_isExchangeableProcessDirectedBy h.aemeasurable).2 ⟨α₀, ν₀, h⟩).zero

private lemma tendstoInFiniteDimDistribution (hX : ∀ n, IsExchangeableProcessDirectedBy (X n) (α n) (ν n) (P n))
    (hz : IsExchangeableProcessDirectedBy Z a ρ P') (h : TendstoInLawProdWeak α ν atTop a ρ P P') :
    TendstoInFiniteDimDistribution X atTop Z Set.univ P P' := by
  intro k t _
  obtain ⟨K, r, c, hr, h0, h1, hc⟩ := exists_strictMono_partition t
  have hinc := tendstoInDistribution_increments hX hz h (t := fun _ ↦ r) (fun _ ↦ hr.monotone) (fun _ ↦ h0) (fun _ ↦ h1)
    fun _ ↦ tendsto_const_nhds
  let g : EuclideanSpace ℝ (Fin K) → Fin k → ℝ := fun v j ↦ ∑ i : Fin K, if i.succ ≤ c j then v i else 0
  have hg : Continuous g := by
    refine continuous_pi fun j ↦ continuous_finsetSum _ fun i _ ↦ ?_
    split_ifs
    · fun_prop
    · exact continuous_const
  have hsum (y : I → ℝ) (hy : y 0 = 0) : g (WithLp.toLp 2 fun i : Fin K ↦ y (r i.succ) - y (r i.castSucc)) = fun j ↦ y (t j) := by
    funext j
    have h2 := sum_ite_succ_le (fun i ↦ y (r i)) (c j)
    simpa only [h0, hy, sub_zero, hc] using h2
  refine TendstoInDistribution.congr (fun n ↦ ?_) ?_ (hinc.continuous_comp hg)
  · filter_upwards [ae_zero (hX n)] with ω hω
    exact hsum (fun t ↦ X n t ω) hω
  · filter_upwards [ae_zero hz] with ω hω
    exact hsum (fun t ↦ Z t ω) hω

private lemma tendsto_measure_small_time (hX : ∀ n, IsExchangeableProcessDirectedBy (X n) (α n) (ν n) (P n))
    (hz : IsExchangeableProcessDirectedBy Z a ρ P') (h : TendstoInLawProdWeak α ν atTop a ρ P P') {s : ℕ → I}
    (hs : Tendsto s atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun n ↦ P n {ω | ε < |X n (s n) ω|}) atTop (𝓝 0) := by
  have hinc := tendstoInDistribution_increments hX hz h (K := 2) (t := fun n ↦ ![0, s n, 1]) (t' := ![0, 0, 1]) (fun n ↦ ?_)
    (fun _ ↦ rfl) (fun _ ↦ rfl) fun k ↦ ?_
  rotate_left
  · refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
    fin_cases i
    · exact unitInterval.nonneg'
    · exact unitInterval.le_one'
  · fin_cases k
    · exact tendsto_const_nhds
    · exact hs
    · exact tendsto_const_nhds
  have hg : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 := by fun_prop
  have hfirst : TendstoInDistribution (fun n ω ↦ X n (s n) ω) atTop (fun _ ↦ (0 : ℝ)) P P' := by
    refine TendstoInDistribution.congr (fun n ↦ ?_) ?_ (hinc.continuous_comp hg)
    · filter_upwards [ae_zero (hX n)] with ω hω
      change X n (s n) ω - X n 0 ω = X n (s n) ω
      rw [hω, sub_zero]
    · filter_upwards with ω
      change Z 0 ω - Z 0 ω = 0
      exact sub_self _
  have hclosed : IsClosed {x : ℝ | ε ≤ |x|} := isClosed_le continuous_const continuous_abs
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hfirst.tendsto hclosed
  simp only [ProbabilityMeasure.coe_mk] at hlim
  have hzero : P'.map (fun _ ↦ (0 : ℝ)) {x : ℝ | ε ≤ |x|} = 0 := by
    rw [Measure.map_apply measurable_const hclosed.measurableSet]
    simp [not_le.2 hε]
  rw [hzero] at hlim
  have hcl : Tendsto (fun n ↦ (P n).map (fun ω ↦ X n (s n) ω) {x : ℝ | ε ≤ |x|}) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le zero_le hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcl (fun _ ↦ zero_le) fun n ↦ ?_
  rw [Measure.map_apply_of_aemeasurable ((hX n).aemeasurable (s n)) hclosed.measurableSet]
  exact measure_mono fun ω hω ↦ le_of_lt (show ε < |X n (s n) ω| from hω)

end Increments

/-- Let `X n` be exchangeable processes on `[0, 1]` with càdlàg paths, directed by pairs that
converge in distribution, for the weak topology of the finite measures, to the pair that directs the
exchangeable process `Z`. Then the finite-dimensional distributions of `X n` tend to those of `Z`,
and `X n (s n) → 0` in probability for all deterministic times `s n → 0`. -/
theorem converge {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → CadlagMap I ℝ} {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → CadlagMap I ℝ}
    {α : ∀ n, Ω n → ℝ} {ν : ∀ n, Ω n → Measure ℝ} (hX : ∀ n, IsExchangeableProcessDirectedBy (fun t ω ↦ X n ω t) (α n) (ν n) (P n))
    {a : Ω' → ℝ} {ρ : Ω' → Measure ℝ} (hz : IsExchangeableProcessDirectedBy (fun t w ↦ Z w t) a ρ P')
    (h : TendstoInLawProdWeak α ν atTop a ρ P P') :
    TendstoInFiniteDimDistribution (fun n t w ↦ X n w t) atTop (fun t w ↦ Z w t) Set.univ P P' ∧
      ∀ (s : ℕ → I), Tendsto s atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {w | ε < |X n w (s n)|}) atTop (𝓝 0) :=
  ⟨tendstoInFiniteDimDistribution hX hz h, fun _ hs _ hε ↦ tendsto_measure_small_time hX hz h hs hε⟩

end Kallenberg.Internal.Exchangeability.IncrementLimits
