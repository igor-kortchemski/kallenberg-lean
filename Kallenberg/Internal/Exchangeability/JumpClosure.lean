/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsExchangeableLimits
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.Exchangeability.AtomTruncation
-- `import all` for the private `summable_sq_mul`
import all Kallenberg.Internal.Exchangeability.AtomTruncation
public import Kallenberg.Internal.Exchangeability.BridgeJumpCoefficients
-- `import all` for the private `lintegral_bridgeJumpMeasure`
import all Kallenberg.Internal.Exchangeability.BridgeJumpCoefficients
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sequences

/-! # Auxiliary results: Compactness of sorted jumps and descent

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DirectingPairs`. The measures
`s² δ_0 + ∑_j b_j² δ_{b_j}` with square summable `b` form a closed set for the weak topology of the
finite measures (`JumpClosure.closed`). The proof extracts from a convergent sequence of such
measures, with sorted jumps, a subsequence along which every jump converges (`JumpClosure.extract`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Sorted square summable sequences -/

private lemma succ_mul_sq_le {x : ℕ → ℝ} {R : ℝ} (ha : Antitone fun j ↦ |x j|) (hR : ∀ J, ∑ j ∈ Finset.range J, x j ^ 2 ≤ R) (j : ℕ) :
    ((j : ℝ) + 1) * x j ^ 2 ≤ R := by
  calc ((j : ℝ) + 1) * x j ^ 2 = ∑ _i ∈ Finset.range (j + 1), x j ^ 2 := by simp
    _ ≤ ∑ i ∈ Finset.range (j + 1), x i ^ 2 :=
      Finset.sum_le_sum fun i hi ↦ sq_le_sq.2 (ha (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    _ ≤ R := hR _

/-- For a sorted sequence with square sum at most `R`, the terms from the rank `J` on contribute at
most `ε R`, uniformly in the sequence. -/
private lemma abs_tsum_sub_sum_le {x : ℕ → ℝ} {g : ℝ → ℝ} {R ε δ : ℝ} {J : ℕ} (ha : Antitone fun j ↦ |x j|)
    (hR : ∀ J, ∑ j ∈ Finset.range J, x j ^ 2 ≤ R) (hδ : 0 < δ) (hg : ∀ y, |y| < δ → |g y| ≤ ε) (hJ : R < ((J : ℝ) + 1) * δ ^ 2)
    (hs : Summable fun j ↦ x j ^ 2 * g (x j)) :
    |∑' j, x j ^ 2 * g (x j) - ∑ j ∈ Finset.range J, x j ^ 2 * g (x j)| ≤ ε * R := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hg 0 (by simpa using hδ))
  have hx : Summable fun j ↦ x j ^ 2 := summable_of_sum_range_le (fun j ↦ sq_nonneg _) hR
  have hsmall (j : ℕ) : |x (j + J)| < δ := by
    by_contra! h
    have h1 : δ ^ 2 ≤ x (j + J) ^ 2 := by
      rw [← sq_abs (x (j + J))]
      exact pow_le_pow_left₀ hδ.le h 2
    have h2 := succ_mul_sq_le ha hR (j + J)
    have h3 : ((J : ℝ) + 1) * δ ^ 2 ≤ (((j + J : ℕ) : ℝ) + 1) * x (j + J) ^ 2 := by
      refine mul_le_mul ?_ h1 (sq_nonneg _) (by positivity)
      push_cast
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    linarith
  rw [← hs.sum_add_tsum_nat_add J, add_sub_cancel_left]
  have htail : Summable fun j ↦ x (j + J) ^ 2 := (summable_nat_add_iff (f := fun j ↦ x j ^ 2) J).2 hx
  have h1 : ‖∑' j, x (j + J) ^ 2 * g (x (j + J))‖ ≤ ε * ∑' j, x (j + J) ^ 2 := by
    refine tsum_of_norm_bounded (htail.hasSum.mul_left ε) fun j ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hg _ (hsmall j)) (sq_nonneg _)
  have h2 : ∑' j, x (j + J) ^ 2 ≤ R := by
    have h3 := hx.sum_add_tsum_nat_add J
    have h4 : ∑' j, x j ^ 2 ≤ R := Real.tsum_le_of_sum_range_le (fun j ↦ sq_nonneg _) hR
    have h5 : 0 ≤ ∑ j ∈ Finset.range J, x j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hε)

/-- Convergence of the sums `∑ x_j² g(x_j)` for sorted sequences with bounded square sums that
converge termwise, if `g` vanishes at `0`. -/
private lemma tendsto_tsum_sq_mul {x : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {g : ℝ → ℝ} {R C : ℝ} (ha : ∀ n, Antitone fun j ↦ |x n j|)
    (hR : ∀ n J, ∑ j ∈ Finset.range J, x n j ^ 2 ≤ R) (hc : ∀ j, Tendsto (fun n ↦ x n j) atTop (𝓝 (c j))) (hg : Continuous g)
    (hg0 : g 0 = 0) (hC : ∀ y, |g y| ≤ C) :
    Tendsto (fun n ↦ ∑' j, x n j ^ 2 * g (x n j)) atTop (𝓝 (∑' j, c j ^ 2 * g (c j))) := by
  have hca : Antitone fun j ↦ |c j| := fun i j hij ↦ le_of_tendsto_of_tendsto' (hc j).abs (hc i).abs fun n ↦ ha n hij
  have hcR (J : ℕ) : ∑ j ∈ Finset.range J, c j ^ 2 ≤ R :=
    le_of_tendsto' (tendsto_finsetSum _ fun j _ ↦ (hc j).pow 2) fun n ↦ hR n J
  have hR0 : 0 ≤ R := by simpa using hcR 0
  have hsum {y : ℕ → ℝ} (hy : ∀ J, ∑ j ∈ Finset.range J, y j ^ 2 ≤ R) : Summable fun j ↦ y j ^ 2 * g (y j) :=
    summable_sq_mul (summable_of_sum_range_le (fun j ↦ sq_nonneg _) hy) hC
  refine Metric.tendsto_atTop.2 fun η hη ↦ ?_
  set ε : ℝ := η / (3 * (R + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεR : ε * R < η / 3 := by
    have h1 : ε * (R + 1) = η / 3 := by
      rw [hεdef]
      field_simp
    linarith
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := 0)) ε hε
  have hg' (y : ℝ) (hy : |y| < δ) : |g y| ≤ ε := by
    have h := hgδ (x := y) (by simpa [Real.dist_eq] using hy)
    rw [hg0, Real.dist_eq, sub_zero] at h
    exact h.le
  obtain ⟨J, hJ⟩ := exists_nat_gt (R / δ ^ 2)
  have hJ' : R < ((J : ℝ) + 1) * δ ^ 2 := by
    have h := (div_lt_iff₀ (by positivity)).1 hJ
    nlinarith [sq_nonneg δ]
  have hhead : Tendsto (fun n ↦ ∑ j ∈ Finset.range J, x n j ^ 2 * g (x n j)) atTop (𝓝 (∑ j ∈ Finset.range J, c j ^ 2 * g (c j))) :=
    tendsto_finsetSum _ fun j _ ↦ ((hc j).pow 2).mul ((hg.tendsto _).comp (hc j))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hhead (η / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := abs_le.1 (abs_tsum_sub_sum_le (ha n) (hR n) hδ hg' hJ' (hsum (hR n)))
  have h2 := abs_le.1 (abs_tsum_sub_sum_le hca hcR hδ hg' hJ' (hsum hcR))
  have h3 := hN n hn
  rw [Real.dist_eq, abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### Extraction of the limits of the jumps -/

private lemma coe_finiteVersion_bridgeJumpMeasure (s : ℝ) {b : ℕ → ℝ} (hb : Summable fun j ↦ b j ^ 2) :
    ((bridgeJumpMeasure s b).finiteVersion : Measure ℝ) = bridgeJumpMeasure s b :=
  Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure (isFiniteMeasure_bridgeJumpMeasure s hb)

private lemma abs_coe_le (f : ℝ →ᵇ ℝ≥0) (y : ℝ) : |(f y : ℝ)| ≤ nndist f 0 := by
  rw [abs_of_nonneg (f y).coe_nonneg]
  exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound f y

/-- The integral of `f` for the measure `s² δ_0 + ∑ b_j² δ_{b_j}`, in terms of the total mass and of
`f - f 0`. -/
private lemma lintegral_finiteVersion_bridgeJumpMeasure (s : ℝ) {b : ℕ → ℝ} (hb : Summable fun j ↦ b j ^ 2) (f : ℝ →ᵇ ℝ≥0) :
    ∫⁻ y, f y ∂((bridgeJumpMeasure s b).finiteVersion : Measure ℝ) =
      ENNReal.ofReal ((s ^ 2 + ∑' j, b j ^ 2) * f 0 + ∑' j, b j ^ 2 * ((f (b j) : ℝ) - f 0)) := by
  have hbf : Summable fun j ↦ b j ^ 2 * (f (b j) : ℝ) := summable_sq_mul hb (g := fun y ↦ (f y : ℝ)) (abs_coe_le f)
  rw [coe_finiteVersion_bridgeJumpMeasure s hb, lintegral_bridgeJumpMeasure s (f := fun y ↦ f y) hbf]
  congr 1
  simp_rw [mul_sub]
  rw [hbf.tsum_sub (hb.mul_right _), tsum_mul_right]
  ring

private lemma coe_mass_finiteVersion_bridgeJumpMeasure (s : ℝ) {b : ℕ → ℝ} (hb : Summable fun j ↦ b j ^ 2) :
    ((bridgeJumpMeasure s b).finiteVersion.mass : ℝ) = s ^ 2 + ∑' j, b j ^ 2 := by
  have h := lintegral_finiteVersion_bridgeJumpMeasure s hb 1
  have h0 : 0 ≤ s ^ 2 + ∑' j, b j ^ 2 := add_nonneg (sq_nonneg _) (tsum_nonneg fun j ↦ sq_nonneg _)
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, ENNReal.coe_one, lintegral_const, one_mul, NNReal.coe_one, mul_one, sub_self,
    mul_zero, tsum_zero, add_zero] at h
  rw [← FiniteMeasure.ennreal_mass] at h
  have h' := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal h0, ENNReal.coe_toReal] at h'

/-- Compactness of the sorted jumps: if the measures `s_n² δ_0 + ∑_j b_{nj}² δ_{b_{nj}}`, with
finitely many jumps `b_{nj}` sorted by nonincreasing absolute value, converge weakly to a finite
measure `μ`, then along a subsequence every jump converges, the limits `c_j` are square summable,
and `μ = r² δ_0 + ∑_j c_j² δ_{c_j}` for some `r`. -/
theorem JumpClosure.extract {s : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {μ : FiniteMeasure ℝ} (ha : ∀ n, Antitone fun j ↦ |b n j|)
    (hf : ∀ n, ∃ N, ∀ j ≥ N, b n j = 0) (h : Tendsto (fun n ↦ (bridgeJumpMeasure (s n) (b n)).finiteVersion) atTop (𝓝 μ)) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ) (r : ℝ), StrictMono φ ∧ (∀ j, Tendsto (fun n ↦ b (φ n) j) atTop (𝓝 (c j))) ∧
      Summable (fun j ↦ c j ^ 2) ∧ (μ : Measure ℝ) = bridgeJumpMeasure r c ∧ (μ.mass : ℝ) = r ^ 2 + ∑' j, c j ^ 2 := by
  have hb (n : ℕ) : Summable fun j ↦ b n j ^ 2 := by
    obtain ⟨N, hN⟩ := hf n
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
    rw [hN j (by simpa using hj)]
    simp
  have hmass : Tendsto (fun n ↦ s n ^ 2 + ∑' j, b n j ^ 2) atTop (𝓝 (μ.mass : ℝ)) := by
    refine Tendsto.congr (fun n ↦ coe_mass_finiteVersion_bridgeJumpMeasure (s n) (hb n)) ?_
    exact (NNReal.continuous_coe.tendsto _).comp h.mass
  obtain ⟨R, hR⟩ := hmass.bddAbove_range
  have hbR (n J : ℕ) : ∑ j ∈ Finset.range J, b n j ^ 2 ≤ R := by
    have h1 := (hb n).sum_le_tsum (Finset.range J) fun j _ ↦ sq_nonneg _
    have h2 : s n ^ 2 + ∑' j, b n j ^ 2 ≤ R := hR ⟨n, rfl⟩
    linarith [sq_nonneg (s n)]
  have hmem (n : ℕ) : b n ∈ Set.univ.pi fun _ : ℕ ↦ Set.Icc (-√R) √R := by
    intro j _
    refine abs_le.1 (Real.abs_le_sqrt ?_)
    refine le_trans ?_ (hbR n (j + 1))
    exact Finset.single_le_sum (f := fun j ↦ b n j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.self_mem_range_succ j)
  obtain ⟨c, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : ℕ ↦ isCompact_Icc (a := -√R) (b := √R)).tendsto_subseq hmem
  have hc (j : ℕ) : Tendsto (fun n ↦ b (φ n) j) atTop (𝓝 (c j)) := (tendsto_pi_nhds.1 hlim) j
  have hmassφ := hmass.comp hφ.tendsto_atTop
  have hcM (J : ℕ) : ∑ j ∈ Finset.range J, c j ^ 2 ≤ μ.mass := by
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun j _ ↦ (hc j).pow 2) hmassφ fun n ↦ ?_
    have h1 := (hb (φ n)).sum_le_tsum (Finset.range J) fun j _ ↦ sq_nonneg _
    simp only [Function.comp_apply]
    linarith [sq_nonneg (s (φ n))]
  have hcs : Summable fun j ↦ c j ^ 2 := summable_of_sum_range_le (fun j ↦ sq_nonneg _) hcM
  have hr : √((μ.mass : ℝ) - ∑' j, c j ^ 2) ^ 2 + ∑' j, c j ^ 2 = μ.mass := by
    rw [Real.sq_sqrt (sub_nonneg.2 (Real.tsum_le_of_sum_range_le (fun j ↦ sq_nonneg _) hcM)), sub_add_cancel]
  refine ⟨φ, c, √((μ.mass : ℝ) - ∑' j, c j ^ 2), hφ, hc, hcs, ?_, hr.symm⟩
  rw [← coe_finiteVersion_bridgeJumpMeasure _ hcs]
  refine congrArg _ (tendsto_nhds_unique (h.comp hφ.tendsto_atTop) ?_)
  refine FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2 fun f ↦ ?_
  simp only [Function.comp_apply, lintegral_finiteVersion_bridgeJumpMeasure _ (hb _), lintegral_finiteVersion_bridgeJumpMeasure _ hcs, hr]
  refine ENNReal.tendsto_ofReal ((hmassφ.mul_const _).add ?_)
  refine tendsto_tsum_sq_mul (g := fun y ↦ (f y : ℝ) - f 0) (C := nndist f 0 + nndist f 0) (fun n ↦ ha (φ n)) (fun n ↦ hbR (φ n)) hc
    ((NNReal.continuous_coe.comp f.continuous).sub continuous_const) (sub_self _) fun y ↦ ?_
  exact (abs_sub _ _).trans (add_le_add (abs_coe_le f y) (abs_coe_le f 0))

/-! ### The closed set of the directing measures -/

/-- The set of the finite measures on `ℝ` of the form `s² δ_0 + ∑_j b_j² δ_{b_j}`, with
`∑_j b_j² < ∞`. -/
def JumpClosure.bridgeJumpMeasureSet : Set (FiniteMeasure ℝ) :=
  {μ | ∃ (s : ℝ) (b : ℕ → ℝ), Summable (fun j : ℕ ↦ b j ^ 2) ∧ (μ : Measure ℝ) = bridgeJumpMeasure s b}

/-- The set `JumpClosure.bridgeJumpMeasureSet` is closed for the weak topology of the finite
measures. -/
theorem JumpClosure.closed : IsClosed JumpClosure.bridgeJumpMeasureSet := by
  have : TopologicalSpace.MetrizableSpace (FiniteMeasure ℝ) := Kallenberg.Internal.VagueConvergence.metrizableSpace_finiteMeasure
  let A : Set (FiniteMeasure ℝ) := {μ | ∃ (s : ℝ) (b : ℕ → ℝ), (Antitone fun j ↦ |b j|) ∧ (∃ N, ∀ j ≥ N, b j = 0) ∧
    μ = (bridgeJumpMeasure s b).finiteVersion}
  have hA : JumpClosure.bridgeJumpMeasureSet = closure A := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro μ ⟨s, b, hb, hμ⟩
      obtain ⟨c, hc1, hc2, hc3, -⟩ := AtomTruncation.exists_sortedTruncation_tendsto (K := 1) (p := fun _ ↦ 1) (fun _ ↦ zero_le_one)
        (by simp) (fun _ ↦ 0) 0 s b hb
      have hμ' : μ = (bridgeJumpMeasure s b).finiteVersion := Subtype.ext (hμ.trans (coe_finiteVersion_bridgeJumpMeasure s hb).symm)
      rw [hμ']
      exact mem_closure_of_tendsto hc3 (Eventually.of_forall fun n ↦ ⟨s, c n, hc1 n, ⟨n, fun j hj ↦ hc2 n j hj⟩, rfl⟩)
    · intro μ hμ
      obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 hμ
      choose s b ha hf hxb using hx
      obtain ⟨-, c, r, -, -, hcs, hμc, -⟩ := JumpClosure.extract ha hf (hlim.congr hxb)
      exact ⟨r, c, hcs, hμc⟩
  rw [hA]
  exact isClosed_closure

/-! ### Descent to the space of the process -/

/-- Check of `IsExchangeableProcessDirectedBy`: the directing measure is almost surely of the form
(12), with square summable jumps. In particular it is almost surely finite. -/
theorem ae_exists_eq_bridgeJumpMeasure_of_isExchangeableProcessDirectedBy {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ}
    {α : Ω → ℝ} {ν : Ω → Measure ℝ} (h : IsExchangeableProcessDirectedBy X α ν P) :
    ∀ᵐ ω ∂P, IsFiniteMeasure (ν ω) ∧ ∃ (s : ℝ) (b : ℕ → ℝ), Summable (fun j ↦ b j ^ 2) ∧ ν ω = bridgeJumpMeasure s b := by
  have : BorelSpace (FiniteMeasure ℝ) := Kallenberg.Internal.VagueConvergence.borelSpace_finiteMeasure
  obtain ⟨Ω', m', P', π, Z, α', σ, β, B, τ, hπ, -, hZ, -, hae⟩ := h.exists_isBridgeJumpRepresentation
  obtain ⟨ν', hν'm, hν⟩ := h.aemeasurable_measure
  let S : Set (Measure ℝ) := {μ | IsFiniteMeasure μ} ∩ Measure.finiteVersion ⁻¹' JumpClosure.bridgeJumpMeasureSet
  have hS : MeasurableSet S := FiniteMeasure.measurableSet_isFiniteMeasure.inter
    (Kallenberg.Internal.VagueConvergence.measurable_finiteVersion JumpClosure.closed.measurableSet)
  have hmk : ∀ᵐ ω ∂P, ν' ω ∈ S := by
    rw [← hπ.map_eq]
    refine (ae_map_iff hπ.measurable.aemeasurable (hν'm hS)).2 ?_
    filter_upwards [hπ.quasiMeasurePreserving.ae hν, hae, hZ.ae_summable] with ω h1 h2 h3
    have hfin := isFiniteMeasure_bridgeJumpMeasure (σ ω) h3
    rw [← h1, h2.2]
    exact ⟨hfin, σ ω, fun j ↦ β j ω, h3, coe_finiteVersion_bridgeJumpMeasure _ h3⟩
  filter_upwards [hmk, hν] with ω h1 h2
  rw [h2]
  obtain ⟨hfin, s, b, hb, hsb⟩ := h1
  exact ⟨hfin, s, b, hb, (Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure hfin).symm.trans hsb⟩

end Kallenberg.Internal.Exchangeability
