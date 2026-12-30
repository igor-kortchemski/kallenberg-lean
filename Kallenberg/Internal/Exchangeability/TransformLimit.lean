/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DirectingPairs
public import Kallenberg.Internal.Exchangeability.AtomTruncation
public import Kallenberg.Internal.Exchangeability.BridgeJumpLaw
-- `import all` for the private `bridgeJumpCharFunReal_eq_of_bridgeJumpMeasure_eq`
import all Kallenberg.Internal.Exchangeability.BridgeJumpLaw
public import Kallenberg.Internal.Exchangeability.BridgeJumpCharacteristics
-- `import all` for the private `bridgeJumpCharFun_realToEuclidean`, `norm_partialCharFun_le_one`
import all Kallenberg.Internal.Exchangeability.BridgeJumpCharacteristics
public import Kallenberg.Internal.Exchangeability.CharacteristicProductLimits
-- `import all` for the private `charAvg`, `charQuad`, `norm_tprod_sub_le`, `tendsto_of_uniform_tail`
import all Kallenberg.Internal.Exchangeability.CharacteristicProductLimits
public import Kallenberg.Internal.Exchangeability.JumpClosure
-- `import all` for the private `coe_finiteVersion_bridgeJumpMeasure`, `coe_mass_finiteVersion_bridgeJumpMeasure`
import all Kallenberg.Internal.Exchangeability.JumpClosure
public import Kallenberg.FunctionalConvergence.SkorohodSpace
import Kallenberg.Internal.Exchangeability.BridgeEuclidean
import Kallenberg.Internal.LevyProcesses.EuclideanLine
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sequences

/-! # Auxiliary results: Continuity of directed increment laws

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ExchangeableLimits`. The
conditional characteristic function `bridgeJumpCharFunReal p u a s b` of the increments depends on
the coefficients `(s, b)` only through the measure `s² δ_0 + ∑_j b_j² δ_{b_j}`. As a function of the
weights `p`, of `a` and of this measure, it is sequentially continuous for the weak topology of the
finite measures (`TransformLimit.exists_transform`). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.LevyProcesses (realToEuclidean norm_realToEuclidean inner_realToEuclidean)
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability.TransformLimit

variable {K : ℕ}

/-! ### The scalar characteristic function in dimension one -/

/-- The centered numbers `u k - ∑ l, p l * u l`, as vectors of the one-dimensional Euclidean space.
-/
private noncomputable def centered (p u : Fin K → ℝ) (k : Fin K) : EuclideanSpace ℝ (Fin 1) :=
  realToEuclidean (u k - ∑ l, p l * u l)

/-- The variance of `u` for the weights `p`. -/
private noncomputable def variance (p u : Fin K → ℝ) : ℝ :=
  ∑ k, p k * (u k - ∑ l, p l * u l) ^ 2

private lemma sum_smul_centered {p : Fin K → ℝ} (hp1 : ∑ k, p k = 1) (u : Fin K → ℝ) : ∑ k, p k • centered p u k = 0 := by
  have h := sum_smul_sub_sum_smul_eq_zero hp1 fun k ↦ realToEuclidean (u k)
  simpa only [centered, map_sub, sum_smul_realToEuclidean] using h

private lemma charAvg_centered (p u : Fin K → ℝ) (x : ℝ) :
    charAvg p (centered p u) (realToEuclidean x) =
      ∑ k, (p k : ℂ) * Complex.exp (Complex.I * (((u k - ∑ l, p l * u l) * x : ℝ) : ℂ)) := by
  simp only [charAvg, centered, inner_realToEuclidean]

private lemma charQuad_centered (p u : Fin K → ℝ) (x : ℝ) :
    charQuad p (centered p u) (realToEuclidean x) = variance p u * x ^ 2 := by
  simp only [charQuad, centered, inner_realToEuclidean, variance, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma bridgeJumpCharFunReal_eq (p u : Fin K → ℝ) (a s : ℝ) (b : ℕ → ℝ) :
    bridgeJumpCharFunReal p u a s b = Complex.exp (Complex.I * (((∑ k, p k * u k) * a : ℝ) : ℂ)) *
      Complex.exp ((-(1 / 2) * (s ^ 2 * variance p u) : ℝ) : ℂ) * ∏' j, charAvg p (centered p u) (realToEuclidean (b j)) := by
  simp only [charAvg_centered, variance, bridgeJumpCharFunReal]

private lemma variance_nonneg {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (u : Fin K → ℝ) : 0 ≤ variance p u :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp0 k) (sq_nonneg _)

private lemma continuous_centered (u : Fin K → ℝ) (k : Fin K) : Continuous fun p : Fin K → ℝ ↦ centered p u k := by
  unfold centered
  fun_prop

private lemma continuous_variance (u : Fin K → ℝ) : Continuous fun p : Fin K → ℝ ↦ variance p u := by
  unfold variance
  fun_prop

private lemma continuous_charAvg_centered (u : Fin K → ℝ) :
    Continuous fun q : (Fin K → ℝ) × ℝ ↦ charAvg q.1 (centered q.1 u) (realToEuclidean q.2) := by
  simp only [charAvg_centered]
  fun_prop

private lemma summable_norm_realToEuclidean_sq {b : ℕ → ℝ} (hb : Summable fun j ↦ b j ^ 2) :
    Summable fun j ↦ ‖realToEuclidean (b j)‖ ^ 2 := by
  simpa only [norm_realToEuclidean, sq_abs] using hb

private lemma multipliable_charAvg_centered {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (u : Fin K → ℝ) {b : ℕ → ℝ}
    (hb : Summable fun j ↦ b j ^ 2) : Multipliable fun j ↦ charAvg p (centered p u) (realToEuclidean (b j)) := by
  have h := multipliable_bridgeJumpCharFun hp0 hp1 (fun k ↦ realToEuclidean (u k)) (summable_norm_realToEuclidean_sq hb)
  simpa only [← map_sub, sum_smul_realToEuclidean, charAvg, centered] using h

private lemma norm_bridgeJumpCharFunReal_le_one {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (u : Fin K → ℝ) (a s : ℝ) {b : ℕ → ℝ}
    (hb : Summable fun j ↦ b j ^ 2) : ‖bridgeJumpCharFunReal p u a s b‖ ≤ 1 := by
  rw [← bridgeJumpCharFun_realToEuclidean]
  exact le_of_tendsto' (tendsto_mul_prod_range_bridgeJumpCharFun hp0 hp1 (fun k ↦ realToEuclidean (u k)) (realToEuclidean a)
    (Matrix.of fun _ _ ↦ s) (summable_norm_realToEuclidean_sq hb)).norm fun n ↦ norm_partialCharFun_le_one hp0 hp1 _ n _ _ _

/-! ### Replacement of the small jumps by a Gaussian factor -/

/-- The characteristic function in which the jumps of rank at least `J` are replaced by a Gaussian
factor of the same variance; `m` is the total mass `s² + ∑ b_j²`. -/
private noncomputable def headCharFun (p u : Fin K → ℝ) (a m : ℝ) (b : ℕ → ℝ) (J : ℕ) : ℂ :=
  Complex.exp (Complex.I * (((∑ k, p k * u k) * a : ℝ) : ℂ)) *
    ((∏ j ∈ Finset.range J, charAvg p (centered p u) (realToEuclidean (b j))) *
      Complex.exp ((-(1 / 2) * (variance p u * (m - ∑ j ∈ Finset.range J, b j ^ 2)) : ℝ) : ℂ))

private lemma dist_headCharFun_le {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (u : Fin K → ℝ) (a s : ℝ) {b : ℕ → ℝ}
    (ha : Antitone fun j ↦ |b j|) {N : ℕ} (hN : ∀ j ≥ N, b j = 0) {R L δ : ℝ} (hR : s ^ 2 + ∑' j, b j ^ 2 ≤ R)
    (hL : ∑ k, ‖centered p u k‖ ≤ L) (J : ℕ) (hδ0 : 0 ≤ δ) (hδ : R / ((J : ℝ) + 1) ≤ δ ^ 2) (hLδ : L * δ ≤ 1) :
    dist (bridgeJumpCharFunReal p u a s b) (headCharFun p u a (s ^ 2 + ∑' j, b j ^ 2) b J) ≤ 4 * L ^ 3 * δ * R := by
  have hM0 : 0 ≤ ∑ k, ‖centered p u k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  have hb0 : 0 ≤ ∑' j, b j ^ 2 := tsum_nonneg fun j ↦ sq_nonneg _
  have hR0 : 0 ≤ R := (add_nonneg (sq_nonneg s) hb0).trans hR
  have hmain := norm_tprod_sub_le hp0 hp1 (centered p u) (sum_smul_centered hp1 u) (fun j ↦ realToEuclidean (b j)) (N := N)
    (fun j hj ↦ by simp only [hN j hj, map_zero]) (by simpa only [norm_realToEuclidean] using ha) (S := R)
    (by simp only [norm_realToEuclidean, sq_abs]; linarith [sq_nonneg s]) J hδ0 hδ
    ((mul_le_mul_of_nonneg_right hL hδ0).trans hLδ)
  simp only [charQuad_centered, tsum_mul_left, ← Finset.mul_sum, ← mul_sub] at hmain
  have hexp : Complex.exp ((-(1 / 2) * (variance p u * (s ^ 2 + ∑' j, b j ^ 2 - ∑ j ∈ Finset.range J, b j ^ 2)) : ℝ) : ℂ) =
      Complex.exp ((-(1 / 2) * (s ^ 2 * variance p u) : ℝ) : ℂ) *
        Complex.exp ((-(1 / 2) * (variance p u * (∑' j, b j ^ 2 - ∑ j ∈ Finset.range J, b j ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.exp_add, ← Complex.ofReal_add]
    congr 2
    ring
  have hgauss : ‖Complex.exp ((-(1 / 2) * (s ^ 2 * variance p u) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    linarith [mul_nonneg (sq_nonneg s) (variance_nonneg hp0 u)]
  rw [dist_eq_norm, bridgeJumpCharFunReal_eq, headCharFun, hexp]
  have hfac (x y z w v : ℂ) : x * y * z - x * (w * (y * v)) = x * (y * (z - w * v)) := by ring
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hgauss).trans (hmain.trans ?_)
  gcongr

/-- Continuity of the characteristic function for sorted finite families of jumps that converge
termwise, if the total masses converge. -/
private lemma tendsto_bridgeJumpCharFunReal_of_sorted {u : Fin K → ℝ} {p : ℕ → Fin K → ℝ} {q : Fin K → ℝ} {a s : ℕ → ℝ} {b : ℕ → ℕ → ℝ}
    {a₀ r : ℝ} {c : ℕ → ℝ} (hp0 : ∀ n k, 0 ≤ p n k) (hp1 : ∀ n, ∑ k, p n k = 1) (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1)
    (hb : ∀ n, Antitone fun j ↦ |b n j|) (hf : ∀ n, ∃ N, ∀ j ≥ N, b n j = 0) (hc : Summable fun j ↦ c j ^ 2)
    (hp : Tendsto p atTop (𝓝 q)) (ha : Tendsto a atTop (𝓝 a₀)) (hbc : ∀ j, Tendsto (fun n ↦ b n j) atTop (𝓝 (c j)))
    (hm : Tendsto (fun n ↦ s n ^ 2 + ∑' j, b n j ^ 2) atTop (𝓝 (r ^ 2 + ∑' j, c j ^ 2))) :
    Tendsto (fun n ↦ bridgeJumpCharFunReal (p n) u (a n) (s n) (b n)) atTop (𝓝 (bridgeJumpCharFunReal q u a₀ r c)) := by
  set R : ℝ := r ^ 2 + ∑' j, c j ^ 2 + 1 with hRdef
  have hR0 : 0 ≤ R := by
    have : 0 ≤ ∑' j, c j ^ 2 := tsum_nonneg fun j ↦ sq_nonneg _
    positivity
  have hRev : ∀ᶠ n in atTop, s n ^ 2 + ∑' j, b n j ^ 2 ≤ R := hm.eventually (Iic_mem_nhds (lt_add_one _))
  set L : ℝ := ∑ k, ‖centered q u k‖ + 1
  have hLev : ∀ᶠ n in atTop, ∑ k, ‖centered (p n) u k‖ ≤ L := by
    have h : Tendsto (fun n ↦ ∑ k, ‖centered (p n) u k‖) atTop (𝓝 (∑ k, ‖centered q u k‖)) :=
      tendsto_finsetSum _ fun k _ ↦ (((continuous_centered u k).tendsto q).comp hp).norm
    exact h.eventually (Iic_mem_nhds (lt_add_one _))
  set δ : ℕ → ℝ := fun J ↦ √(R / ((J : ℝ) + 1))
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h : Tendsto (fun J : ℕ ↦ R / ((J : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h.sqrt
  have hdrift : Tendsto (fun n ↦ Complex.exp (Complex.I * (((∑ k, p n k * u k) * a n : ℝ) : ℂ))) atTop
      (𝓝 (Complex.exp (Complex.I * (((∑ k, q k * u k) * a₀ : ℝ) : ℂ)))) := by
    have h : Tendsto (fun n ↦ ∑ k, p n k * u k) atTop (𝓝 (∑ k, q k * u k)) :=
      tendsto_finsetSum _ fun k _ ↦ ((tendsto_pi_nhds.1 hp) k).mul_const _
    exact (Complex.continuous_exp.tendsto _).comp (((Complex.continuous_ofReal.tendsto _).comp (h.mul ha)).const_mul _)
  refine tendsto_of_uniform_tail _ (fun n J ↦ headCharFun (p n) u (a n) (s n ^ 2 + ∑' j, b n j ^ 2) (b n) J)
    (fun J ↦ headCharFun q u a₀ (r ^ 2 + ∑' j, c j ^ 2) c J) _ (fun J ↦ 4 * L ^ 3 * δ J * R) ?_ (fun J ↦ ?_) ?_ ?_
  · simpa using (hδ_lim.const_mul (4 * L ^ 3)).mul_const R
  · refine hdrift.mul (Tendsto.mul ?_ ?_)
    · exact tendsto_finsetProd _ fun j _ ↦ ((continuous_charAvg_centered u).tendsto (q, c j)).comp (hp.prodMk_nhds (hbc j))
    · refine (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp (Tendsto.const_mul _ ?_))
      exact (((continuous_variance u).tendsto q).comp hp).mul (hm.sub (tendsto_finsetSum _ fun j _ ↦ (hbc j).pow 2))
  · have h1 := (multipliable_charAvg_centered hq0 hq1 u hc).hasProd.tendsto_prod_nat
    have h2 := ((hc.hasSum.tendsto_sum_nat.const_sub (r ^ 2 + ∑' j, c j ^ 2)).const_mul (variance q u)).const_mul (-(1 / 2))
    have h3 := (h1.mul ((Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp h2))).const_mul
      (Complex.exp (Complex.I * (((∑ k, q k * u k) * a₀ : ℝ) : ℂ)))
    have h4 : bridgeJumpCharFunReal q u a₀ r c = Complex.exp (Complex.I * (((∑ k, q k * u k) * a₀ : ℝ) : ℂ)) *
        ((∏' j, charAvg q (centered q u) (realToEuclidean (c j))) *
          Complex.exp ((-(1 / 2) * (variance q u * (r ^ 2 + ∑' j, c j ^ 2 - ∑' j, c j ^ 2)) : ℝ) : ℂ)) := by
      rw [bridgeJumpCharFunReal_eq, add_sub_cancel_right, mul_comm (variance q u)]
      ring
    rw [h4]
    exact h3
  · have hLδ : ∀ᶠ J in atTop, L * δ J ≤ 1 := by
      have h := hδ_lim.const_mul L
      rw [mul_zero] at h
      exact h.eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [hLδ] with J hJ
    filter_upwards [hRev, hLev] with n hn hn'
    obtain ⟨N, hN⟩ := hf n
    exact dist_headCharFun_le (hp0 n) (hp1 n) u (a n) (s n) (hb n) hN hn hn' J (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity)).ge hJ

/-! ### The transform as a function of the directing pair -/

open Classical in
/-- The characteristic function of the increments, as a function of `a` and of the measure
`s² δ_0 + ∑_j b_j² δ_{b_j}`, computed with any coefficients `s` and `b` that represent the measure.
It is `0` for the measures that are not of this form. -/
private noncomputable def transform (u p : Fin K → ℝ) (z : ℝ × FiniteMeasure ℝ) : ℂ :=
  if h : z.2 ∈ JumpClosure.bridgeJumpMeasureSet then bridgeJumpCharFunReal p u z.1 h.choose h.choose_spec.choose else 0

private lemma transform_eq {p : Fin K → ℝ} (hp1 : ∑ k, p k = 1) (u : Fin K → ℝ) {z : ℝ × FiniteMeasure ℝ} {s : ℝ} {b : ℕ → ℝ}
    (hb : Summable fun j ↦ b j ^ 2) (hz : (z.2 : Measure ℝ) = bridgeJumpMeasure s b) :
    transform u p z = bridgeJumpCharFunReal p u z.1 s b := by
  have h : z.2 ∈ JumpClosure.bridgeJumpMeasureSet := ⟨s, b, hb, hz⟩
  have h' := h.choose_spec.choose_spec
  rw [transform, dite_eq_left h]
  exact bridgeJumpCharFunReal_eq_of_bridgeJumpMeasure_eq hp1 h'.1 hb rfl (h'.2.symm.trans hz)

private lemma norm_transform_le_one {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (u : Fin K → ℝ) (z : ℝ × FiniteMeasure ℝ) :
    ‖transform u p z‖ ≤ 1 := by
  by_cases h : z.2 ∈ JumpClosure.bridgeJumpMeasureSet
  · obtain ⟨s, b, hb, hz⟩ := h
    rw [transform_eq hp1 u hb hz]
    exact norm_bridgeJumpCharFunReal_le_one hp0 hp1 u _ _ hb
  · rw [transform, dite_eq_right h, norm_zero]
    exact zero_le_one

private lemma tendsto_transform (u : Fin K → ℝ) {p : ℕ → Fin K → ℝ} {q : Fin K → ℝ} {z : ℕ → ℝ × FiniteMeasure ℝ} {w : ℝ × FiniteMeasure ℝ}
    (hp0 : ∀ n k, 0 ≤ p n k) (hp1 : ∀ n, ∑ k, p n k = 1) (hz : ∀ n, (z n).2 ∈ JumpClosure.bridgeJumpMeasureSet) (hp : Tendsto p atTop (𝓝 q))
    (hzw : Tendsto z atTop (𝓝 w)) : Tendsto (fun n ↦ transform u (p n) (z n)) atTop (𝓝 (transform u q w)) := by
  have : TopologicalSpace.MetrizableSpace (FiniteMeasure ℝ) := Kallenberg.Internal.VagueConvergence.metrizableSpace_finiteMeasure
  let _ : MetricSpace (FiniteMeasure ℝ) := TopologicalSpace.metrizableSpaceMetric (FiniteMeasure ℝ)
  have hq0 (k : Fin K) : 0 ≤ q k := ge_of_tendsto' ((tendsto_pi_nhds.1 hp) k) fun n ↦ hp0 n k
  have hq1 : ∑ k, q k = 1 := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun k _ ↦ (tendsto_pi_nhds.1 hp) k) ?_
    simp only [hp1, tendsto_const_nhds]
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  -- finite sorted families of jumps, close to the given pairs along the subsequence
  have happ (n : ℕ) : ∃ (s : ℝ) (b : ℕ → ℝ), (Antitone fun j ↦ |b j|) ∧ (∃ N, ∀ j ≥ N, b j = 0) ∧
      dist (bridgeJumpMeasure s b).finiteVersion (z (ns n)).2 < 1 / ((n : ℝ) + 1) ∧
        dist (transform u (p (ns n)) (z (ns n))) (bridgeJumpCharFunReal (p (ns n)) u (z (ns n)).1 s b) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨s, b, hb, hsb⟩ := hz (ns n)
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := AtomTruncation.exists_sortedTruncation_tendsto (hp0 (ns n)) (hp1 (ns n)) u (z (ns n)).1 s b hb
    have hν : (bridgeJumpMeasure s b).finiteVersion = (z (ns n)).2 :=
      Subtype.ext ((coe_finiteVersion_bridgeJumpMeasure s hb).trans hsb.symm)
    rw [hν] at hc3
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨i, hi1, hi2⟩ := ((Metric.tendsto_nhds.1 hc3 _ hε).and (Metric.tendsto_nhds.1 hc4 _ hε)).exists
    refine ⟨s, c i, hc1 i, ⟨i, fun j hj ↦ hc2 i j hj⟩, hi1, ?_⟩
    rw [transform_eq (hp1 (ns n)) u hb hsb, dist_comm]
    exact hi2
  choose s b hb hf hd1 hd2 using happ
  have hzns := hzw.comp hns
  have hlim : Tendsto (fun n ↦ (bridgeJumpMeasure (s n) (b n)).finiteVersion) atTop (𝓝 w.2) := by
    refine ((continuous_snd.tendsto w).comp hzns).congr_dist ?_
    refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hd1 n).le
  obtain ⟨φ, c, r, hφ, hc, hcs, hμ, hmass⟩ := JumpClosure.extract hb hf hlim
  refine ⟨φ, ?_⟩
  have hbs (n : ℕ) : Summable fun j ↦ b n j ^ 2 := by
    obtain ⟨N, hN⟩ := hf n
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
    rw [hN j (by simpa using hj)]
    simp
  have hm : Tendsto (fun n ↦ s n ^ 2 + ∑' j, b n j ^ 2) atTop (𝓝 (r ^ 2 + ∑' j, c j ^ 2)) := by
    rw [← hmass]
    refine Tendsto.congr (fun n ↦ coe_mass_finiteVersion_bridgeJumpMeasure (s n) (hbs n)) ?_
    exact (NNReal.continuous_coe.tendsto _).comp ((FiniteMeasure.continuous_mass.tendsto _).comp hlim)
  have hkey := tendsto_bridgeJumpCharFunReal_of_sorted (u := u) (fun n ↦ hp0 (ns (φ n))) (fun n ↦ hp1 (ns (φ n))) hq0 hq1
    (fun n ↦ hb (φ n)) (fun n ↦ hf (φ n)) hcs ((hp.comp hns).comp hφ.tendsto_atTop)
    (((continuous_fst.tendsto w).comp hzns).comp hφ.tendsto_atTop) hc (hm.comp hφ.tendsto_atTop)
  rw [transform_eq hq1 u hcs hμ]
  refine hkey.congr_dist ?_
  refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  rw [dist_comm]
  exact (hd2 (φ n)).le

private lemma measurable_transform {p : Fin K → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (u : Fin K → ℝ) : Measurable (transform u p) := by
  classical
  have : BorelSpace (FiniteMeasure ℝ) := Kallenberg.Internal.VagueConvergence.borelSpace_finiteMeasure
  have : SecondCountableTopology (FiniteMeasure ℝ) := Kallenberg.Internal.VagueConvergence.secondCountableTopology_finiteMeasure
  have : TopologicalSpace.MetrizableSpace (FiniteMeasure ℝ) := Kallenberg.Internal.VagueConvergence.metrizableSpace_finiteMeasure
  let S : Set (ℝ × FiniteMeasure ℝ) := Prod.snd ⁻¹' JumpClosure.bridgeJumpMeasureSet
  have hS : MeasurableSet S := (JumpClosure.closed.preimage continuous_snd).measurableSet
  have hcont : ContinuousOn (transform u p) S := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
    intro z w hzw
    exact tendsto_transform u (p := fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1) (fun n ↦ (z n).2) tendsto_const_nhds
      ((continuous_subtype_val.tendsto w).comp hzw)
  have h := hcont.measurable_piecewise (continuousOn_const (c := (0 : ℂ))) hS
  convert h using 1
  funext z
  by_cases hz : z ∈ S
  · rw [Set.piecewise_eq_of_mem _ _ _ hz]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hz, transform, dite_eq_right (show z.2 ∉ JumpClosure.bridgeJumpMeasureSet from hz)]

/-- The scalar characteristic function `bridgeJumpCharFunReal p u a s b` of the increments of a
process directed by `(a, ν)`, with `ν = s² δ_0 + ∑_j b_j² δ_{b_j}`, is a function `F p (a, ν)` of
the weights and of the directing pair. For weights `p k ≥ 0` of sum `1`, the function `F p` is
measurable and bounded by `1`. The function `F` is sequentially continuous in the weights and in the
directing pair together, for the weak topology of the finite measures. -/
theorem exists_transform {K : ℕ} (u : Fin K → ℝ) :
    ∃ F : (Fin K → ℝ) → ℝ × FiniteMeasure ℝ → ℂ,
      (∀ p, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → Measurable (F p) ∧ (∀ z, ‖F p z‖ ≤ 1) ∧
        ∀ (a s : ℝ) (b : ℕ → ℝ), Summable (fun j ↦ b j ^ 2) →
          F p (a, (bridgeJumpMeasure s b).finiteVersion) = bridgeJumpCharFunReal p u a s b) ∧
      ∀ (p : ℕ → Fin K → ℝ) (q : Fin K → ℝ) (z : ℕ → ℝ × FiniteMeasure ℝ) (w : ℝ × FiniteMeasure ℝ),
        (∀ n i, 0 ≤ p n i) → (∀ n, ∑ i, p n i = 1) → (∀ n, (z n).2 ∈ JumpClosure.bridgeJumpMeasureSet) →
          Tendsto p atTop (𝓝 q) → Tendsto z atTop (𝓝 w) → Tendsto (fun n ↦ F (p n) (z n)) atTop (𝓝 (F q w)) := by
  refine ⟨transform u, fun p hp0 hp1 ↦ ⟨measurable_transform hp0 hp1 u, norm_transform_le_one hp0 hp1 u, fun a s b hb ↦ ?_⟩, ?_⟩
  · exact transform_eq hp1 u hb (coe_finiteVersion_bridgeJumpMeasure s hb)
  · intro p q z w hp0 hp1 hz hp hzw
    exact tendsto_transform u hp0 hp1 hz hp hzw

end Kallenberg.Internal.Exchangeability.TransformLimit
