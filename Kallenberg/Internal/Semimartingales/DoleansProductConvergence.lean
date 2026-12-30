/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.Semimartingales.FiniteVariationCovariation
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Kallenberg.Internal.Semimartingales.JumpSums
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths

/-! # Convergence of the product and special cases of the Doléans exponential

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SubstitutionRule`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Deterministic bounds on the factors of the Doléans exponential -/

/-- A Taylor bound for the exponential: for `|x| ≤ B`, `|e^x - 1 - x| ≤ x² e^B`. -/
private lemma abs_exp_sub_one_sub_id_le_bound {x B : ℝ} (hx : |x| ≤ B) :
    |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp B := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have hsum : (∑ m ∈ Finset.range 2, (x : ℂ) ^ m / (m.factorial : ℂ)) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h
  have hreal : ‖Complex.exp (x : ℂ) - (1 + x : ℂ)‖ = |Real.exp x - 1 - x| := by
    have : Complex.exp (x : ℂ) - (1 + x : ℂ) = ((Real.exp x - 1 - x : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have hnorm : ‖(x : ℂ)‖ = |x| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hreal, hnorm, sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (sq_nonneg x))

/-- For `|x| ≤ B`, the factor `(1 + x) e^{-x}` of the Doléans exponential is within `e^{2B} x²` of
`1`. -/
private lemma abs_doleansFactor_sub_one_le {x B : ℝ} (hx : |x| ≤ B) :
    |(1 + x) * Real.exp (-x) - 1| ≤ Real.exp (2 * B) * x ^ 2 := by
  have h1 : (1 + x) * Real.exp (-x) - 1 = Real.exp (-x) * (1 + x - Real.exp x) := by
    rw [mul_sub, mul_add, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h2 : |1 + x - Real.exp x| = |Real.exp x - 1 - x| := by
    rw [show 1 + x - Real.exp x = -(Real.exp x - 1 - x) by ring, abs_neg]
  rw [h2]
  have h3 := abs_exp_sub_one_sub_id_le_bound hx
  calc Real.exp (-x) * |Real.exp x - 1 - x|
      ≤ Real.exp (-x) * (x ^ 2 * Real.exp B) := by
        exact mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
    _ = (Real.exp (-x) * Real.exp B) * x ^ 2 := by ring
    _ = Real.exp (-x + B) * x ^ 2 := by rw [← Real.exp_add]
    _ ≤ Real.exp (2 * B) * x ^ 2 := by
        have hxle : -x + B ≤ 2 * B := by linarith [neg_le_abs x]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxle) (sq_nonneg x)

/-! ### The deterministic product of `1 + a` -/

private lemma finset_prod_one_add_eq_one_add_sum {α : Type*} [LinearOrder α] [DecidableEq α]
    (F : Finset α) (a : α → ℝ) :
    ∏ s ∈ F, (1 + a s) =
      1 + ∑ s ∈ F, (∏ r ∈ F.filter (fun r => r < s), (1 + a r)) * a s := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert m F hm IH =>
    have hm_notMem : m ∉ F := fun h => lt_irrefl m (hm m h)
    rw [Finset.prod_insert hm_notMem, Finset.sum_insert hm_notMem, IH]
    have hFilt_m : F.filter (fun r => r < m) = F := by
      ext r
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hr, -⟩; exact hr
      · intro hr; exact ⟨hr, hm r hr⟩
    have hterm_m : (∏ r ∈ (insert m F).filter (fun r => r < m), (1 + a r)) * a m =
        (∏ r ∈ F, (1 + a r)) * a m := by
      rw [Finset.filter_insert]
      simp [hFilt_m]
    have hterm_F : ∀ s ∈ F, (∏ r ∈ (insert m F).filter (fun r => r < s), (1 + a r)) * a s =
        (∏ r ∈ F.filter (fun r => r < s), (1 + a r)) * a s := by
      intro s hs
      have hnot : ¬ (m < s) := not_lt.mpr (le_of_lt (hm s hs))
      rw [Finset.filter_insert]
      simp [hnot]
    rw [Finset.sum_congr rfl hterm_F, hterm_m, IH]
    ring

private lemma abs_finset_prod_one_add_le_exp_sum {ι : Type*} (G : Finset ι) {f : ι → ℝ} :
    |∏ i ∈ G, (1 + f i)| ≤ Real.exp (∑ i ∈ G, |f i|) := by
  calc |∏ i ∈ G, (1 + f i)|
      = ∏ i ∈ G, |1 + f i| := Finset.abs_prod _ _
    _ ≤ ∏ i ∈ G, (1 + |f i|) := by
        refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
        calc |1 + f i| ≤ |(1 : ℝ)| + |f i| := abs_add_le _ _
          _ = 1 + |f i| := by rw [abs_one]
    _ ≤ Real.exp (∑ i ∈ G, |f i|) :=
        Real.prod_one_add_le_exp_sum G (fun i => abs_nonneg _)

private lemma abs_tprod_one_add_le_exp_tsum {ι : Type*} {f : ι → ℝ}
    (hf : Summable fun i => |f i|) :
    |∏' i, (1 + f i)| ≤ Real.exp (∑' i, |f i|) := by
  have hfsum : Summable f := by
    have hnorm : Summable fun i => ‖f i‖ := by simpa only [Real.norm_eq_abs] using hf
    exact hnorm.of_norm
  have hM : Multipliable fun i => 1 + f i := Real.multipliable_one_add_of_summable hfsum
  have hF : ∀ F : Finset ι, |∏ i ∈ F, (1 + f i)| ≤ Real.exp (∑' i, |f i|) := by
    intro F
    refine (abs_finset_prod_one_add_le_exp_sum F).trans ?_
    exact Real.exp_le_exp.mpr (hf.sum_le_tsum F (fun i _ => abs_nonneg _))
  have hlim : Tendsto (fun F : Finset ι => ‖∏ i ∈ F, (1 + f i)‖) atTop
      (𝓝 ‖∏' i, (1 + f i)‖) := by
    have h := hM.hasProd.norm
    simp only [SummationFilter.unconditional_filter] at h
    simpa only [← norm_prod] using h
  have := le_of_tendsto hlim (Filter.Eventually.of_forall fun F => by
    simpa only [Real.norm_eq_abs] using hF F)
  simpa only [Real.norm_eq_abs] using this

private lemma tprod_Iic_eq_tprod_ite_le {a : ℝ≥0 → ℝ} {r T : ℝ≥0} (hrT : r ≤ T) :
    (∏' s : Set.Iic r, (1 + a s)) =
      ∏' s : Set.Iic T, (1 + if (s : ℝ≥0) ≤ r then a s else 0) := by
  rw [tprod_subtype (Set.Iic r) (fun s => 1 + a s),
    tprod_subtype (Set.Iic T) (fun s => 1 + if (s : ℝ≥0) ≤ r then a s else 0)]
  refine tprod_congr fun s => ?_
  by_cases hs : s ≤ r
  · have hsT : s ≤ T := le_trans hs hrT
    rw [Set.mulIndicator_of_mem (show s ∈ Set.Iic r from hs),
      Set.mulIndicator_of_mem (show s ∈ Set.Iic T from hsT), ite_eq_left hs]
  · have hs' : s ∉ Set.Iic r := by simpa using hs
    rw [Set.mulIndicator_of_notMem hs']
    by_cases hsT : s ≤ T
    · rw [Set.mulIndicator_of_mem (show s ∈ Set.Iic T from hsT), ite_eq_right hs, add_zero]
    · have hsT' : s ∉ Set.Iic T := by simpa using hsT
      rw [Set.mulIndicator_of_notMem hsT']

private lemma tprod_Iio_eq_tprod_ite_lt {a : ℝ≥0 → ℝ} {t T : ℝ≥0} (htT : t ≤ T) :
    (∏' s : Set.Iio t, (1 + a s)) =
      ∏' s : Set.Iic T, (1 + if (s : ℝ≥0) < t then a s else 0) := by
  rw [tprod_subtype (Set.Iio t) (fun s => 1 + a s),
    tprod_subtype (Set.Iic T) (fun s => 1 + if (s : ℝ≥0) < t then a s else 0)]
  refine tprod_congr fun s => ?_
  by_cases hs : s < t
  · have hsT : s ≤ T := le_trans hs.le htT
    rw [Set.mulIndicator_of_mem (show s ∈ Set.Iio t from hs),
      Set.mulIndicator_of_mem (show s ∈ Set.Iic T from hsT), ite_eq_left hs]
  · have hs' : s ∉ Set.Iio t := by simpa using hs
    rw [Set.mulIndicator_of_notMem hs']
    by_cases hsT : s ≤ T
    · rw [Set.mulIndicator_of_mem (show s ∈ Set.Iic T from hsT), ite_eq_right hs, add_zero]
    · have hsT' : s ∉ Set.Iic T := by simpa using hsT
      rw [Set.mulIndicator_of_notMem hsT']

private lemma tprod_Iic_eq_one_add_tsum {a : ℝ≥0 → ℝ}
    (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a s|) (t : ℝ≥0) :
    (∏' s : Set.Iic t, (1 + a s)) =
      1 + ∑' s : Set.Iic t,
        (∏' r : Set.Iio (s : ℝ≥0), (1 + a r)) * a (s : ℝ≥0) := by
  classical
  let I := Set.Iic t
  let W : ℝ≥0 → ℝ := fun s => ∏' r : Set.Iio s, (1 + a r)
  let term : Finset I → I → ℝ := fun F s =>
    (if s ∈ F then (∏ r ∈ F.filter (fun r : I => (r : ℝ≥0) < (s : ℝ≥0)), (1 + a (r : ℝ≥0))) else 0) * a (s : ℝ≥0)
  have hsum_abs : Summable fun s : I => |a (s : ℝ≥0)| := ha t
  let K := Real.exp (∑' s : I, |a (s : ℝ≥0)|)
  -- Bound on `term`
  have hbound : ∀ (F : Finset I) (s : I), ‖term F s‖ ≤ K * |a (s : ℝ≥0)| := by
    intro F s
    by_cases hs : s ∈ F
    · simp only [term, ite_eq_left hs, norm_mul, Real.norm_eq_abs]
      gcongr
      calc |∏ r ∈ F.filter (fun r : I => (r : ℝ≥0) < (s : ℝ≥0)), (1 + a (r : ℝ≥0))|
          ≤ Real.exp (∑ r ∈ F.filter (fun r : I => (r : ℝ≥0) < (s : ℝ≥0)), |a (r : ℝ≥0)|) :=
            abs_finset_prod_one_add_le_exp_sum _
        _ ≤ Real.exp (∑' r : I, |a (r : ℝ≥0)|) :=
            Real.exp_le_exp.mpr (hsum_abs.sum_le_tsum _ (fun i _ => abs_nonneg _))
    · simp only [term, ite_eq_right hs, zero_mul, norm_zero]
      positivity
  -- Pointwise convergence of `term · s`
  have hpoint : ∀ s : I, Tendsto (fun F : Finset I => term F s) atTop (𝓝 (W (s : ℝ≥0) * a (s : ℝ≥0))) := by
    intro s
    let bs : I → ℝ := fun r => if r < s then a (r : ℝ≥0) else 0
    have hsum_bs : Summable fun r : I => |bs r| := by
      refine Summable.of_nonneg_of_le (fun r => abs_nonneg _) (fun r => ?_) hsum_abs
      by_cases hr : r < s
      · simp [bs, hr]
      · simp [bs, hr]
    have hsum_bs' : Summable bs := by
      have hnorm : Summable fun r : I => ‖bs r‖ := by simpa only [Real.norm_eq_abs] using hsum_bs
      exact hnorm.of_norm
    have hMb : Multipliable fun r : I => 1 + bs r := Real.multipliable_one_add_of_summable hsum_bs'
    have hprod_bs : Tendsto (fun F : Finset I => ∏ r ∈ F, (1 + bs r)) atTop
        (𝓝 (∏' r : I, (1 + bs r))) := by
      have h := hMb.hasProd
      simpa only [HasProd, SummationFilter.unconditional_filter] using h
    have hW_bs : (∏' r : I, (1 + bs r)) = W (s : ℝ≥0) := by
      have h := tprod_Iio_eq_tprod_ite_lt (a := a) (t := (s : ℝ≥0)) (T := t) s.2
      refine Eq.trans ?_ h.symm
      refine tprod_congr fun r => ?_
      simp only [bs, Subtype.coe_lt_coe, I]
    have hprod_bs' : Tendsto (fun F : Finset I => ∏ r ∈ F, (1 + bs r)) atTop
        (𝓝 (W (s : ℝ≥0))) := by
      rwa [hW_bs] at hprod_bs
    have hmem : ∀ᶠ F : Finset I in atTop, s ∈ F :=
      eventually_atTop.2 ⟨{s}, fun F hF => Finset.singleton_subset_iff.mp hF⟩
    have hPeq : ∀ F : Finset I,
        (∏ r ∈ F.filter (fun r : I => (r : ℝ≥0) < (s : ℝ≥0)), (1 + a (r : ℝ≥0))) =
          ∏ r ∈ F, (1 + bs r) := by
      intro F
      have h1 : (∏ r ∈ F.filter (fun r : I => (r : ℝ≥0) < (s : ℝ≥0)), (1 + bs r)) =
          ∏ r ∈ F.filter (fun r : I => (r : ℝ≥0) < (s : ℝ≥0)), (1 + a (r : ℝ≥0)) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hr' : r < s := (Subtype.coe_lt_coe).mp (Finset.mem_filter.mp hr).2
        simp [bs, hr']
      have h2 : (∏ r ∈ F.filter (fun r : I => ¬ ((r : ℝ≥0) < (s : ℝ≥0))), (1 + bs r)) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have hr' : ¬ r < s := fun h => (Finset.mem_filter.mp hr).2 (Subtype.coe_lt_coe.mpr h)
        simp [bs, hr']
      rw [← Finset.prod_filter_mul_prod_filter_not F (fun r : I => (r : ℝ≥0) < (s : ℝ≥0)), h1, h2, mul_one]
    refine (hprod_bs'.mul_const (a (s : ℝ≥0))).congr' ?_
    filter_upwards [hmem] with F hF
    simp only [term, ite_eq_left hF, hPeq F]
  have hTannery := tendsto_tsum_of_dominated_convergence
    (f := fun (F : Finset I) (s : I) => term F s)
    (g := fun (s : I) => W (s : ℝ≥0) * a (s : ℝ≥0))
    (bound := fun s : I => K * |a (s : ℝ≥0)|)
    (hsum_abs.mul_left K) hpoint (Filter.Eventually.of_forall hbound)
  -- Identify the finite sums
  have hfin : ∀ F : Finset I, (∑' s : I, term F s) =
      ∑ s ∈ F, (∏ r ∈ F.filter (fun r : I => (r : ℝ≥0) < (s : ℝ≥0)), (1 + a (r : ℝ≥0))) * a (s : ℝ≥0) := by
    intro F
    have hsupp : Function.support (fun s : I => term F s) ⊆ (F : Set I) := by
      intro s hs
      by_contra h
      apply hs
      simp only [term, ite_eq_right (by simpa using h), zero_mul]
    rw [← tsum_subtype_eq_of_support_subset hsupp,
      Finset.tsum_subtype' F (fun s : I => term F s)]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [term, ite_eq_left hs]
  have hprod_lim : Tendsto (fun F : Finset I => ∏ s ∈ F, (1 + a (s : ℝ≥0))) atTop
      (𝓝 (∏' s : I, (1 + a (s : ℝ≥0)))) := by
    have hsumA : Summable fun s : I => a (s : ℝ≥0) := by
      have hnorm : Summable fun s : I => ‖a (s : ℝ≥0)‖ := by
        simpa only [Real.norm_eq_abs] using hsum_abs
      exact hnorm.of_norm
    have hM := Real.multipliable_one_add_of_summable hsumA
    have h := hM.hasProd
    simpa only [HasProd, SummationFilter.unconditional_filter] using h
  have hlim1 : Tendsto (fun F : Finset I => 1 + ∑' s : I, term F s) atTop
      (𝓝 (∏' s : I, (1 + a (s : ℝ≥0)))) := by
    refine hprod_lim.congr' ?_
    filter_upwards with F
    rw [hfin F, finset_prod_one_add_eq_one_add_sum F (fun s : I => a (s : ℝ≥0))]
    congr 1
  have hlim2 : Tendsto (fun F : Finset I => 1 + ∑' s : I, term F s) atTop
      (𝓝 (1 + ∑' s : I, W (s : ℝ≥0) * a (s : ℝ≥0))) :=
    tendsto_const_nhds.add hTannery
  have heq : (∏' s : I, (1 + a (s : ℝ≥0))) = 1 + ∑' s : I, W (s : ℝ≥0) * a (s : ℝ≥0) :=
    tendsto_nhds_unique hlim1 hlim2
  simpa only [I, W] using heq

private lemma isRightContinuous_tprod_Iic {a : ℝ≥0 → ℝ}
    (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a s|) :
    IsRightContinuous (fun t : ℝ≥0 => ∏' s : Set.Iic t, (1 + a s)) := by
  intro t
  let T : ℝ≥0 := t + 1
  let V : ℝ≥0 → ℝ := fun r =>
    ∏' s : Set.Iic T, (1 + if (s : ℝ≥0) ≤ r then a (s : ℝ≥0) else 0)
  have hV_eq_U : ∀ r : ℝ≥0, r ≤ T → V r = ∏' s : Set.Iic r, (1 + a s) := by
    intro r hr
    exact (tprod_Iic_eq_tprod_ite_le (a := a) hr).symm
  have hsum_bound : Summable fun s : Set.Iic T => |a (s : ℝ≥0)| := ha T
  have hpoint : ∀ s : Set.Iic T,
      Tendsto (fun r : ℝ≥0 => if (s : ℝ≥0) ≤ r then a (s : ℝ≥0) else 0)
        (𝓝[>] t) (𝓝 (if (s : ℝ≥0) ≤ t then a (s : ℝ≥0) else 0)) := by
    intro s
    by_cases hs : (s : ℝ≥0) ≤ t
    · rw [ite_eq_left hs]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (s : ℝ≥0) ≤ r := le_trans hs (le_of_lt hr)
      simp only [ite_eq_left hr']
    · rw [ite_eq_right hs]
      have hgt : t < (s : ℝ≥0) := lt_of_not_ge hs
      have hzero : Tendsto (fun _ : ℝ≥0 => (0 : ℝ)) (𝓝[>] t) (𝓝 (0 : ℝ)) := tendsto_const_nhds
      refine hzero.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hgt)] with r hr
      have hnr : ¬ ((s : ℝ≥0) ≤ r) := not_le.mpr hr
      simp only [ite_eq_right hnr]
  have hbound : ∀ᶠ r : ℝ≥0 in 𝓝[>] t, ∀ s : Set.Iic T,
      ‖(if (s : ℝ≥0) ≤ r then a (s : ℝ≥0) else 0)‖ ≤ |a (s : ℝ≥0)| := by
    refine Filter.Eventually.of_forall fun r s => ?_
    rw [Real.norm_eq_abs]
    split_ifs <;> simp
  have hVlim : Tendsto V (𝓝[>] t) (𝓝 (V t)) := by
    have h := tendsto_tprod_one_add_of_dominated_convergence
      (f := fun (r : ℝ≥0) (s : Set.Iic T) => if (s : ℝ≥0) ≤ r then a (s : ℝ≥0) else 0)
      (g := fun (s : Set.Iic T) => if (s : ℝ≥0) ≤ t then a (s : ℝ≥0) else 0)
      (bound := fun (s : Set.Iic T) => |a (s : ℝ≥0)|)
      hsum_bound hpoint hbound
    simpa only [V] using h
  have hmemT : ∀ᶠ r : ℝ≥0 in 𝓝[>] t, r ≤ T := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))] with r hr
    exact le_of_lt hr
  have hUlim : Tendsto (fun r : ℝ≥0 => ∏' s : Set.Iic r, (1 + a s)) (𝓝[>] t)
      (𝓝 (∏' s : Set.Iic t, (1 + a s))) := by
    have h1 : Tendsto (fun r : ℝ≥0 => ∏' s : Set.Iic r, (1 + a s)) (𝓝[>] t) (𝓝 (V t)) :=
      hVlim.congr' (by
        filter_upwards [hmemT] with r hr
        exact (hV_eq_U r hr))
    have hVt : V t = ∏' s : Set.Iic t, (1 + a s) := hV_eq_U t (le_of_lt (lt_add_one t))
    rwa [hVt] at h1
  exact hUlim

private lemma tprod_Iic_zero_eq_one {a : ℝ≥0 → ℝ} (ha0 : a 0 = 0) :
    (∏' s : Set.Iic (0 : ℝ≥0), (1 + a s)) = 1 := by
  have hIic0 : Set.Iic (0 : ℝ≥0) = {0} := by ext s; simp
  rw [hIic0, tprod_singleton (0 : ℝ≥0) (fun s => 1 + a s), ha0, add_zero]

private lemma tprod_Iio_zero_eq_one (a : ℝ≥0 → ℝ) :
    (∏' s : Set.Iio (0 : ℝ≥0), (1 + a s)) = 1 := by
  have hIio0 : Set.Iio (0 : ℝ≥0) = ∅ := by ext s; simp
  rw [hIio0]
  exact tprod_empty

private lemma leftLim_tprod_Iic {a : ℝ≥0 → ℝ} (ha0 : a 0 = 0)
    (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a s|) (t : ℝ≥0) :
    Function.leftLim (fun r : ℝ≥0 => ∏' s : Set.Iic r, (1 + a s)) t =
      ∏' s : Set.Iio t, (1 + a s) := by
  by_cases ht0 : t = 0
  · subst t
    rw [leftLim_eq_of_isBot (f := fun r : ℝ≥0 => ∏' s : Set.Iic r, (1 + a s)) (a := 0)
      (fun b => (zero_le : (0 : ℝ≥0) ≤ b)), tprod_Iic_zero_eq_one ha0, tprod_Iio_zero_eq_one a]
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
    let T : ℝ≥0 := t + 1
    let V : ℝ≥0 → ℝ := fun r =>
      ∏' s : Set.Iic T, (1 + if (s : ℝ≥0) ≤ r then a (s : ℝ≥0) else 0)
    have hV_eq_U : ∀ r : ℝ≥0, r ≤ T → V r = ∏' s : Set.Iic r, (1 + a s) := by
      intro r hr
      exact (tprod_Iic_eq_tprod_ite_le (a := a) hr).symm
    have hsum_bound : Summable fun s : Set.Iic T => |a (s : ℝ≥0)| := ha T
    have hpoint : ∀ s : Set.Iic T,
        Tendsto (fun r : ℝ≥0 => if (s : ℝ≥0) ≤ r then a (s : ℝ≥0) else 0)
          (𝓝[<] t) (𝓝 (if (s : ℝ≥0) < t then a (s : ℝ≥0) else 0)) := by
      intro s
      by_cases hs : (s : ℝ≥0) < t
      · rw [ite_eq_left hs]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)] with r hr
        have hr' : (s : ℝ≥0) ≤ r := le_of_lt hr
        simp only [ite_eq_left hr']
      · rw [ite_eq_right hs]
        have hst : t ≤ (s : ℝ≥0) := le_of_not_gt hs
        have hzero : Tendsto (fun _ : ℝ≥0 => (0 : ℝ)) (𝓝[<] t) (𝓝 (0 : ℝ)) := tendsto_const_nhds
        refine hzero.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hnr : ¬ ((s : ℝ≥0) ≤ r) := not_le.mpr (lt_of_lt_of_le hr hst)
        simp only [ite_eq_right hnr]
    have hbound : ∀ᶠ r : ℝ≥0 in 𝓝[<] t, ∀ s : Set.Iic T,
        ‖(if (s : ℝ≥0) ≤ r then a (s : ℝ≥0) else 0)‖ ≤ |a (s : ℝ≥0)| := by
      refine Filter.Eventually.of_forall fun r s => ?_
      rw [Real.norm_eq_abs]
      split_ifs <;> simp
    have hVlim : Tendsto V (𝓝[<] t) (𝓝 (∏' s : Set.Iio t, (1 + a s))) := by
      have h := tendsto_tprod_one_add_of_dominated_convergence
        (f := fun (r : ℝ≥0) (s : Set.Iic T) => if (s : ℝ≥0) ≤ r then a (s : ℝ≥0) else 0)
        (g := fun (s : Set.Iic T) => if (s : ℝ≥0) < t then a (s : ℝ≥0) else 0)
        (bound := fun (s : Set.Iic T) => |a (s : ℝ≥0)|)
        hsum_bound hpoint hbound
      have hW : (∏' s : Set.Iic T, (1 + if (s : ℝ≥0) < t then a (s : ℝ≥0) else 0)) =
          ∏' s : Set.Iio t, (1 + a s) :=
        (tprod_Iio_eq_tprod_ite_lt (a := a) (le_of_lt (lt_add_one t))).symm
      rw [hW] at h
      simpa only [V] using h
    have hUlim : Tendsto (fun r : ℝ≥0 => ∏' s : Set.Iic r, (1 + a s)) (𝓝[<] t)
        (𝓝 (∏' s : Set.Iio t, (1 + a s))) :=
      hVlim.congr' (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact hV_eq_U r (le_trans (le_of_lt hr) (le_of_lt (lt_add_one t))))
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    exact leftLim_eq_of_tendsto hUlim

private lemma summable_abs_path_Iio {a : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hf : Summable fun u : Set.Iic t => |a u|) :
    Summable fun u : Set.Iio s => |a u| :=
  hf.comp_injective (Set.inclusion_injective (Set.Iio_subset_Iic hst))

private lemma tsum_Iio_le_tsum_Iic {a : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hf : Summable fun u : Set.Iic t => |a u|) :
    (∑' u : Set.Iio s, |a u|) ≤ ∑' u : Set.Iic t, |a u| :=
  Summable.tsum_le_tsum_of_inj (Set.inclusion (Set.Iio_subset_Iic hst)) (Set.inclusion_injective _)
    (fun _ _ ↦ abs_nonneg _) (fun _ ↦ le_rfl) (summable_abs_path_Iio hst hf) hf

private lemma locallyBoundedVariationOn_tprod_Iic {a : ℝ≥0 → ℝ}
    (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a s|) :
    LocallyBoundedVariationOn (fun t : ℝ≥0 => ∏' s : Set.Iic t, (1 + a s)) Set.univ := by
  let U : ℝ≥0 → ℝ := fun t => ∏' s : Set.Iic t, (1 + a s)
  let W : ℝ≥0 → ℝ := fun s => ∏' r : Set.Iio s, (1 + a r)
  let A : ℝ≥0 → ℝ := fun t => ∑' s : Set.Iic t, |a s|
  let K : ℝ≥0 → ℝ := fun t => Real.exp (A t)
  have hU : ∀ t, U t = 1 + ∑' s : Set.Iic t, W (s : ℝ≥0) * a (s : ℝ≥0) :=
    fun t => tprod_Iic_eq_one_add_tsum ha t
  have hW_bound : ∀ (t : ℝ≥0) (r : Set.Iic t), |W (r : ℝ≥0)| ≤ K t := by
    intro t r
    have hsum_io : Summable fun u : Set.Iio (r : ℝ≥0) => |a u| :=
      summable_abs_path_Iio r.2 (ha t)
    have h1 : |W (r : ℝ≥0)| ≤ Real.exp (∑' u : Set.Iio (r : ℝ≥0), |a u|) :=
      abs_tprod_one_add_le_exp_tsum hsum_io
    exact h1.trans (Real.exp_le_exp.mpr (tsum_Iio_le_tsum_Iic r.2 (ha t)))
  have hsum_g : ∀ t : ℝ≥0, Summable fun r : Set.Iic t => W (r : ℝ≥0) * a (r : ℝ≥0) := by
    intro t
    have hmajor : Summable fun r : Set.Iic t => K t * |a (r : ℝ≥0)| := (ha t).mul_left (K t)
    refine Summable.of_norm_bounded hmajor fun r => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hW_bound t r) (abs_nonneg _)
  have hsub : ∀ s t : ℝ≥0, s ≤ t → |U t - U s| ≤ K t * (A t - A s) := by
    intro s t hst
    have hdiff' := tsum_Iic_sub_Iic (f := fun r : ℝ≥0 => W r * a r) hst (hsum_g t)
    have hdiff : U t - U s = ∑' r : Set.Ioc s t, W (r : ℝ≥0) * a (r : ℝ≥0) := by
      rw [hU t, hU s]
      linarith [hdiff']
    rw [hdiff]
    have hsum_abs_ioc : Summable fun r : Set.Ioc s t => |a (r : ℝ≥0)| := by
      have hf_ind : Summable ((Set.Iic t).indicator (fun u : ℝ≥0 => |a u|)) :=
        summable_subtype_iff_indicator.mp (ha t)
      have h := hf_ind.subtype (fun u : ℝ≥0 => u ∈ Set.Ioc s t)
      refine h.congr fun u => ?_
      have huT : (u : ℝ≥0) ∈ Set.Iic t := u.2.2
      simp only [Function.comp_apply, Set.indicator_of_mem huT]
    have hsum_g_abs : Summable fun r : Set.Ioc s t => |W (r : ℝ≥0) * a (r : ℝ≥0)| := by
      refine Summable.of_nonneg_of_le (fun r => abs_nonneg _) (fun r => ?_) (hsum_abs_ioc.mul_left (K t))
      have hrT : (r : ℝ≥0) ∈ Set.Iic t := r.2.2
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hW_bound t ⟨(r : ℝ≥0), hrT⟩) (abs_nonneg _)
    have hsum_g_norm : Summable fun r : Set.Ioc s t => ‖W (r : ℝ≥0) * a (r : ℝ≥0)‖ := by
      simpa only [Real.norm_eq_abs] using hsum_g_abs
    calc |∑' r : Set.Ioc s t, W (r : ℝ≥0) * a (r : ℝ≥0)|
        = ‖∑' r : Set.Ioc s t, W (r : ℝ≥0) * a (r : ℝ≥0)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∑' r : Set.Ioc s t, ‖W (r : ℝ≥0) * a (r : ℝ≥0)‖ := norm_tsum_le_tsum_norm hsum_g_norm
      _ = ∑' r : Set.Ioc s t, |W (r : ℝ≥0) * a (r : ℝ≥0)| := by simp only [Real.norm_eq_abs]
      _ ≤ ∑' r : Set.Ioc s t, K t * |a (r : ℝ≥0)| := by
          refine Summable.tsum_le_tsum (fun r => ?_) hsum_g_abs (hsum_abs_ioc.mul_left (K t))
          have hrT : (r : ℝ≥0) ∈ Set.Iic t := r.2.2
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hW_bound t ⟨(r : ℝ≥0), hrT⟩) (abs_nonneg _)
      _ = K t * ∑' r : Set.Ioc s t, |a (r : ℝ≥0)| := by
          rw [tsum_mul_left]
      _ = K t * (A t - A s) := by
          dsimp only [A]
          rw [tsum_Iic_sub_Iic (f := fun r : ℝ≥0 => |a r|) hst (ha t)]
  have hfinal : ∀ s t : ℝ≥0, s ≤ t → |U t - U s| ≤ K t * A t - K s * A s := by
    intro s t hst
    have hnonneg_ioc : 0 ≤ ∑' r : Set.Ioc s t, |a (r : ℝ≥0)| :=
      tsum_nonneg fun r => abs_nonneg _
    have hA_le : A s ≤ A t := by
      have h := tsum_Iic_sub_Iic (f := fun r : ℝ≥0 => |a r|) hst (ha t)
      have hA : A t - A s = ∑' r : Set.Ioc s t, |a (r : ℝ≥0)| := by
        simpa only [A] using h
      linarith
    have hK_le : K s ≤ K t := Real.exp_le_exp.mpr hA_le
    have hAs_nonneg : 0 ≤ A s := tsum_nonneg fun r => abs_nonneg _
    calc |U t - U s| ≤ K t * (A t - A s) := hsub s t hst
      _ = K t * A t - K t * A s := by ring
      _ ≤ K t * A t - K s * A s := by
          have : K s * A s ≤ K t * A s := mul_le_mul_of_nonneg_right hK_le hAs_nonneg
          linarith
  exact locallyBoundedVariationOn_of_abs_sub_le (x := U) (g := fun t => K t * A t) hfinal

/-- If `a : ℝ≥0 → ℝ` vanishes at `0` and has absolutely summable jumps on every `[0, t]`, then
`U_t = ∏' s : Set.Iic t, (1 + a s)` is right-continuous, has left limits
`U_{t-} = ∏' s : Set.Iio t, (1 + a s)`, starts at `1`, has locally bounded variation, and satisfies
`U_t = 1 + ∑' s : Set.Iic t, U_{s-} a_s`. -/
theorem tprod_one_add_eq_one_add_tsum {a : ℝ≥0 → ℝ} (ha0 : a 0 = 0)
    (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a s|) :
    IsRightContinuous (fun t : ℝ≥0 => ∏' s : Set.Iic t, (1 + a s)) ∧
      (∀ t : ℝ≥0, Function.leftLim (fun r : ℝ≥0 => ∏' s : Set.Iic r, (1 + a s)) t =
        ∏' s : Set.Iio t, (1 + a s)) ∧
      (∏' s : Set.Iic (0 : ℝ≥0), (1 + a s)) = 1 ∧
      LocallyBoundedVariationOn (fun t : ℝ≥0 => ∏' s : Set.Iic t, (1 + a s)) Set.univ ∧
      ∀ t : ℝ≥0, (∏' s : Set.Iic t, (1 + a s)) = 1 +
        ∑' s : Set.Iic t,
          Function.leftLim (fun r : ℝ≥0 => ∏' u : Set.Iic r, (1 + a u)) (s : ℝ≥0) * a (s : ℝ≥0) := by
  refine ⟨isRightContinuous_tprod_Iic ha, leftLim_tprod_Iic ha0 ha, tprod_Iic_zero_eq_one ha0,
    locallyBoundedVariationOn_tprod_Iic ha, ?_⟩
  intro t
  rw [tprod_Iic_eq_one_add_tsum ha t]
  congr 1
  refine tsum_congr fun s => ?_
  rw [leftLim_tprod_Iic ha0 ha (s : ℝ≥0)]

/-! ### Almost surely regular paths of semi-martingales and the product of the Doléans factors -/

section Preliminaries

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For a cadlag path whose squared jumps are summable on every `[0, t]`, the Doléans factors
`(1 + Δx_s) e^{-Δx_s}` are summable at distance `1` from `1` and form a multipliable family. -/
private lemma summable_and_multipliable_doleansFactor_of_isCadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hsq : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => pathJump x (s : ℝ≥0) ^ 2) (t : ℝ≥0) :
    (Summable fun s : Set.Iic t =>
        |(1 + pathJump x (s : ℝ≥0)) * Real.exp (-pathJump x (s : ℝ≥0)) - 1|) ∧
      Multipliable fun s : Set.Iic t =>
        (1 + pathJump x (s : ℝ≥0)) * Real.exp (-pathJump x (s : ℝ≥0)) := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hx
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := t))).exists_norm_le
  have hC' : ∀ r ∈ Set.Icc (0 : ℝ≥0) t, |x r| ≤ C := fun r hr ↦ by
    simpa only [Real.norm_eq_abs] using hC (x r) ⟨r, hr, rfl⟩
  have hbound : ∀ s ∈ Set.Iic t, |pathJump x s| ≤ 2 * C :=
    abs_pathJump_le_of_isCadlag_of_bound hx hC'
  have hsumAbs : Summable fun s : Set.Iic t =>
      |(1 + pathJump x (s : ℝ≥0)) * Real.exp (-pathJump x (s : ℝ≥0)) - 1| := by
    refine Summable.of_nonneg_of_le
      (f := fun s : Set.Iic t => Real.exp (2 * (2 * C)) * pathJump x (s : ℝ≥0) ^ 2)
      (fun s => abs_nonneg _) (fun s => ?_) ((hsq t).mul_left _)
    exact abs_doleansFactor_sub_one_le (hbound (s : ℝ≥0) s.2)
  refine ⟨hsumAbs, ?_⟩
  have hsum : Summable fun s : Set.Iic t =>
      (1 + pathJump x (s : ℝ≥0)) * Real.exp (-pathJump x (s : ℝ≥0)) - 1 := by
    have hnorm : Summable fun s : Set.Iic t =>
        ‖(1 + pathJump x (s : ℝ≥0)) * Real.exp (-pathJump x (s : ℝ≥0)) - 1‖ := by
      simpa only [Real.norm_eq_abs] using hsumAbs
    exact hnorm.of_norm
  refine (Real.multipliable_one_add_of_summable hsum).congr fun s => ?_
  ring

end Preliminaries

/-! ### Almost sure convergence of the product -/

section DoleansExponential

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], after Theorem 20.8: almost surely, for all `t`, the product in the Doléans
exponential is absolutely convergent: the sum of the distances of the factors to `1` is finite, and
the product converges unconditionally. -/
theorem ae_multipliable_doleansExponential (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (Summable fun s : Set.Iic t ↦
        |(1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) * Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0)) - 1|) ∧
        Multipliable fun s : Set.Iic t ↦
          (1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) * Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0)) := by
  obtain ⟨Q, hQ⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hX hX).1
  filter_upwards [ae_isCadlag_of_isSemimartingale hX, ae_tsum_sq_pathJump_le h𝓕 hQ] with ω hcad hsq
  intro t
  exact summable_and_multipliable_doleansFactor_of_isCadlag hcad (fun t => (hsq t).1) t

/-- [kallenberg2021], after Theorem 20.8: if `ΔX_s = -1`, then the Doléans exponential is `0` at all
times `t ≥ s`. This holds for each `ω`. -/
theorem doleansExponential_eq_zero {Ω : Type*} {X Q : ℝ≥0 → Ω → ℝ} {ω : Ω} {s t : ℝ≥0} (hst : s ≤ t)
    (hs : pathJump (fun r ↦ X r ω) s = -1) : doleansExponential X Q t ω = 0 := by
  have hzero : (1 + pathJump (fun r ↦ X r ω) (⟨s, hst⟩ : Set.Iic t)) *
      Real.exp (-pathJump (fun r ↦ X r ω) (⟨s, hst⟩ : Set.Iic t)) = 0 := by
    simp [hs]
  rw [doleansExponential, tprod_of_exists_eq_zero ⟨⟨s, hst⟩, hzero⟩, mul_zero]

/-- [kallenberg2021], after Theorem 20.8: for a continuous semi-martingale,
`𝓔(X) = exp (X - [X] / 2)`. The process `Q = [X]` is also the one of Chapter 18, by
`isOptionalCovariation_iff_isSemimartingaleCovariation`. -/
theorem indistinguishable_doleansExponential_of_continuous (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    Indistinguishable P (doleansExponential X Q) fun t ω ↦ Real.exp (X t ω - Q t ω / 2) := by
  filter_upwards [hX, ae_pathJump_optionalCovariation h𝓕 hQ] with ω hcont hΔQ
  intro t
  have hΔX : ∀ s : ℝ≥0, pathJump (fun r ↦ X r ω) s = 0 := fun s => by
    rw [pathJump, (hcont.continuousWithinAt (s := Set.Iic s)).leftLim_eq, sub_self]
  have hΔQ0 : ∀ s : ℝ≥0, pathJump (fun r ↦ Q r ω) s = 0 := fun s => by
    rw [hΔQ s, hΔX s, zero_mul]
  have hsumQ : (∑' s : Set.Iic t, pathJump (fun r ↦ Q r ω) (s : ℝ≥0)) = 0 := by
    rw [tsum_congr (fun s : Set.Iic t => hΔQ0 (s : ℝ≥0))]
    simp
  have hfv : finiteVariationContinuousPart Q t ω = Q t ω := by
    simp only [finiteVariationContinuousPart, hsumQ, sub_zero]
  have hprod : (∏' s : Set.Iic t, (1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) *
      Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0))) = 1 := by
    simp only [hΔX, add_zero, one_mul, neg_zero, Real.exp_zero, tprod_one]
  simp only [doleansExponential, hfv, hprod, mul_one]

/-- [kallenberg2021], after Theorem 20.8: for a semi-martingale `A` of locally finite variation,
`𝓔(A)_t = exp (A^c_t) ∏_{s ≤ t} (1 + ΔA_s)`, and the product is absolutely convergent. -/
theorem indistinguishable_doleansExponential_of_hasLocallyFiniteVariation (h𝓕 : 𝓕.IsCompleteFor P) {A Q : ℝ≥0 → Ω → ℝ}
    (hA : HasLocallyFiniteVariation P A) (hQ : IsOptionalCovariation 𝓕 P A A Q) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (Summable fun s : Set.Iic t ↦ |pathJump (fun r ↦ A r ω) (s : ℝ≥0)|) ∧
      Multipliable fun s : Set.Iic t ↦ 1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0)) ∧
      Indistinguishable P (doleansExponential A Q) fun t ω ↦
        Real.exp (finiteVariationContinuousPart A t ω) * ∏' s : Set.Iic t, (1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0)) := by
  have hAsem : IsSemimartingale 𝓕 P A := (isSemimartingale_of_isOptionalCovariation hQ).1
  have hcad := ae_isCadlag_of_isSemimartingale hAsem
  have hQtsum := ae_optionalCovariation_eq_tsum h𝓕 hA hQ
  have hQjump := ae_pathJump_optionalCovariation h𝓕 hQ
  have hsumm_and_mult : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (Summable fun s : Set.Iic t ↦ |pathJump (fun r ↦ A r ω) (s : ℝ≥0)|) ∧
        Multipliable fun s : Set.Iic t ↦ 1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0) := by
    filter_upwards [hA, hcad] with ω hAω hcadω
    have hrc : IsRightContinuous fun t ↦ A t ω := hcadω.isRightContinuous
    intro t
    have hsumAbs : Summable fun s : Set.Iic t ↦ |pathJump (fun r ↦ A r ω) (s : ℝ≥0)| :=
      summable_abs_pathJump hAω hrc t
    refine ⟨hsumAbs, ?_⟩
    have hsum : Summable fun s : Set.Iic t ↦ pathJump (fun r ↦ A r ω) (s : ℝ≥0) := by
      have hnorm : Summable fun s : Set.Iic t ↦ ‖pathJump (fun r ↦ A r ω) (s : ℝ≥0)‖ := by
        simpa only [Real.norm_eq_abs] using hsumAbs
      exact hnorm.of_norm
    exact Real.multipliable_one_add_of_summable hsum
  refine ⟨hsumm_and_mult, ?_⟩
  filter_upwards [hA, hcad, hQtsum, hQjump] with ω hAω hcadω hQtsumω hQjumpω
  intro t
  have hrc : IsRightContinuous fun t ↦ A t ω := hcadω.isRightContinuous
  have hsumAbs : Summable fun s : Set.Iic t ↦ |pathJump (fun r ↦ A r ω) (s : ℝ≥0)| :=
    summable_abs_pathJump hAω hrc t
  have hsumA : Summable fun s : Set.Iic t ↦ pathJump (fun r ↦ A r ω) (s : ℝ≥0) := by
    have hnorm : Summable fun s : Set.Iic t ↦ ‖pathJump (fun r ↦ A r ω) (s : ℝ≥0)‖ := by
      simpa only [Real.norm_eq_abs] using hsumAbs
    exact hnorm.of_norm
  have hmult : Multipliable fun s : Set.Iic t ↦ 1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0) :=
    Real.multipliable_one_add_of_summable hsumA
  have hQeq : Q t ω = ∑' s : Set.Iic t,
      pathJump (fun r ↦ A r ω) (s : ℝ≥0) * pathJump (fun r ↦ A r ω) (s : ℝ≥0) :=
    (hQtsumω t).2
  have hsumQjump : (∑' s : Set.Iic t, pathJump (fun r ↦ Q r ω) (s : ℝ≥0)) =
      ∑' s : Set.Iic t,
        pathJump (fun r ↦ A r ω) (s : ℝ≥0) * pathJump (fun r ↦ A r ω) (s : ℝ≥0) :=
    tsum_congr fun s => hQjumpω (s : ℝ≥0)
  have hfvQ : finiteVariationContinuousPart Q t ω = 0 := by
    simp only [finiteVariationContinuousPart, hQeq, hsumQjump, sub_self]
  have hprodExp : (∏' s : Set.Iic t, Real.exp (-pathJump (fun r ↦ A r ω) (s : ℝ≥0))) =
      Real.exp (-∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) (s : ℝ≥0)) := by
    have h := (hsumA.hasSum.neg).rexp
    simpa only [Function.comp, Pi.neg_apply] using h.tprod_eq
  have hmultExp : Multipliable fun s : Set.Iic t ↦ Real.exp (-pathJump (fun r ↦ A r ω) (s : ℝ≥0)) :=
    (hsumA.hasSum.neg).rexp.multipliable.congr fun s => rfl
  have hprodMul : (∏' s : Set.Iic t, (1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0)) *
      Real.exp (-pathJump (fun r ↦ A r ω) (s : ℝ≥0))) =
      (∏' s : Set.Iic t, (1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0))) *
        (∏' s : Set.Iic t, Real.exp (-pathJump (fun r ↦ A r ω) (s : ℝ≥0))) :=
    Multipliable.tprod_mul hmult hmultExp
  have hmain : doleansExponential A Q t ω =
      Real.exp (A t ω - ∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) (s : ℝ≥0)) *
        ∏' s : Set.Iic t, (1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0)) := by
    calc
      doleansExponential A Q t ω
          = Real.exp (A t ω - 0 / 2) *
              ((∏' s : Set.Iic t, (1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0))) *
                (∏' s : Set.Iic t, Real.exp (-pathJump (fun r ↦ A r ω) (s : ℝ≥0)))) := by
                rw [doleansExponential, hfvQ, hprodMul]
      _ = Real.exp (A t ω) *
            (∏' s : Set.Iic t, (1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0))) *
              Real.exp (-∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) (s : ℝ≥0)) := by
                rw [hprodExp, zero_div, sub_zero]
                ring
      _ = (Real.exp (A t ω) * Real.exp (-∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) (s : ℝ≥0))) *
            (∏' s : Set.Iic t, (1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0))) := by
                ring
      _ = Real.exp (A t ω - ∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) (s : ℝ≥0)) *
            (∏' s : Set.Iic t, (1 + pathJump (fun r ↦ A r ω) (s : ℝ≥0))) := by
                rw [← Real.exp_add]
                congr 2
  rw [hmain]
  simp only [finiteVariationContinuousPart]

end DoleansExponential

end Kallenberg.Internal.Semimartingales
