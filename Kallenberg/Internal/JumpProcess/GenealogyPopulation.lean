/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.GenealogyPaths
public import Kallenberg.Internal.JumpProcess.GenealogyMarkov
public import Kallenberg.Internal.JumpProcess.BinarySplitting
public import Kallenberg.Internal.Markov.MarkovProperty
public import Mathlib.Data.Set.Card.Arithmetic

/-! # Auxiliary results ([kallenberg2021], 13.16 (iii))

The population of the genealogical construction is the critical, unit rate binary splitting process.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

private instance treePopulation_treeLaw_isProbabilityMeasure : IsProbabilityMeasure treeLaw := by
  change IsProbabilityMeasure (Measure.infinitePi fun _ : List Bool => pairLaw)
  infer_instance

/-! ### Basic measurability on `Tree` -/

private lemma measurable_treeLife (u : List Bool) :
    Measurable fun T : Tree => treeLife T u :=
  measurable_fst.comp (measurable_pi_apply u)

private lemma measurable_treeSplit (u : List Bool) :
    Measurable fun T : Tree => treeSplit T u :=
  measurable_snd.comp (measurable_pi_apply u)

private lemma measurable_birthTime (u : List Bool) :
    Measurable fun T : Tree => birthTime (treeLife T) u := by
  unfold birthTime
  exact Finset.measurable_sum _ fun k _ => measurable_treeLife (u.take k)

private lemma measurable_treeShift (s : ℝ≥0) (v : List Bool) :
    Measurable (treeShift s v) := by
  refine measurable_pi_iff.mpr fun w => ?_
  cases w with
  | nil =>
    have hfun : (fun T : Tree => treeShift s v T []) =
        fun T => (birthTime (treeLife T) v + (T v).1 - (s : ℝ), (T v).2) := by
      funext T
      rw [treeShift_nil]
    rw [hfun]
    exact ((measurable_birthTime v |>.add
      (measurable_fst.comp (measurable_pi_apply v))).sub measurable_const).prodMk
      (measurable_snd.comp (measurable_pi_apply v))
  | cons b w' =>
    have hfun : (fun T : Tree => treeShift s v T (b :: w')) =
        fun T => T (v ++ (b :: w')) := by
      funext T
      rw [treeShift_cons]
    rw [hfun]
    exact measurable_pi_apply (v ++ (b :: w'))

/-- The number of individuals alive at time `t` in a tree. -/
private noncomputable def treePop (t : ℝ≥0) (T : Tree) : ℕ :=
  (aliveAt (treeLife T) (treeSplit T) t).ncard

private lemma measurable_treePop (t : ℝ≥0) :
    Measurable fun T : Tree => treePop t T := by
  unfold treePop
  refine measurable_ncard.comp ?_
  rw [measurable_set_iff]
  intro u
  exact measurableSet_setOfPred.mp (measurableSet_mem_aliveAt t u)

/-- The past of the tree, as a filtration. -/
private noncomputable def treePastFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace Tree) where
  seq := treePast
  mono' := treePast_mono
  le' := treePast_le

private lemma measurable_treeSet_treePast (t : ℝ≥0) :
    @Measurable Tree (Set (List Bool)) (treePast t) _
      (fun T : Tree => aliveAt (treeLife T) (treeSplit T) t) := by
  refine (@measurable_set_iff (List Bool) Tree (treePast t)
    (fun T : Tree => aliveAt (treeLife T) (treeSplit T) t)).2 ?_
  intro u
  exact (@measurableSet_setOfPred Tree (treePast t)
    (fun T => u ∈ aliveAt (treeLife T) (treeSplit T) t)).mp
    (measurableSet_treePast_mem_aliveAt le_rfl u)

private lemma measurable_treePop_treePast (t : ℝ≥0) :
    @Measurable Tree ℕ (treePast t) _ (treePop t) := by
  exact @Measurable.comp Tree (Set (List Bool)) ℕ (treePast t) Set.instMeasurableSpace
    Nat.instMeasurableSpace Set.ncard
    (fun T : Tree => aliveAt (treeLife T) (treeSplit T) t)
    measurable_ncard (measurable_treeSet_treePast t)

private lemma adapted_treePastFiltration :
    Adapted treePastFiltration treePop :=
  fun t => measurable_treePop_treePast t

/-! ### Deterministic cardinality identity -/

private lemma list_prefix_or_prefix_of_prefix {u v z : List Bool}
    (huv : u <+: v) (hzv : z <+: v) : u <+: z ∨ z <+: u := by
  rw [List.prefix_iff_eq_take] at huv hzv
  rcases le_total u.length z.length with hle | hle
  · left
    rw [List.prefix_iff_eq_take]
    conv_lhs => rw [huv]
    conv_rhs => rw [hzv]
    rw [List.take_take, Nat.min_eq_left hle]
  · right
    rw [List.prefix_iff_eq_take]
    conv_lhs => rw [hzv]
    conv_rhs => rw [huv]
    rw [List.take_take, Nat.min_eq_left hle]

/-- On a tree with positive life lengths, the population at time `s + h` is the sum over the
individuals alive at `s` of the populations of their shifted trees at time `h`. -/
private lemma aliveAt_add_ncard {T : Tree} (hT : ∀ u, 0 < treeLife T u) {s h : ℝ≥0}
    (ahfin : (aliveAt (treeLife T) (treeSplit T) (s + h)).Finite) {A : Finset (List Bool)}
    (hAs : aliveAt (treeLife T) (treeSplit T) s = (A : Set (List Bool))) :
    (aliveAt (treeLife T) (treeSplit T) (s + h)).ncard =
      ∑ v ∈ A, (aliveAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) h).ncard := by
  classical
  let S : List Bool → Set (List Bool) := fun v =>
    (fun w => v ++ w) '' aliveAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) h
  have hfun : aliveAt (treeLife T) (treeSplit T) (s + h) = ⋃ v ∈ (A : Set (List Bool)), S v := by
    rw [aliveAt_add hT s h, hAs]
  have hS_sub : ∀ v ∈ (A : Set (List Bool)), S v ⊆
      aliveAt (treeLife T) (treeSplit T) (s + h) := by
    intro v hv
    rw [hfun]
    intro z hz
    simp only [Set.mem_iUnion]
    exact ⟨v, hv, hz⟩
  have hS_fin : ∀ v ∈ (A : Set (List Bool)), (S v).Finite :=
    fun v hv => ahfin.subset (hS_sub v hv)
  have hS_disj : ((A : Set (List Bool))).PairwiseDisjoint S := by
    intro v hv w hw hne
    change Disjoint (S v) (S w)
    rw [Set.disjoint_left]
    rintro z ⟨a, ha, rfl⟩ ⟨b, hb, hzb⟩
    have hvz : v <+: w ++ b := ⟨a, hzb.symm⟩
    have hwz : w <+: w ++ b := List.prefix_append w b
    have hvA : v ∈ aliveAt (treeLife T) (treeSplit T) s := by
      rw [hAs]; exact hv
    have hwA : w ∈ aliveAt (treeLife T) (treeSplit T) s := by
      rw [hAs]; exact hw
    rcases list_prefix_or_prefix_of_prefix hvz hwz with hvw | hwv
    · exact hne (aliveAt_prefix_free hT hvA hwA hvw)
    · exact hne (aliveAt_prefix_free hT hwA hvA hwv).symm
  have hcard := Set.Finite.ncard_biUnion (t := (A : Set (List Bool))) (Finset.finite_toSet A)
    (s := S) hS_fin hS_disj
  have hcard' : (⋃ v ∈ (A : Set (List Bool)), S v).ncard = ∑ v ∈ A, (S v).ncard := by
    rw [hcard, finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet A)]
    simp
  rw [hfun, hcard']
  refine Finset.sum_congr rfl fun v _ => ?_
  exact Set.ncard_image_of_injective _ (List.append_right_injective v)

/-! ### Almost sure statements under `treeLaw` -/

private lemma ae_aliveAt_finite :
    ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0, (aliveAt (treeLife T) (treeSplit T) t).Finite := by
  filter_upwards [ae_treeLife_pos, ae_finite_born] with T hpos hfin t
  exact aliveAt_finite hfin t

private lemma treeLaw_aliveAt_infinite_eq_zero (s : ℝ≥0) :
    treeLaw {T : Tree | ¬ (aliveAt (treeLife T) (treeSplit T) s).Finite} = 0 := by
  exact ae_iff.mp (ae_aliveAt_finite.mono (fun T hT => hT s))

private lemma ae_treePop_zero :
    ∀ᵐ T ∂treeLaw, treePop 0 T = 1 := by
  filter_upwards [ae_treeLife_pos] with T hpos
  unfold treePop
  rw [aliveAt_zero hpos]
  simp

private lemma ae_treePop_pureJump :
    ∀ᵐ T ∂treeLaw, IsPureJumpPath fun t : ℝ≥0 => treePop t T := by
  filter_upwards [ae_treeLife_pos, ae_finite_born] with T hpos hfin
  exact isPureJumpPath_aliveAt_ncard hpos (by simpa [bornBy] using hfin)

/-! ### Equality of finite measures on `ℕ` from their generating functions -/

private lemma hasSum_integral_pow_finite {ν : Measure ℕ} [IsFiniteMeasure ν]
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => ν.real {n} * x ^ n) (∫ n, x ^ n ∂ν) := by
  have hmeas : Measurable (fun n : ℕ => x ^ n) := measurable_of_countable _
  have hint : Integrable (fun n : ℕ => x ^ n) ν := by
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun n => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
    exact pow_le_one₀ hx.1 hx.2
  have h1 := hasSum_integral_iUnion (μ := ν) (f := fun n : ℕ => x ^ n)
    (s := fun k : ℕ => {k}) (fun k => measurableSet_singleton k)
    (fun i j hij => Set.disjoint_singleton.2 hij) hint.integrableOn
  rw [Set.iUnion_of_singleton, Measure.restrict_univ] at h1
  refine h1.congr_fun fun k => ?_
  rw [integral_singleton, smul_eq_mul]

private lemma abs_coeff_le_of_hasSum_zero {c : ℕ → ℝ} {n : ℕ}
    (hcabs : Summable fun m => |c m|) (ih : ∀ m < n, c m = 0)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hfsum : HasSum (fun m => c m * x ^ m) 0) :
    |c n| ≤ x * ∑' k, |c (n + 1 + k)| := by
  have hSsum : Summable fun k => |c (n + 1 + k)| := by
    have h := (summable_nat_add_iff (n + 1)).2 hcabs
    simpa [add_comm, add_left_comm, add_assoc] using h
  have htail_abs : Summable fun k => |c (n + k)| := by
    have h := (summable_nat_add_iff n).2 hcabs
    simpa [add_comm, add_left_comm, add_assoc] using h
  have hfsumm := hfsum.summable
  have hrange : ∑ i ∈ Finset.range n, c i * x ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [ih i (Finset.mem_range.1 hi), zero_mul]
  have htotal : ∑' m, c m * x ^ m = 0 := hfsum.tsum_eq
  have hsplit := hfsumm.sum_add_tsum_nat_add n
  have hshift : ∑' i, c (i + n) * x ^ (i + n) = 0 := by
    have h := hsplit
    rw [hrange, htotal, zero_add] at h
    simpa only using h
  have hfactor : (∑' k, c (k + n) * x ^ (k + n)) =
      x ^ n * (∑' k, c (n + k) * x ^ k) := by
    calc ∑' k, c (k + n) * x ^ (k + n) = ∑' k, x ^ n * (c (n + k) * x ^ k) := by
          refine tsum_congr fun k => ?_
          rw [add_comm k n, pow_add]
          ring
      _ = x ^ n * (∑' k, c (n + k) * x ^ k) := tsum_mul_left
  have htail_zero : ∑' k, c (n + k) * x ^ k = 0 := by
    rw [hfactor] at hshift
    exact (mul_eq_zero.1 hshift).resolve_left (pow_ne_zero n (ne_of_gt hx0))
  have hg_sum : Summable fun k => c (n + k) * x ^ k := by
    refine Summable.of_norm_bounded htail_abs fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0.le]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0.le hx1.le)
  have hzero_add := hg_sum.tsum_eq_zero_add
  let g : ℕ → ℝ := fun k => c (n + k) * x ^ k
  have hg0 : g 0 = c n := by dsimp [g]; simp
  have hgtail : (∑' k, g (k + 1)) = x * (∑' k, c (n + 1 + k) * x ^ k) := by
    calc ∑' k, g (k + 1) = ∑' k, x * (c (n + 1 + k) * x ^ k) := by
          refine tsum_congr fun k => ?_
          dsimp [g]
          have hidx : n + (k + 1) = n + 1 + k := by omega
          rw [hidx, pow_succ]
          ring
      _ = x * (∑' k, c (n + 1 + k) * x ^ k) := tsum_mul_left
  have hsplit2 : c n + x * (∑' k, c (n + 1 + k) * x ^ k) = 0 := by
    have h := hzero_add
    change ∑' k, g k = g 0 + ∑' k, g (k + 1) at h
    rw [htail_zero, hg0, hgtail] at h
    linarith
  have htail2_abs : Summable fun k => |c (n + 1 + k) * x ^ k| := by
    refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) hSsum
    rw [abs_mul, abs_pow, abs_of_nonneg hx0.le]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0.le hx1.le)
  have hT_bound : |∑' k, c (n + 1 + k) * x ^ k| ≤ ∑' k, |c (n + 1 + k)| := by
    have hnorm : Summable fun k => ‖c (n + 1 + k) * x ^ k‖ := by
      simpa only [Real.norm_eq_abs] using htail2_abs
    have h1 : ‖∑' k, c (n + 1 + k) * x ^ k‖ ≤ ∑' k, ‖c (n + 1 + k) * x ^ k‖ :=
      norm_tsum_le_tsum_norm hnorm
    have h2 : (∑' k, ‖c (n + 1 + k) * x ^ k‖) ≤ ∑' k, |c (n + 1 + k)| := by
      refine Summable.tsum_le_tsum (f := fun k => ‖c (n + 1 + k) * x ^ k‖)
        (g := fun k => |c (n + 1 + k)|) (fun k => ?_) hnorm hSsum
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0.le]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0.le hx1.le)
    calc |∑' k, c (n + 1 + k) * x ^ k|
        = ‖∑' k, c (n + 1 + k) * x ^ k‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∑' k, ‖c (n + 1 + k) * x ^ k‖ := h1
      _ ≤ ∑' k, |c (n + 1 + k)| := h2
  have hcn_abs : |c n| = x * |∑' k, c (n + 1 + k) * x ^ k| := by
    have hcn : c n = -(x * (∑' k, c (n + 1 + k) * x ^ k)) := by linarith
    rw [hcn, abs_neg, abs_mul, abs_of_pos hx0]
  rw [hcn_abs]
  exact mul_le_mul_of_nonneg_left hT_bound hx0.le

private lemma eq_zero_of_hasSum_pow_zero {c : ℕ → ℝ} (hcabs : Summable fun n => |c n|)
    (hx : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun n => c n * x ^ n) 0) :
    ∀ n, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hSsum : Summable fun k => |c (n + 1 + k)| := by
      have h := (summable_nat_add_iff (n + 1)).2 hcabs
      simpa [add_comm, add_left_comm, add_assoc] using h
    let S : ℝ := ∑' k, |c (n + 1 + k)|
    have hS_nonneg : 0 ≤ S := tsum_nonneg fun k => abs_nonneg _
    have hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |c n| ≤ x * S := by
      intro x hxIoo
      exact abs_coeff_le_of_hasSum_zero hcabs ih hxIoo.1 hxIoo.2 (hx x hxIoo)
    by_contra hne
    have hpos : 0 < |c n| := abs_pos.mpr hne
    let ε : ℝ := |c n| / (2 * (S + 1))
    have hεpos : 0 < ε := by dsimp [ε]; positivity
    let x : ℝ := min (1 / 2) ε
    have hx0 : 0 < x := lt_min (by norm_num) hεpos
    have hx1 : x < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hb := hbound x ⟨hx0, hx1⟩
    have hxle : x ≤ ε := min_le_right _ _
    have hcalc : ε * S ≤ |c n| / 2 := by
      have hS1 : 0 < S + 1 := by linarith
      have hfrac : S / (S + 1) ≤ 1 := (div_le_one hS1).2 (by linarith)
      have heq : ε * S = (|c n| / 2) * (S / (S + 1)) := by
        dsimp [ε]
        field_simp [ne_of_gt hS1]
      rw [heq]
      have h2 : 0 ≤ |c n| / 2 := by positivity
      nlinarith
    have hle_half : |c n| ≤ |c n| / 2 := by
      calc |c n| ≤ x * S := hb
        _ ≤ ε * S := mul_le_mul_of_nonneg_right hxle hS_nonneg
        _ ≤ |c n| / 2 := hcalc
    linarith

private lemma measure_nat_ext_of_integral_pow {ν₁ ν₂ : Measure ℕ}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ n, x ^ n ∂ν₁ = ∫ n, x ^ n ∂ν₂) :
    ν₁ = ν₂ := by
  have htot : ν₁.real Set.univ = ν₂.real Set.univ := by
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    simpa using h1
  have ha_sum : HasSum (fun n => ν₁.real {n}) (ν₁.real Set.univ) := by
    have hsum := hasSum_integral_pow_finite (ν := ν₁) (x := 1) ⟨zero_le_one, le_rfl⟩
    simpa using hsum
  have hb_sum : HasSum (fun n => ν₂.real {n}) (ν₂.real Set.univ) := by
    have hsum := hasSum_integral_pow_finite (ν := ν₂) (x := 1) ⟨zero_le_one, le_rfl⟩
    simpa using hsum
  let c : ℕ → ℝ := fun n => ν₁.real {n} - ν₂.real {n}
  have hcabs : Summable fun n => |c n| := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
      (ha_sum.summable.add hb_sum.summable)
    change |ν₁.real {n} - ν₂.real {n}| ≤ ν₁.real {n} + ν₂.real {n}
    calc |ν₁.real {n} - ν₂.real {n}| ≤ |ν₁.real {n}| + |ν₂.real {n}| := abs_sub _ _
      _ = ν₁.real {n} + ν₂.real {n} := by
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
  have hc_zero : ∀ n, c n = 0 := by
    refine eq_zero_of_hasSum_pow_zero hcabs fun x hxIoo => ?_
    have ha_x := hasSum_integral_pow_finite (ν := ν₁) (x := x) ⟨hxIoo.1.le, hxIoo.2.le⟩
    have hb_x := hasSum_integral_pow_finite (ν := ν₂) (x := x) ⟨hxIoo.1.le, hxIoo.2.le⟩
    have hsub := ha_x.sub hb_x
    rw [h x ⟨hxIoo.1.le, hxIoo.2.le⟩, sub_self] at hsub
    refine hsub.congr_fun fun n => ?_
    dsimp [c]
    ring
  refine Measure.ext_of_singleton fun n => ?_
  have hn : ν₁.real {n} = ν₂.real {n} := sub_eq_zero.mp (hc_zero n)
  calc ν₁ {n} = ENNReal.ofReal (ν₁.real {n}) :=
        (ENNReal.ofReal_toReal (measure_ne_top ν₁ {n})).symm
    _ = ENNReal.ofReal (ν₂.real {n}) := by rw [hn]
    _ = ν₂ {n} := ENNReal.ofReal_toReal (measure_ne_top ν₂ {n})

/-! ### Integrals of generating functions against a kernel composition -/

lemma integral_pow_bind_nat (κ : Kernel ℕ ℕ) [∀ k, IsProbabilityMeasure (κ k)]
    (ν : Measure ℕ) [IsFiniteMeasure ν] {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ n, x ^ n ∂(κ ∘ₘ ν) = ∫ k, (∫ n, x ^ n ∂κ k) ∂ν := by
  have hbindFinite : IsFiniteMeasure (κ ∘ₘ ν) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
    have h1 : (∫⁻ a, (κ a) Set.univ ∂ν) = ν Set.univ := by simp
    rw [h1]
    exact measure_lt_top ν Set.univ
  have hintPow : ∀ (μ : Measure ℕ) [IsFiniteMeasure μ], Integrable (fun n : ℕ => x ^ n) μ := by
    intro μ _
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun n => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact pow_le_one₀ hx.1 hx.2
  have hL : ENNReal.ofReal (∫ n, x ^ n ∂(κ ∘ₘ ν)) =
      ∫⁻ n, ENNReal.ofReal (x ^ n) ∂(κ ∘ₘ ν) :=
    ofReal_integral_eq_lintegral_ofReal (@hintPow (κ ∘ₘ ν) hbindFinite)
      (ae_of_all _ fun n => pow_nonneg hx.1 _)
  have hR : ENNReal.ofReal (∫ k, (∫ n, x ^ n ∂κ k) ∂ν) =
      ∫⁻ k, ENNReal.ofReal (∫ n, x ^ n ∂κ k) ∂ν := by
    refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun k => integral_nonneg fun n => pow_nonneg hx.1 n)
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun k => ?_)
    · fun_prop
    · rw [Real.norm_of_nonneg (integral_nonneg fun n => pow_nonneg hx.1 n)]
      have hle : ∫ n, x ^ n ∂κ k ≤ 1 := by
        calc ∫ n, x ^ n ∂κ k ≤ ∫ n, (1 : ℝ) ∂κ k := by
              refine integral_mono (hintPow (κ k)) (integrable_const 1) fun n => pow_le_one₀ hx.1 hx.2
          _ = 1 := by simp
      exact hle
  have hnonneg1 : 0 ≤ ∫ n, x ^ n ∂(κ ∘ₘ ν) := integral_nonneg fun n => pow_nonneg hx.1 n
  have hnonneg2 : 0 ≤ ∫ k, (∫ n, x ^ n ∂κ k) ∂ν :=
    integral_nonneg fun k => integral_nonneg fun n => pow_nonneg hx.1 n
  refine (ENNReal.ofReal_eq_ofReal_iff hnonneg1 hnonneg2).mp ?_
  rw [hL, hR]
  have hbind : ∫⁻ n, ENNReal.ofReal (x ^ n) ∂(κ ∘ₘ ν) =
      ∫⁻ k, ∫⁻ n, ENNReal.ofReal (x ^ n) ∂κ k ∂ν := by
    rw [Measure.lintegral_bind κ.aemeasurable
      (by fun_prop : AEMeasurable (fun n : ℕ => ENNReal.ofReal (x ^ n)) (κ ∘ₘ ν))]
  rw [hbind]
  refine lintegral_congr fun k => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hintPow (κ k))
    (ae_of_all _ fun n => pow_nonneg hx.1 n)]

/-! ### Extension of the tree Markov property to bounded product functions -/

private lemma treeLaw_past_integral_prod_shifts (s : ℝ≥0) (A : Finset (List Bool))
    {E : Set Tree} (hE : MeasurableSet[treePast s] E)
    {f : List Bool → Tree → ℝ}
    (hf_meas : ∀ v ∈ A, Measurable (f v))
    (hf_bd : ∀ v ∈ A, ∀ T, 0 ≤ f v T ∧ f v T ≤ 1) :
    ∫ T in E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = (A : Set (List Bool))},
        (∏ v ∈ A, f v (treeShift s v T)) ∂treeLaw =
      treeLaw.real (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = (A : Set (List Bool))}) *
        ∏ v ∈ A, ∫ T, f v T ∂treeLaw := by
  classical
  let SA : Set Tree := {T : Tree | aliveAt (treeLife T) (treeSplit T) s = (A : Set (List Bool))}
  let F : Set Tree := E ∩ SA
  have hSA_meas : MeasurableSet SA := by
    have h := measurableSet_treePast_aliveAt_eq (r := s) (s := s) le_rfl A
    exact treePast_le s SA h
  have hF_meas : MeasurableSet F := (treePast_le s E hE).inter hSA_meas
  let φ : Tree → (A → Tree) := fun T (v : A) => treeShift s v.1 T
  have hφ : Measurable φ := measurable_pi_iff.2 fun v => measurable_treeShift s v.1
  let c : ℝ≥0∞ := treeLaw F
  let ν : Measure (A → Tree) := (treeLaw.restrict F).map φ
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    rw [show ν = (treeLaw.restrict F).map φ from rfl, Measure.map_apply hφ MeasurableSet.univ]
    simp only [Set.preimage_univ]
    exact measure_lt_top (treeLaw.restrict F) Set.univ
  have hscaled_fin : IsFiniteMeasure (c • Measure.pi (fun _ : A => treeLaw)) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact measure_lt_top treeLaw F
  have hν_eq : ν = c • Measure.pi (fun _ : A => treeLaw) := by
    refine @measure_eq_of_agree_boxes (↥A) inferInstance (fun _ : ↥A => Tree)
      (fun _ => inferInstance) ν (c • Measure.pi (fun _ : A => treeLaw))
      hν_fin hscaled_fin ?_
    intro t ht
    let U : List Bool → Set Tree := fun v => if hv : v ∈ A then t ⟨v, hv⟩ else Set.univ
    have hU_meas : ∀ v ∈ A, MeasurableSet (U v) := by
      intro v hv
      have hUv : U v = t ⟨v, hv⟩ := by simp [U, hv]
      rw [hUv]
      exact ht ⟨v, hv⟩
    have hpre : φ ⁻¹' (Set.univ.pi t) = ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ U v} := by
      ext T
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h v hv
        rw [show U v = t ⟨v, hv⟩ by simp [U, hv]]
        exact h ⟨v, hv⟩
      · intro h v
        have hv := h v.1 v.2
        rw [show U v.1 = t v by simp [U, v.2]] at hv
        exact hv
    have hpi_meas : MeasurableSet (Set.univ.pi t : Set (A → Tree)) :=
      MeasurableSet.univ_pi fun v => ht v
    have hpre_meas : MeasurableSet (φ ⁻¹' (Set.univ.pi t : Set (A → Tree))) := hφ hpi_meas
    have hbox_eq : ν (Set.univ.pi t) =
        treeLaw (E ∩ SA ∩ ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ U v}) := by
      have h1 : ν (Set.univ.pi t) = (treeLaw.restrict F) (φ ⁻¹' (Set.univ.pi t)) :=
        Measure.map_apply hφ hpi_meas
      rw [h1, Measure.restrict_apply hpre_meas]
      have hset : φ ⁻¹' (Set.univ.pi t) ∩ F =
          E ∩ SA ∩ ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ U v} := by
        rw [hpre]
        ext T
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, F]
        tauto
      rw [hset]
    calc
      ν (Set.univ.pi t) = treeLaw (E ∩ SA ∩ ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ U v}) :=
        hbox_eq
      _ = treeLaw F * ∏ v ∈ A, treeLaw (U v) := treeLaw_past_inter_shifts s A hE hU_meas
      _ = c * ∏ v : A, treeLaw (t v) := by
            have hprod : (∏ v ∈ A, treeLaw (U v)) = ∏ v : A, treeLaw (t v) := by
              rw [← Finset.prod_coe_sort A (fun v => treeLaw (U v))]
              refine Finset.prod_congr rfl fun v _ => ?_
              simp [U, v.2]
            rw [show treeLaw F = c from rfl, hprod]
      _ = (c • Measure.pi (fun _ : A => treeLaw)) (Set.univ.pi t) := by
            rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  let G : (A → Tree) → ℝ := fun X => ∏ v : A, f v.1 (X v)
  have hG_meas : Measurable G := by
    refine Finset.measurable_prod Finset.univ fun v _ => ?_
    exact (hf_meas v.1 v.2).comp (measurable_pi_apply v)
  have hG_bd : ∀ X, 0 ≤ G X ∧ G X ≤ 1 := by
    intro X
    constructor
    · exact Finset.prod_nonneg fun v _ => (hf_bd v.1 v.2 (X v)).1
    · exact Finset.prod_le_one₀ (fun v _ => (hf_bd v.1 v.2 (X v)).1)
        (fun v _ => (hf_bd v.1 v.2 (X v)).2)
  have hmap' : ∫ X, G X ∂ν =
      ∫ T in F, (∏ v ∈ A, f v (treeShift s v T)) ∂treeLaw := by
    have hmap := integral_map (μ := treeLaw.restrict F) (φ := φ) (f := G)
      hφ.aemeasurable hG_meas.aestronglyMeasurable
    rw [show ν = (treeLaw.restrict F).map φ from rfl, hmap]
    have hcongr : (fun T => G (φ T)) =
        (fun T => ∏ v ∈ A, f v (treeShift s v T)) := by
      funext T
      dsimp [G, φ]
      exact Finset.prod_coe_sort A (fun v => f v (treeShift s v T))
    rw [hcongr]
  have hflag : ∫ T, Set.indicator F
        (fun T => ∏ v ∈ A, f v (treeShift s v T)) T ∂treeLaw = ∫ X, G X ∂ν := by
    rw [integral_indicator hF_meas]
    exact hmap'.symm
  have hν_int : ∫ X, G X ∂ν = c.toReal * (∏ v ∈ A, ∫ T, f v T ∂treeLaw) := by
    rw [hν_eq, integral_smul_measure, smul_eq_mul]
    congr 1
    have hprod : ∫ X, G X ∂(Measure.pi fun _ : A => treeLaw) =
        ∏ v : A, ∫ T, f v.1 T ∂treeLaw := by
      exact integral_fintype_prod_eq_prod (fun v : A => f v.1) (μ := fun _ : A => treeLaw)
    rw [hprod]
    exact Finset.prod_coe_sort A (fun v => ∫ T, f v T ∂treeLaw)
  rw [← integral_indicator hF_meas]
  calc
    ∫ T, Set.indicator F (fun T => ∏ v ∈ A, f v (treeShift s v T)) T ∂treeLaw
        = ∫ X, G X ∂ν := hflag
    _ = c.toReal * (∏ v ∈ A, ∫ T, f v T ∂treeLaw) := hν_int
    _ = treeLaw.real F * ∏ v ∈ A, ∫ T, f v T ∂treeLaw := by
          simp [c, Measure.real]

private lemma treeLaw_setIntegral_pow_add (s h : ℝ≥0) {E : Set Tree}
    (hE : MeasurableSet[treePast s] E) (A : Finset (List Bool))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ T in E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = (A : Set (List Bool))},
        x ^ (treePop (s + h) T) ∂treeLaw =
      ∫ T in E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = (A : Set (List Bool))},
        (∫ T', x ^ (treePop h T') ∂treeLaw) ^ (treePop s T) ∂treeLaw := by
  classical
  let F : Set Tree :=
    E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = (A : Set (List Bool))}
  have hF_meas : MeasurableSet F := by
    refine (treePast_le s E hE).inter ?_
    exact treePast_le s _ (measurableSet_treePast_aliveAt_eq (r := s) (s := s) le_rfl A)
  change ∫ T in F, x ^ (treePop (s + h) T) ∂treeLaw =
      ∫ T in F, (∫ T', x ^ (treePop h T') ∂treeLaw) ^ (treePop s T) ∂treeLaw
  have hae : ∀ᵐ T ∂treeLaw, T ∈ F →
      x ^ (treePop (s + h) T) =
        ∏ v ∈ A, x ^ (treePop h (treeShift s v T)) := by
    filter_upwards [ae_treeLife_pos, ae_aliveAt_finite] with T hpos hfin hTF
    have hAs : aliveAt (treeLife T) (treeSplit T) s = (A : Set (List Bool)) := hTF.2
    have hcard := aliveAt_add_ncard hpos (hfin (s + h)) hAs
    have hcard' : treePop (s + h) T = ∑ v ∈ A, treePop h (treeShift s v T) := by
      simpa [treePop] using hcard
    rw [Finset.prod_pow_eq_pow_sum, hcard']
  have hL_eq : ∫ T in F, x ^ (treePop (s + h) T) ∂treeLaw =
      ∫ T in F, (∏ v ∈ A, x ^ (treePop h (treeShift s v T))) ∂treeLaw :=
    setIntegral_congr_ae hF_meas hae
  have hf_meas : ∀ v ∈ A, Measurable (fun T : Tree => x ^ (treePop h T)) := by
    intro v _
    exact (measurable_const : Measurable fun _ : Tree => x).pow (measurable_treePop h)
  have hf_bd : ∀ v ∈ A, ∀ T : Tree,
      0 ≤ x ^ (treePop h T) ∧ x ^ (treePop h T) ≤ 1 := by
    intro v _ T
    exact ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  have hprod_int : ∫ T in F, (∏ v ∈ A, x ^ (treePop h (treeShift s v T))) ∂treeLaw =
      treeLaw.real F * (∫ T', x ^ (treePop h T') ∂treeLaw) ^ A.card := by
    have h := treeLaw_past_integral_prod_shifts s A hE hf_meas hf_bd
    simpa [F, Finset.prod_const] using h
  have hR_eq : ∫ T in F, (∫ T', x ^ (treePop h T') ∂treeLaw) ^ (treePop s T) ∂treeLaw =
      ∫ T in F, (∫ T', x ^ (treePop h T') ∂treeLaw) ^ A.card ∂treeLaw := by
    refine setIntegral_congr_ae hF_meas ?_
    exact ae_of_all _ fun T hTF => by
      unfold treePop
      have hAs : aliveAt (treeLife T) (treeSplit T) s = (A : Set (List Bool)) := hTF.2
      rw [hAs, Set.ncard_coe_finset]
  have hR_const : ∫ T in F, (∫ T', x ^ (treePop h T') ∂treeLaw) ^ A.card ∂treeLaw =
      treeLaw.real F * (∫ T', x ^ (treePop h T') ∂treeLaw) ^ A.card := by
    rw [setIntegral_const, smul_eq_mul]
  calc
    ∫ T in F, x ^ (treePop (s + h) T) ∂treeLaw
        = ∫ T in F, (∏ v ∈ A, x ^ (treePop h (treeShift s v T))) ∂treeLaw := hL_eq
    _ = treeLaw.real F * (∫ T', x ^ (treePop h T') ∂treeLaw) ^ A.card := hprod_int
    _ = ∫ T in F, (∫ T', x ^ (treePop h T') ∂treeLaw) ^ A.card ∂treeLaw := hR_const.symm
    _ = ∫ T in F, (∫ T', x ^ (treePop h T') ∂treeLaw) ^ (treePop s T) ∂treeLaw := hR_eq.symm

private lemma treeLaw_setIntegral_pow_add_all (s h : ℝ≥0) {E : Set Tree}
    (hE : MeasurableSet[treePast s] E) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ T in E, x ^ (treePop (s + h) T) ∂treeLaw =
      ∫ T in E, (∫ T', x ^ (treePop h T') ∂treeLaw) ^ (treePop s T) ∂treeLaw := by
  classical
  let r : ℝ := ∫ T, x ^ (treePop h T) ∂treeLaw
  let f1 : Tree → ℝ := fun T => x ^ (treePop (s + h) T)
  let f2 : Tree → ℝ := fun T => r ^ (treePop s T)
  change ∫ T in E, f1 T ∂treeLaw = ∫ T in E, f2 T ∂treeLaw
  let S : Finset (List Bool) → Set Tree := fun A =>
    {T : Tree | aliveAt (treeLife T) (treeSplit T) s = (A : Set (List Bool))}
  let EA : Finset (List Bool) → Set Tree := fun A => E ∩ S A
  have hU_meas : ∀ A : Finset (List Bool), MeasurableSet (EA A) := by
    intro A
    refine (treePast_le s E hE).inter ?_
    exact treePast_le s _ (measurableSet_treePast_aliveAt_eq (r := s) (s := s) le_rfl A)
  have hU_disj : Pairwise (Function.onFun Disjoint EA) := by
    intro A B hAB
    change Disjoint (EA A) (EA B)
    rw [Set.disjoint_left]
    intro T hTA hTB
    exact hAB (Finset.coe_injective (hTA.2.symm.trans hTB.2))
  have hU_sub_E : (⋃ A : Finset (List Bool), EA A) ⊆ E :=
    Set.iUnion_subset fun A => Set.inter_subset_left
  have hE_sub_U_ae : E \ (⋃ A : Finset (List Bool), EA A) ⊆
      {T : Tree | ¬ (aliveAt (treeLife T) (treeSplit T) s).Finite} := by
    intro T hT
    rw [Set.mem_sdiff, Set.mem_iUnion] at hT
    by_contra hnot
    have hfin : (aliveAt (treeLife T) (treeSplit T) s).Finite := not_not.mp hnot
    let A : Finset (List Bool) := hfin.toFinset
    have hmem : T ∈ EA A := ⟨hT.1, hfin.coe_toFinset.symm⟩
    exact hT.2 ⟨A, hmem⟩
  have hE_ae_eq_U : E =ᵐ[treeLaw] (⋃ A : Finset (List Bool), EA A) := by
    rw [ae_eq_set]
    constructor
    · exact measure_mono_null hE_sub_U_ae (treeLaw_aliveAt_infinite_eq_zero s)
    · have hdiff : (⋃ A : Finset (List Bool), EA A) \ E = ∅ :=
        Set.sdiff_eq_empty.mpr hU_sub_E
      rw [hdiff, measure_empty]
  have hbase_meas : Measurable fun T : Tree => x ^ (treePop h T) :=
    (measurable_const : Measurable fun _ : Tree => x).pow (measurable_treePop h)
  have hbase_bd : ∀ T : Tree, 0 ≤ x ^ (treePop h T) ∧ x ^ (treePop h T) ≤ 1 :=
    fun T => ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  have hbase_int : Integrable (fun T : Tree => x ^ (treePop h T)) treeLaw :=
    (integrable_const (1 : ℝ)).mono' hbase_meas.aestronglyMeasurable
      (ae_of_all _ fun T => by
        rw [Real.norm_of_nonneg (hbase_bd T).1]
        exact (hbase_bd T).2)
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact integral_nonneg fun T => pow_nonneg hx.1 _
  have hr1 : r ≤ 1 := by
    dsimp [r]
    calc ∫ T, x ^ (treePop h T) ∂treeLaw ≤ ∫ T, (1 : ℝ) ∂treeLaw :=
          integral_mono hbase_int (integrable_const 1) fun T => (hbase_bd T).2
      _ = 1 := by simp
  have hf1_meas : Measurable f1 :=
    (measurable_const : Measurable fun _ : Tree => x).pow (measurable_treePop (s + h))
  have hf2_meas : Measurable f2 :=
    (measurable_const : Measurable fun _ : Tree => r).pow (measurable_treePop s)
  have hf1_bd : ∀ T, 0 ≤ f1 T ∧ f1 T ≤ 1 :=
    fun T => ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
  have hf2_bd : ∀ T, 0 ≤ f2 T ∧ f2 T ≤ 1 :=
    fun T => ⟨pow_nonneg hr0 _, pow_le_one₀ hr0 hr1⟩
  have hint_on {f : Tree → ℝ} (hf_meas : Measurable f) (hf0 : ∀ T, 0 ≤ f T)
      (hf1 : ∀ T, f T ≤ 1) :
      IntegrableOn f (⋃ A : Finset (List Bool), EA A) treeLaw := by
    have hconst : IntegrableOn (fun _ : Tree => (1 : ℝ))
        (⋃ A : Finset (List Bool), EA A) treeLaw := integrableOn_const
    exact hconst.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun T => by
      rw [Real.norm_of_nonneg (hf0 T)]
      exact hf1 T)
  have hint1 : IntegrableOn f1 (⋃ A : Finset (List Bool), EA A) treeLaw :=
    hint_on hf1_meas (fun T => (hf1_bd T).1) (fun T => (hf1_bd T).2)
  have hint2 : IntegrableOn f2 (⋃ A : Finset (List Bool), EA A) treeLaw :=
    hint_on hf2_meas (fun T => (hf2_bd T).1) (fun T => (hf2_bd T).2)
  calc
    ∫ T in E, f1 T ∂treeLaw = ∫ T in ⋃ A : Finset (List Bool), EA A, f1 T ∂treeLaw :=
      setIntegral_congr_set hE_ae_eq_U
    _ = ∑' A : Finset (List Bool), ∫ T in EA A, f1 T ∂treeLaw :=
      integral_iUnion hU_meas hU_disj hint1
    _ = ∑' A : Finset (List Bool), ∫ T in EA A, f2 T ∂treeLaw := by
      refine tsum_congr fun A => ?_
      simpa [EA, S, f1, f2, r] using treeLaw_setIntegral_pow_add s h hE A hx
    _ = ∫ T in ⋃ A : Finset (List Bool), EA A, f2 T ∂treeLaw :=
      (integral_iUnion hU_meas hU_disj hint2).symm
    _ = ∫ T in E, f2 T ∂treeLaw := (setIntegral_congr_set hE_ae_eq_U).symm

private lemma treeLaw_map_integral_pow_eq (s h : ℝ≥0) {E : Set Tree}
    (hE : MeasurableSet[treePast s] E) {μ : ℝ≥0 → Kernel ℕ ℕ}
    (hμ : HasRateKernel μ (splittingRate 1 1))
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x)))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ n, x ^ n ∂((treeLaw.restrict E).map (treePop (s + h))) =
      ∫ n, x ^ n ∂(μ h ∘ₘ ((treeLaw.restrict E).map (treePop s))) := by
  classical
  have hμkeep := hμ
  obtain ⟨Q, hQ, -⟩ := hμ
  have hmarkov : IsMarkovKernel (μ h) := hQ.isTransitionSemigroup.isMarkovKernel h
  let νs : Measure ℕ := (treeLaw.restrict E).map (treePop s)
  let νt : Measure ℕ := (treeLaw.restrict E).map (treePop (s + h))
  have hνs_fin : IsFiniteMeasure νs := by
    constructor
    rw [show νs = (treeLaw.restrict E).map (treePop s) from rfl,
      Measure.map_apply (measurable_treePop s) MeasurableSet.univ]
    simp only [Set.preimage_univ]
    exact measure_lt_top (treeLaw.restrict E) Set.univ
  have hL_map : ∫ n, x ^ n ∂νt = ∫ T in E, x ^ (treePop (s + h) T) ∂treeLaw := by
    have hmap := integral_map (μ := treeLaw.restrict E) (φ := treePop (s + h))
      (f := fun n : ℕ => x ^ n) (measurable_treePop (s + h)).aemeasurable
      (measurable_of_countable (fun n : ℕ => x ^ n)).aestronglyMeasurable
    exact hmap
  have hbind := @integral_pow_bind_nat (μ h) hmarkov.isProbabilityMeasure νs hνs_fin x hx
  have hstepB : ∫ k, (∫ n, x ^ n ∂μ h k) ∂νs =
      ∫ T in E, (∫ n, x ^ n ∂μ h (treePop s T)) ∂treeLaw := by
    rw [show νs = (treeLaw.restrict E).map (treePop s) from rfl]
    exact integral_map (measurable_treePop s).aemeasurable
      (measurable_of_countable (fun k : ℕ => ∫ n, x ^ n ∂μ h k)).aestronglyMeasurable
  have hstepC : ∫ T in E, (∫ n, x ^ n ∂μ h (treePop s T)) ∂treeLaw =
      ∫ T in E, (∫ T', x ^ (treePop h T') ∂treeLaw) ^ (treePop s T) ∂treeLaw := by
    refine setIntegral_congr_ae (treePast_le s E hE) (ae_of_all _ fun T _ => ?_)
    rw [integral_pow_splittingRate_one_one hμkeep h (treePop s T) x hx]
    congr 1
    have hbase : (∫ T', x ^ (treePop h T') ∂treeLaw) =
        1 - (1 - x) / (1 + h * (1 - x)) := by
      simpa [treePop] using hF h x hx
    exact hbase.symm
  calc
    ∫ n, x ^ n ∂νt = ∫ T in E, x ^ (treePop (s + h) T) ∂treeLaw := hL_map
    _ = ∫ T in E, (∫ T', x ^ (treePop h T') ∂treeLaw) ^ (treePop s T) ∂treeLaw :=
      (treeLaw_setIntegral_pow_add_all s h hE hx)
    _ = ∫ T in E, (∫ n, x ^ n ∂μ h (treePop s T)) ∂treeLaw := hstepC.symm
    _ = ∫ k, (∫ n, x ^ n ∂μ h k) ∂νs := hstepB.symm
    _ = ∫ n, x ^ n ∂(μ h ∘ₘ νs) := hbind.symm

private lemma treeLaw_map_restrict_eq (s t : ℝ≥0) (hst : s ≤ t) {E : Set Tree}
    (hE : MeasurableSet[treePast s] E) {μ : ℝ≥0 → Kernel ℕ ℕ}
    (hμ : HasRateKernel μ (splittingRate 1 1))
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x))) :
    (treeLaw.restrict E).map (treePop t) =
      μ (t - s) ∘ₘ (treeLaw.restrict E).map (treePop s) := by
  classical
  have hμkeep := hμ
  obtain ⟨Q, hQ, -⟩ := hμ
  have hmarkov : IsMarkovKernel (μ (t - s)) := hQ.isTransitionSemigroup.isMarkovKernel (t - s)
  have hν₂_fin : IsFiniteMeasure (μ (t - s) ∘ₘ (treeLaw.restrict E).map (treePop s)) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (μ (t - s)).aemeasurable]
    have h1 : (∫⁻ a, (μ (t - s) a) Set.univ ∂((treeLaw.restrict E).map (treePop s))) =
        ∫⁻ _ : ℕ, (1 : ℝ≥0∞) ∂((treeLaw.restrict E).map (treePop s)) := by
      refine lintegral_congr fun a => ?_
      exact (hmarkov.isProbabilityMeasure a).measure_univ
    simp only [lintegral_const, one_mul] at h1
    rw [h1, Measure.map_apply (measurable_treePop s) MeasurableSet.univ]
    simp only [Set.preimage_univ]
    exact measure_lt_top (treeLaw.restrict E) Set.univ
  refine @measure_nat_ext_of_integral_pow ((treeLaw.restrict E).map (treePop t))
    (μ (t - s) ∘ₘ (treeLaw.restrict E).map (treePop s)) inferInstance hν₂_fin ?_
  intro x hx
  have h := treeLaw_map_integral_pow_eq s (t - s) hE hμkeep hF hx
  rwa [add_tsub_cancel_of_le hst] at h

private theorem treeLaw_hasTransitionKernels {μ : ℝ≥0 → Kernel ℕ ℕ}
    (hμ : HasRateKernel μ (splittingRate 1 1))
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x))) :
    HasTransitionKernels treePop treePastFiltration (fun s t => μ (t - s)) treeLaw := by
  have hμkeep := hμ
  obtain ⟨Q, hQ, -⟩ := hμ
  have hmarkov_all : ∀ r : ℝ≥0, IsMarkovKernel (μ r) :=
    fun r => hQ.isTransitionSemigroup.isMarkovKernel r
  refine ⟨adapted_treePastFiltration, ?_, ?_⟩
  · intro s t _
    exact hmarkov_all (t - s)
  · intro s t hst B hB
    have hcond := (@Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict Tree ℕ ℕ
      (treePast s) (inferInstance : MeasurableSpace Tree) treeLaw
      (inferInstance : IsProbabilityMeasure treeLaw) (inferInstance : MeasurableSpace ℕ)
      (inferInstance : MeasurableSpace ℕ) (treePast_le s) (treePop s) (treePop t)
      (measurable_treePop_treePast s) (measurable_treePop t) (μ (t - s))
      (hmarkov_all (t - s))).2
    exact hcond (fun A hA => treeLaw_map_restrict_eq s t hst hA hμkeep hF) (B := B) hB

/-- An almost sure property of the tree law holds almost surely for the tree of a critical splitting
process. -/
lemma ae_of_ae_treeLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    (h : IsCriticalSplitting L D P) {p : Tree → Prop} (hp : ∀ᵐ T ∂treeLaw, p T) :
    ∀ᵐ ω ∂P, p (fun u => (L u ω, D u ω)) := by
  have hlaw := hasLaw_tree (h := h)
  have hp' : ∀ᵐ T ∂P.map (fun ω (u : List Bool) => (L u ω, D u ω)), p T := by
    rwa [hlaw.map_eq]
  exact ae_of_ae_map hlaw.aemeasurable hp'

/-- [kallenberg2021], Theorem 13.16: the population of the genealogical construction is almost
surely finite at all times, starts from one, has pure jump paths, and has transition kernels
`fun s t ↦ μ (t - s)` for its induced filtration, assuming the generating functions of the tree
population. -/
theorem population_isBirthDeath_of_treePgf {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    (h : IsCriticalSplitting L D P) {μ : ℝ≥0 → Kernel ℕ ℕ}
    (hμ : HasRateKernel μ (splittingRate 1 1))
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x))) :
    (∀ᵐ ω ∂P, ∀ t, (aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t).Finite) ∧
      (∀ᵐ ω ∂P, population L D 0 ω = 1) ∧
      (∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ population L D t ω) ∧
      ∃ hm : ∀ t, Measurable (population L D t),
        HasTransitionKernels (population L D) (Filtration.induced _ hm) (fun s t ↦ μ (t - s)) P := by
  classical
  let treeMap : Ω → Tree := fun ω u => (L u ω, D u ω)
  have hlaw : HasLaw treeMap treeLaw P := hasLaw_tree (h := h)
  have hmap : Measurable treeMap :=
    measurable_pi_iff.2 fun u => (h.measurable_life u).prodMk (h.measurable_split u)
  have hpop : ∀ t : ℝ≥0, population L D t = treePop t ∘ treeMap := by
    intro t
    funext ω
    rfl
  have hfin_P : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (aliveAt (fun u => L u ω) (fun u => D u ω) t).Finite := by
    have hp := ae_of_ae_treeLaw h (p := fun T : Tree =>
      ∀ t : ℝ≥0, (aliveAt (treeLife T) (treeSplit T) t).Finite) ae_aliveAt_finite
    filter_upwards [hp] with ω hω
    have hbt : treeLife (fun u : List Bool => (L u ω, D u ω)) = fun u => L u ω := by
      funext u
      rfl
    have hsp : treeSplit (fun u : List Bool => (L u ω, D u ω)) = fun u => D u ω := by
      funext u
      rfl
    rw [hbt, hsp] at hω
    exact hω
  have hpop0_P : ∀ᵐ ω ∂P, population L D 0 ω = 1 := by
    have hp := ae_of_ae_treeLaw h (p := fun T : Tree => treePop 0 T = 1) ae_treePop_zero
    filter_upwards [hp] with ω hω
    rw [hpop 0]
    exact hω
  have hpure_P : ∀ᵐ ω ∂P, IsPureJumpPath fun t => population L D t ω := by
    have hp := ae_of_ae_treeLaw h (p := fun T : Tree =>
      IsPureJumpPath fun t : ℝ≥0 => treePop t T) ae_treePop_pureJump
    filter_upwards [hp] with ω hω
    have hfun : (fun t : ℝ≥0 => population L D t ω) = fun t => treePop t (treeMap ω) := by
      funext t
      rw [hpop t]
      rfl
    rw [hfun]
    exact hω
  have hm : ∀ t : ℝ≥0, Measurable (population L D t) := by
    intro t
    rw [hpop t]
    exact (measurable_treePop t).comp hmap
  let 𝓖 : Filtration ℝ≥0 m :=
    { seq := fun s => (treePast s).comap treeMap
      mono' := fun s s' hss' => MeasurableSpace.comap_mono (treePast_mono hss')
      le' := fun s => (MeasurableSpace.comap_mono (treePast_le s)).trans
        (measurable_iff_comap_le.mp hmap) }
  have hadapt_𝓖 : Adapted 𝓖 (population L D) := by
    intro t
    have htp : Measurable[treePast t] (treePop t) := measurable_treePop_treePast t
    have hcomp : Measurable[(treePast t).comap treeMap] (population L D t) := by
      rw [hpop t]
      exact htp.comp (comap_measurable treeMap)
    exact hcomp
  have hμkeep := hμ
  obtain ⟨Q, hQ, -⟩ := hμ
  have hmarkov_all : ∀ r : ℝ≥0, IsMarkovKernel (μ r) :=
    fun r => hQ.isTransitionSemigroup.isMarkovKernel r
  have hΩ_𝓖 : HasTransitionKernels (population L D) 𝓖 (fun s t => μ (t - s)) P := by
    refine ⟨hadapt_𝓖, ?_, ?_⟩
    · intro s t hst
      exact hmarkov_all (t - s)
    · intro s t hst B hB
      have hcond := (@Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict Ω ℕ ℕ
        (𝓖 s) m P (inferInstance : IsProbabilityMeasure P)
        (inferInstance : MeasurableSpace ℕ) (inferInstance : MeasurableSpace ℕ)
        (𝓖.le s) (population L D s) (population L D t)
        (hadapt_𝓖 s) (hm t) (μ (t - s)) (hmarkov_all (t - s))).2
      have hmap_eq : ∀ A : Set Ω, MeasurableSet[(𝓖 s)] A →
          (P.restrict A).map (population L D t) =
            μ (t - s) ∘ₘ (P.restrict A).map (population L D s) := by
        intro A hA
        have hA' : MeasurableSet[(treePast s).comap treeMap] A := hA
        obtain ⟨E, hE, rfl⟩ := (MeasurableSpace.measurableSet_comap (f := treeMap)
          (m := treePast s)).mp hA'
        have hE_amb : MeasurableSet E := treePast_le s E hE
        have hmap_t : (P.restrict (treeMap ⁻¹' E)).map (population L D t) =
            (treeLaw.restrict E).map (treePop t) := by
          rw [hpop t, ← Measure.map_map (measurable_treePop t) hmap]
          rw [← Measure.restrict_map hmap hE_amb, hlaw.map_eq]
        have hmap_s : (P.restrict (treeMap ⁻¹' E)).map (population L D s) =
            (treeLaw.restrict E).map (treePop s) := by
          rw [hpop s, ← Measure.map_map (measurable_treePop s) hmap]
          rw [← Measure.restrict_map hmap hE_amb, hlaw.map_eq]
        rw [hmap_t, hmap_s]
        exact treeLaw_map_restrict_eq s t hst hE hμkeep hF
      exact hcond hmap_eq (B := B) hB
  have hle_induced : Filtration.induced (population L D) hm ≤ 𝓖 := by
    intro r
    dsimp [Filtration.induced]
    refine iSup₂_le fun s hsr => ?_
    rw [← measurable_iff_comap_le]
    have htree : Measurable[treePast r] (treePop s) :=
      (measurable_treePop_treePast s).mono (treePast_mono hsr) le_rfl
    have hcomp : Measurable[(treePast r).comap treeMap] (population L D s) := by
      rw [hpop s]
      exact htree.comp (comap_measurable treeMap)
    exact hcomp
  have hadapt_induced : Adapted (Filtration.induced (population L D) hm) (population L D) :=
    (Kallenberg.Internal.Markov.Filtration_induced_le_iff hm).1 le_rfl
  have hfinal : HasTransitionKernels (population L D) (Filtration.induced _ hm)
      (fun s t => μ (t - s)) P :=
    Kallenberg.Internal.Markov.hasTransitionKernels_of_le hΩ_𝓖 hle_induced hadapt_induced
  exact ⟨hfin_P, hpop0_P, hpure_P, hm, hfinal⟩

end Kallenberg.Internal.JumpProcess
