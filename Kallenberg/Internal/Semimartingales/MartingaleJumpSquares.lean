/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.JumpPartitionIncrements
public import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
public import Kallenberg.Internal.StochasticCalculus.FiniteStepMartingaleBounds
public import Kallenberg.Internal.StochasticCalculus.Partitions
public import Mathlib.Analysis.Normed.Group.Tannery
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.Semimartingales.JumpSums
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities

/-! # The sum of the squares of the jumps of an L²-martingale

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.Semimartingales

/-! ### Truncated square kernel and the pathwise dyadic liminf bound -/

/-- A continuous approximation of the square that vanishes on `[-ε, ε]` and equals the square
outside `(-2ε, 2ε)`. -/
private noncomputable def sqJumpApprox (ε x : ℝ) : ℝ :=
  min (x ^ 2) (4 * (max 0 (|x| - ε)) ^ 2)

private lemma sqJumpApprox_nonneg (ε x : ℝ) : 0 ≤ sqJumpApprox ε x := by
  unfold sqJumpApprox
  exact le_min (sq_nonneg x) (by positivity)

private lemma sqJumpApprox_le_sq (ε x : ℝ) : sqJumpApprox ε x ≤ x ^ 2 :=
  min_le_left _ _

private lemma continuous_sqJumpApprox (ε : ℝ) : Continuous (sqJumpApprox ε) := by
  unfold sqJumpApprox
  refine (continuous_id.pow 2).min ?_
  refine continuous_const.mul ?_
  refine (continuous_const.max ((continuous_id.abs).sub continuous_const)).pow 2

private lemma sqJumpApprox_eq_zero_of_abs_le {ε x : ℝ} (h : |x| ≤ ε) : sqJumpApprox ε x = 0 := by
  unfold sqJumpApprox
  have hmax : max 0 (|x| - ε) = 0 := max_eq_left (sub_nonpos.mpr h)
  simp [hmax, sq_nonneg]

private lemma sqJumpApprox_eq_sq_of_two_mul_le_abs {ε x : ℝ} (h : 2 * ε ≤ |x|) :
    sqJumpApprox ε x = x ^ 2 := by
  unfold sqJumpApprox
  refine min_eq_left ?_
  have hxε : 0 ≤ |x| - ε := by linarith [abs_nonneg x]
  have hmax : max 0 (|x| - ε) = |x| - ε := max_eq_right hxε
  rw [hmax]
  have h1 : |x| ≤ 2 * (|x| - ε) := by linarith
  have h2 : |x| ^ 2 ≤ (2 * (|x| - ε)) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h1 2
  have h3 : (2 * (|x| - ε)) ^ 2 = 4 * (|x| - ε) ^ 2 := by ring
  have h4 : |x| ^ 2 = x ^ 2 := sq_abs x
  linarith

/-- For a càdlàg real path, the sum of the squared jumps up to `t` is bounded by the liminf of the
squared increments along the dyadic partition of `[0, t]`. -/
private lemma tsum_sq_pathJump_le_liminf_dyadic {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    ∑' s : Set.Iic t, ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2 ≤
      liminf (fun n : ℕ => ENNReal.ofReal
        (∑ k ∈ Finset.range (2 ^ n),
          (x (dyadicPartition t n (k + 1)) - x (dyadicPartition t n k)) ^ 2)) atTop := by
  classical
  let D : ℕ → ℝ := fun n =>
    ∑ k ∈ Finset.range (2 ^ n),
      (x (dyadicPartition t n (k + 1)) - x (dyadicPartition t n k)) ^ 2
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  by_cases hF : ∀ s ∈ F, pathJump x (s : ℝ≥0) = 0
  · have hzero : ∀ s ∈ F, ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2 = 0 := by
      intro s hs
      simp [hF s hs]
    simp [Finset.sum_eq_zero hzero]
  · push Not at hF
    obtain ⟨s₀, hs₀, hne₀⟩ := hF
    let Fpos : Finset (Set.Iic t) := F.filter fun s => pathJump x (s : ℝ≥0) ≠ 0
    have hFpos_ne : Fpos.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, hne₀⟩⟩
    let η : ℝ := Fpos.inf' hFpos_ne fun s => |pathJump x (s : ℝ≥0)|
    have hη_pos : 0 < η := by
      rw [Finset.lt_inf'_iff]
      intro s hs
      exact abs_pos.mpr (Finset.mem_filter.mp hs).2
    let ε : ℝ := η / 4
    have hε_pos : 0 < ε := by positivity
    have hterm : ∀ s ∈ F, ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2 =
        ENNReal.ofReal (sqJumpApprox ε (pathJump x (s : ℝ≥0))) := by
      intro s hs
      by_cases hspos : pathJump x (s : ℝ≥0) = 0
      · have h0ε : |(0 : ℝ)| ≤ ε := by rw [abs_zero]; exact le_of_lt hε_pos
        rw [hspos, sqJumpApprox_eq_zero_of_abs_le h0ε]
        simp
      · have hmem : s ∈ Fpos := Finset.mem_filter.mpr ⟨hs, hspos⟩
        have hηle : η ≤ |pathJump x (s : ℝ≥0)| :=
          Finset.inf'_le (s := Fpos) (f := fun s => |pathJump x (s : ℝ≥0)|) hmem
        have h2ε : 2 * ε ≤ |pathJump x (s : ℝ≥0)| := by
          have hεη : 2 * ε = η / 2 := by simp [ε]; ring
          linarith
        rw [sqJumpApprox_eq_sq_of_two_mul_le_abs h2ε]
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        simp [sq_abs]
    have hsum_eq : ∑ s ∈ F, ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2 =
        ∑ s ∈ F, ENNReal.ofReal (sqJumpApprox ε (pathJump x (s : ℝ≥0))) :=
      Finset.sum_congr rfl hterm
    have hle_tsum : ∑ s ∈ F, ENNReal.ofReal (sqJumpApprox ε (pathJump x (s : ℝ≥0))) ≤
        ∑' s : Set.Iic t, ENNReal.ofReal (sqJumpApprox ε (pathJump x (s : ℝ≥0))) :=
      ENNReal.sum_le_tsum F
    let x₁ : ℝ≥0 → Fin 1 → ℝ := fun r _ => x r
    have hx₁ : IsCadlag x₁ := by
      have h := hx.continuous_comp (g := fun y : ℝ => fun _ : Fin 1 => y)
        (continuous_pi fun _ => continuous_id)
      simpa [x₁, Function.comp_def] using h
    let G : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun a b => sqJumpApprox ε (b 0 - a 0)
    have hG : Continuous (Function.uncurry G) := by
      have h : Continuous fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
          sqJumpApprox ε (p.2 0 - p.1 0) :=
        (continuous_sqJumpApprox ε).comp
          (((continuous_apply 0).comp continuous_snd).sub
            ((continuous_apply 0).comp continuous_fst))
      exact h
    have hG0 : ∀ a b : Fin 1 → ℝ, ‖b - a‖ ≤ ε → G a b = 0 := by
      intro a b hab
      apply sqJumpApprox_eq_zero_of_abs_le
      have h1 : |(b - a) 0| ≤ ‖b - a‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (b - a) 0
      have h2 : b 0 - a 0 = (b - a) 0 := rfl
      rw [h2]
      exact h1.trans hab
    have hTendsto := tendsto_sum_increments_of_vanishing hx₁ hε_pos hG hG0
      (κ := fun n : ℕ => 2 ^ n) (s := fun n k => dyadicPartition t n k)
      (fun n => dyadicPartition_zero t n) (fun n => dyadicPartition_top t n)
      (fun n k _ => dyadicPartition_mono t n (Nat.le_succ k))
      (tendsto_dyadicPartition_mesh t)
    let T : ℕ → ℝ := fun n =>
      ∑ k ∈ Finset.range (2 ^ n),
        sqJumpApprox ε (x (dyadicPartition t n (k + 1)) - x (dyadicPartition t n k))
    have hTlim : Tendsto T atTop
        (𝓝 (∑' r : Set.Iic t, sqJumpApprox ε (pathJump x (r : ℝ≥0)))) := by
      have hfun : (fun n => ∑ k ∈ Finset.range (2 ^ n),
          G (x₁ (dyadicPartition t n k)) (x₁ (dyadicPartition t n (k + 1)))) = T := by
        funext n
        apply Finset.sum_congr rfl
        intro k _
        rfl
      have hlim : (∑' r : Set.Iic t, G (Function.leftLim x₁ (r : ℝ≥0)) (x₁ (r : ℝ≥0))) =
          ∑' r : Set.Iic t, sqJumpApprox ε (pathJump x (r : ℝ≥0)) := by
        apply tsum_congr
        intro r
        simp [G, x₁, pathJump, leftLim_apply_of_isCadlag hx₁ 0 (r : ℝ≥0)]
      rwa [hfun, hlim] at hTendsto
    have hfin_set : {s : ℝ≥0 | s ≤ t ∧ ε < |pathJump x s|}.Finite :=
      finite_setOf_lt_abs_pathJump hx hε_pos (t := t)
    let S : Finset (Set.Iic t) :=
      hfin_set.toFinset.preimage (fun r : Set.Iic t => (r : ℝ≥0)) Subtype.val_injective.injOn
    have hsumm : Summable fun r : Set.Iic t => sqJumpApprox ε (pathJump x (r : ℝ≥0)) := by
      refine summable_of_ne_finset_zero (s := S) ?_
      intro r hr
      by_contra hne
      have hgt : ε < |pathJump x (r : ℝ≥0)| := by
        by_contra hle
        exact hne (sqJumpApprox_eq_zero_of_abs_le (not_lt.mp hle))
      have hmem : (r : ℝ≥0) ∈ hfin_set.toFinset :=
        (Set.Finite.mem_toFinset hfin_set).mpr ⟨r.2, hgt⟩
      exact hr (Finset.mem_preimage.mpr hmem)
    have htsum_ofReal : ENNReal.ofReal (∑' r : Set.Iic t, sqJumpApprox ε (pathJump x (r : ℝ≥0))) =
        ∑' r : Set.Iic t, ENNReal.ofReal (sqJumpApprox ε (pathJump x (r : ℝ≥0))) :=
      ENNReal.ofReal_tsum_of_nonneg (fun r => sqJumpApprox_nonneg ε _) hsumm
    have hofRealLim : Tendsto (fun n => ENNReal.ofReal (T n)) atTop
        (𝓝 (∑' r : Set.Iic t, ENNReal.ofReal (sqJumpApprox ε (pathJump x (r : ℝ≥0))))) := by
      rw [← htsum_ofReal]
      exact (ENNReal.continuous_ofReal.tendsto (∑' r : Set.Iic t, sqJumpApprox ε (pathJump x (r : ℝ≥0)))).comp hTlim
    have hTleD : ∀ n, T n ≤ D n := by
      intro n
      exact Finset.sum_le_sum fun k _ => sqJumpApprox_le_sq ε _
    have hmain : (∑' r : Set.Iic t, ENNReal.ofReal (sqJumpApprox ε (pathJump x (r : ℝ≥0)))) ≤
        liminf (fun n : ℕ => ENNReal.ofReal (D n)) atTop := by
      calc (∑' r : Set.Iic t, ENNReal.ofReal (sqJumpApprox ε (pathJump x (r : ℝ≥0))))
          = liminf (fun n => ENNReal.ofReal (T n)) atTop := hofRealLim.liminf_eq.symm
        _ ≤ liminf (fun n => ENNReal.ofReal (D n)) atTop :=
            Filter.liminf_le_liminf (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hTleD n))
    calc ∑ s ∈ F, ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2
        = ∑ s ∈ F, ENNReal.ofReal (sqJumpApprox ε (pathJump x (s : ℝ≥0))) := hsum_eq
      _ ≤ ∑' s : Set.Iic t, ENNReal.ofReal (sqJumpApprox ε (pathJump x (s : ℝ≥0))) := hle_tsum
      _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (D n)) atTop := hmain

/-! ### Integrals of the squared increments along a partition -/

/-- For a finite increasing partition `u` of time, the expected sum of squared increments of an
`L²`-martingale is the difference of the expected squares at the endpoints. -/
private lemma integral_sum_sq_partition_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hL2 : ∀ t : ℝ≥0, MemLp (M t) 2 P) {u : ℕ → ℝ≥0} (hu : Monotone u)
    (K : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range K, (M (u (k + 1)) ω - M (u k) ω) ^ 2) ∂P =
      ∫ ω, M (u K) ω ^ 2 ∂P - ∫ ω, M (u 0) ω ^ 2 ∂P := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hterm_int : ∀ k : ℕ, Integrable (fun ω => (M (u (k + 1)) ω - M (u k) ω) ^ 2) P := by
      intro k
      exact ((hL2 _).sub (hL2 _)).integrable_sq
    have hsum_int : Integrable (fun ω =>
        ∑ k ∈ Finset.range K, (M (u (k + 1)) ω - M (u k) ω) ^ 2) P :=
      integrable_finsetSum _ fun k _ => hterm_int k
    have hlast_int : Integrable (fun ω => (M (u (K + 1)) ω - M (u K) ω) ^ 2) P := hterm_int K
    have hstep : (fun ω => ∑ k ∈ Finset.range (K + 1),
        (M (u (k + 1)) ω - M (u k) ω) ^ 2) =
        fun ω => (∑ k ∈ Finset.range K, (M (u (k + 1)) ω - M (u k) ω) ^ 2) +
          (M (u (K + 1)) ω - M (u K) ω) ^ 2 := by
      funext ω
      rw [Finset.sum_range_succ]
    rw [hstep, integral_add hsum_int hlast_int, ih]
    have hsq := integral_sq_eq_add_integral_sub_sq hM hL2 (hu K.le_succ)
    linarith

/-- The expected sum of squared increments along the `n`-th dyadic partition of `[0, t]` is at most
`E M_t²`. -/
private lemma integral_dyadic_increment_sum_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hL2 : ∀ t : ℝ≥0, MemLp (M t) 2 P) (t : ℝ≥0) (n : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range (2 ^ n),
        (M (dyadicPartition t n (k + 1)) ω - M (dyadicPartition t n k) ω) ^ 2) ∂P ≤
      ∫ ω, M t ω ^ 2 ∂P := by
  rw [integral_sum_sq_partition_eq hM hL2 (fun a b hab => dyadicPartition_mono t n hab) (2 ^ n)]
  rw [dyadicPartition_top, dyadicPartition_zero]
  have hnonneg : 0 ≤ ∫ ω, M 0 ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith

/-- Step for [kallenberg2021], Theorem 20.2: for a martingale in `𝓜²`,
`E ∑_{s ≤ t} (ΔM_s)² ≤ E M_t²`. -/
private lemma lintegral_tsum_sq_pathJump_le_of_isL2BoundedMartingale
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedMartingale 𝓕 P M) (t : ℝ≥0) :
    ∫⁻ ω, ∑' s : Set.Iic t, ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P := by
  classical
  have hL2 : ∀ r : ℝ≥0, MemLp (M r) 2 P := fun r =>
    lt_of_le_of_lt (le_iSup (fun s : ℝ≥0 => eLpNorm (M s) 2 P) r) hM.bounded
  let D : ℕ → Ω → ℝ := fun n ω =>
    ∑ k ∈ Finset.range (2 ^ n),
      (M (dyadicPartition t n (k + 1)) ω - M (dyadicPartition t n k) ω) ^ 2
  have hMmeas : ∀ r : ℝ≥0, Measurable (M r) := fun r =>
    (hM.martingale.stronglyAdapted r).measurable.mono (𝓕.le r) le_rfl
  have hD_meas : ∀ n : ℕ, Measurable (D n) := by
    intro n
    refine Finset.measurable_sum _ fun k _ => ?_
    exact ((hMmeas _).sub (hMmeas _)).pow_const 2
  have hpt : ∀ᵐ ω ∂P, ∑' s : Set.Iic t, ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 ≤
      liminf (fun n : ℕ => ENNReal.ofReal (D n ω)) atTop :=
    hM.isCadlag.mono fun ω hω => tsum_sq_pathJump_le_liminf_dyadic hω t
  have hFatou : ∫⁻ ω, liminf (fun n : ℕ => ENNReal.ofReal (D n ω)) atTop ∂P ≤
      liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (D n ω) ∂P) atTop :=
    lintegral_liminf_le (fun n => (hD_meas n).ennreal_ofReal)
  have hD_int : ∀ n : ℕ, Integrable (D n) P := by
    intro n
    refine integrable_finsetSum _ fun k _ => ?_
    exact ((hL2 _).sub (hL2 _)).integrable_sq
  have hD_nonneg : ∀ n : ℕ, ∀ᵐ ω ∂P, 0 ≤ D n ω := fun n =>
    Eventually.of_forall fun ω => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hD_bound : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (D n ω) ∂P ≤ ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P := by
    intro n
    have hof : ∫⁻ ω, ENNReal.ofReal (D n ω) ∂P = ENNReal.ofReal (∫ ω, D n ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hD_int n) (hD_nonneg n)).symm
    rw [hof]
    refine (ENNReal.ofReal_le_ofReal (integral_dyadic_increment_sum_le hM.martingale hL2 t n)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal ((hL2 t).integrable_sq) (Eventually.of_forall fun ω => sq_nonneg _)]
    have hnorm : ∀ ω : Ω, ENNReal.ofReal ((M t ω) ^ 2) = ‖M t ω‖ₑ ^ 2 := by
      intro ω
      rw [enorm_sq_eq_ofReal_sq]
    simp only [hnorm]
    exact le_rfl
  have hliminf_const : liminf (fun _ : ℕ => ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P) atTop =
      ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P := by simp
  calc ∫⁻ ω, ∑' s : Set.Iic t, ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, liminf (fun n : ℕ => ENNReal.ofReal (D n ω)) atTop ∂P := lintegral_mono_ae hpt
    _ ≤ liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (D n ω) ∂P) atTop := hFatou
    _ ≤ liminf (fun _ : ℕ => ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hD_bound)
    _ = ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P := hliminf_const

/-! ### Comparing left limits and jumps along a stopped path -/

private lemma leftLim_eq_of_eqOn_Iic {x y : ℝ≥0 → ℝ} {s : ℝ≥0}
    (h : ∀ r : ℝ≥0, r ≤ s → x r = y r) : Function.leftLim x s = Function.leftLim y s := by
  have hleft : x =ᶠ[𝓝[<] s] y := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h r (le_of_lt hr)
  rcases eq_or_neBot (𝓝[<] s) with hbot | hne
  · rw [leftLim_eq_of_eq_bot _ hbot, leftLim_eq_of_eq_bot _ hbot, h s le_rfl]
  · by_cases hx : ∃ l, Tendsto x (𝓝[<] s) (𝓝 l)
    · obtain ⟨l, hl⟩ := hx
      have hy : Tendsto y (𝓝[<] s) (𝓝 l) := Tendsto.congr' hleft hl
      rw [leftLim_eq_of_tendsto hl, leftLim_eq_of_tendsto hy]
    · have hy : ¬ ∃ l, Tendsto y (𝓝[<] s) (𝓝 l) := by
        intro ⟨l, hl⟩
        exact hx ⟨l, Tendsto.congr' hleft.symm hl⟩
      rw [leftLim_eq_of_not_tendsto x hx, leftLim_eq_of_not_tendsto y hy, h s le_rfl]

private lemma pathJump_eq_of_eqOn_Iic {x y : ℝ≥0 → ℝ} {s : ℝ≥0}
    (h : ∀ r : ℝ≥0, r ≤ s → x r = y r) : pathJump x s = pathJump y s := by
  unfold pathJump
  rw [h s le_rfl, leftLim_eq_of_eqOn_Iic h]

/-- Almost sure finiteness of the squared jump sum up to a fixed time for a martingale in `𝓜²`. -/
private lemma ae_tsum_sq_pathJump_lt_top_of_isL2BoundedMartingale
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedMartingale 𝓕 P M) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∑' s : Set.Iic t, ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 < ∞ := by
  classical
  have hL2 : ∀ r : ℝ≥0, MemLp (M r) 2 P := fun r =>
    lt_of_le_of_lt (le_iSup (fun s : ℝ≥0 => eLpNorm (M s) 2 P) r) hM.bounded
  let D : ℕ → Ω → ℝ := fun n ω =>
    ∑ k ∈ Finset.range (2 ^ n),
      (M (dyadicPartition t n (k + 1)) ω - M (dyadicPartition t n k) ω) ^ 2
  have hMmeas : ∀ r : ℝ≥0, Measurable (M r) := fun r =>
    (hM.martingale.stronglyAdapted r).measurable.mono (𝓕.le r) le_rfl
  have hD_meas : ∀ n : ℕ, Measurable (D n) := by
    intro n
    refine Finset.measurable_sum _ fun k _ => ?_
    exact ((hMmeas _).sub (hMmeas _)).pow_const 2
  have hpt : ∀ᵐ ω ∂P, ∑' s : Set.Iic t, ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 ≤
      liminf (fun n : ℕ => ENNReal.ofReal (D n ω)) atTop :=
    hM.isCadlag.mono fun ω hω => tsum_sq_pathJump_le_liminf_dyadic hω t
  have hFatou : ∫⁻ ω, liminf (fun n : ℕ => ENNReal.ofReal (D n ω)) atTop ∂P ≤
      liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (D n ω) ∂P) atTop :=
    lintegral_liminf_le (fun n => (hD_meas n).ennreal_ofReal)
  have hD_int : ∀ n : ℕ, Integrable (D n) P := by
    intro n
    refine integrable_finsetSum _ fun k _ => ?_
    exact ((hL2 _).sub (hL2 _)).integrable_sq
  have hD_nonneg : ∀ n : ℕ, ∀ᵐ ω ∂P, 0 ≤ D n ω := fun n =>
    Eventually.of_forall fun ω => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hD_bound : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (D n ω) ∂P ≤ ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P := by
    intro n
    have hof : ∫⁻ ω, ENNReal.ofReal (D n ω) ∂P = ENNReal.ofReal (∫ ω, D n ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hD_int n) (hD_nonneg n)).symm
    rw [hof]
    refine (ENNReal.ofReal_le_ofReal (integral_dyadic_increment_sum_le hM.martingale hL2 t n)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal ((hL2 t).integrable_sq) (Eventually.of_forall fun ω => sq_nonneg _)]
    have hnorm : ∀ ω : Ω, ENNReal.ofReal ((M t ω) ^ 2) = ‖M t ω‖ₑ ^ 2 := by
      intro ω
      rw [enorm_sq_eq_ofReal_sq]
    simp only [hnorm]
    exact le_rfl
  have hliminf_meas : Measurable
      (fun ω : Ω => liminf (fun n : ℕ => ENNReal.ofReal (D n ω)) atTop) :=
    Measurable.liminf fun n => (hD_meas n).ennreal_ofReal
  have hC_lt : ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P < ∞ := by
    have hlt : eLpNorm (M t) 2 P < ∞ := hL2 t
    simpa using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2)
      (by norm_num) (by norm_num) hlt
  have hliminf_int_lt : ∫⁻ ω, liminf (fun n : ℕ => ENNReal.ofReal (D n ω)) atTop ∂P < ∞ := by
    refine lt_of_le_of_lt ?_ hC_lt
    calc ∫⁻ ω, liminf (fun n : ℕ => ENNReal.ofReal (D n ω)) atTop ∂P
        ≤ liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (D n ω) ∂P) atTop := hFatou
      _ ≤ liminf (fun _ : ℕ => ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hD_bound)
      _ = ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P := by simp
  filter_upwards [ae_lt_top hliminf_meas (ne_of_lt hliminf_int_lt), hpt] with ω hltω hptω
  exact lt_of_le_of_lt hptω hltω

/-- Step for [kallenberg2021], Theorem 20.2: for a local `L²`-martingale, the squared jump sum is
almost surely finite at all times. -/
private lemma ae_tsum_sq_pathJump_lt_top_of_isLocalL2Martingale
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∑' s : Set.Iic t, ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 < ∞ := by
  classical
  obtain ⟨τ, hτ, hτL2⟩ := hM.exists_localizing
  have hfin : ∀ᵐ ω ∂P, ∀ n k : ℕ,
      ∑' s : Set.Iic (k : ℝ≥0),
        ‖pathJump (fun r ↦ stoppedProcess M (τ n) r ω) (s : ℝ≥0)‖ₑ ^ 2 < ∞ := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro k
    exact ae_tsum_sq_pathJump_lt_top_of_isL2BoundedMartingale (hτL2 n) (k : ℝ≥0)
  have htop : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 ⊤) := hτ.tendsto_top
  filter_upwards [hfin, htop] with ω hωfin hωtop t
  let k : ℕ := ⌈t⌉₊
  have htk : t ≤ (k : ℝ≥0) := Nat.le_ceil t
  have hmem : ∀ᶠ n in atTop, ((k : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω := by
    have hIoi : ∀ᶠ x in 𝓝 (⊤ : WithTop ℝ≥0), ((k : ℝ≥0) : WithTop ℝ≥0) < x :=
      Ioi_mem_nhds (WithTop.coe_lt_top (k : ℝ≥0))
    exact hωtop.eventually (hIoi.mono fun x hx => le_of_lt hx)
  obtain ⟨n, hn⟩ := hmem.exists
  have hpath : ∀ s : Set.Iic t,
      ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 =
        ‖pathJump (fun r ↦ stoppedProcess M (τ n) r ω) (s : ℝ≥0)‖ₑ ^ 2 := by
    intro s
    have hp : pathJump (fun r ↦ M r ω) (s : ℝ≥0) =
        pathJump (fun r ↦ stoppedProcess M (τ n) r ω) (s : ℝ≥0) := by
      apply pathJump_eq_of_eqOn_Iic
      intro r hr
      have hrt : r ≤ t := hr.trans s.2
      have hrτ : (r : WithTop ℝ≥0) ≤ τ n ω :=
        (WithTop.coe_le_coe.mpr hrt).trans ((WithTop.coe_le_coe.mpr htk).trans hn)
      exact (stoppedProcess_eq_of_le hrτ).symm
    rw [hp]
  have htsum_eq : (∑' s : Set.Iic t, ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2) =
      ∑' s : Set.Iic t, ‖pathJump (fun r ↦ stoppedProcess M (τ n) r ω) (s : ℝ≥0)‖ₑ ^ 2 :=
    tsum_congr hpath
  rw [htsum_eq]
  have hsub : (Set.Iic t : Set ℝ≥0) ⊆ Set.Iic (k : ℝ≥0) := Set.Iic_subset_Iic.mpr htk
  have hmono : (∑' s : Set.Iic t,
        ‖pathJump (fun r ↦ stoppedProcess M (τ n) r ω) (s : ℝ≥0)‖ₑ ^ 2) ≤
      ∑' s : Set.Iic (k : ℝ≥0),
        ‖pathJump (fun r ↦ stoppedProcess M (τ n) r ω) (s : ℝ≥0)‖ₑ ^ 2 := by
    rw [tsum_subtype (Set.Iic t)
          (fun s : ℝ≥0 => ‖pathJump (fun r ↦ stoppedProcess M (τ n) r ω) s‖ₑ ^ 2),
        tsum_subtype (Set.Iic (k : ℝ≥0))
          (fun s : ℝ≥0 => ‖pathJump (fun r ↦ stoppedProcess M (τ n) r ω) s‖ₑ ^ 2)]
    refine ENNReal.tsum_le_tsum fun r => ?_
    by_cases hr : r ∈ Set.Iic t
    · have hrk : r ∈ Set.Iic (k : ℝ≥0) := hsub hr
      simp [Set.indicator_of_mem hr, Set.indicator_of_mem hrk]
    · simp [Set.indicator_of_notMem hr]
  exact lt_of_le_of_lt hmono (hωfin n k)

/-- [kallenberg2021], proof of Theorem 20.2: `E ∑_{s ≤ t} (ΔM_s)² ≤ E M_t²` for a martingale `M` of
`𝓜²`, and almost surely `∑_{s ≤ t} (ΔM_s)² < ∞` for all `t` for a local `L²`-martingale. -/
theorem lintegral_tsum_sq_pathJump_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} :
    (IsL2BoundedMartingale 𝓕 P M → ∀ t : ℝ≥0,
      ∫⁻ ω, ∑' s : Set.Iic t, ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P) ∧
      (IsLocalL2Martingale 𝓕 P M →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∑' s : Set.Iic t, ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 < ∞) := by
  refine ⟨fun hM t => lintegral_tsum_sq_pathJump_le_of_isL2BoundedMartingale hM t, fun hM => ?_⟩
  exact ae_tsum_sq_pathJump_lt_top_of_isLocalL2Martingale hM

/-! ### Adaptedness of a pure jump sum and the first public helper -/

private lemma tendsto_dyadic_tsum_comp_pathJump {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {g : ℝ → ℝ}
    (hg : Continuous g) (hg0 : ∀ᶠ y in 𝓝 (0 : ℝ), g y = 0) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (2 ^ n),
        g (x (dyadicPartition t n (k + 1)) - x (dyadicPartition t n k))) atTop
      (𝓝 (∑' s : Set.Iic t, g (pathJump x (s : ℝ≥0)))) := by
  classical
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hg0
  have hε : 0 < δ / 2 := half_pos hδpos
  let x₁ : ℝ≥0 → Fin 1 → ℝ := fun r _ => x r
  have hx₁ : IsCadlag x₁ := by
    have h := hx.continuous_comp (g := fun y : ℝ => fun _ : Fin 1 => y)
      (continuous_pi fun _ => continuous_id)
    simpa [x₁, Function.comp_def] using h
  let G : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun a b => g (b 0 - a 0)
  have hG : Continuous (Function.uncurry G) := by
    have hcont : Continuous fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => g (p.2 0 - p.1 0) :=
      hg.comp (((continuous_apply 0).comp continuous_snd).sub
        ((continuous_apply 0).comp continuous_fst))
    exact hcont
  have hG0 : ∀ a b : Fin 1 → ℝ, ‖b - a‖ ≤ δ / 2 → G a b = 0 := by
    intro a b hab
    apply hδ
    have h1 : |(b - a) 0| ≤ ‖b - a‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (b - a) 0
    have h2 : |b 0 - a 0| ≤ δ / 2 := by
      simpa [Pi.sub_apply] using h1.trans hab
    have h2lt : |b 0 - a 0| < δ := lt_of_le_of_lt h2 (half_lt_self hδpos)
    simpa [Real.dist_eq] using h2lt
  have hTendsto := tendsto_sum_increments_of_vanishing hx₁ hε hG hG0
    (κ := fun n : ℕ => 2 ^ n) (s := fun n k => dyadicPartition t n k)
    (fun n => dyadicPartition_zero t n) (fun n => dyadicPartition_top t n)
    (fun n k _ => dyadicPartition_mono t n (Nat.le_succ k))
    (tendsto_dyadicPartition_mesh t)
  have hfun : (fun n => ∑ k ∈ Finset.range (2 ^ n),
      G (x₁ (dyadicPartition t n k)) (x₁ (dyadicPartition t n (k + 1)))) =
      fun n => ∑ k ∈ Finset.range (2 ^ n),
        g (x (dyadicPartition t n (k + 1)) - x (dyadicPartition t n k)) := by
    funext n
    apply Finset.sum_congr rfl
    intro k _
    rfl
  have hlim : (∑' r : Set.Iic t, G (Function.leftLim x₁ (r : ℝ≥0)) (x₁ (r : ℝ≥0))) =
      ∑' s : Set.Iic t, g (pathJump x (s : ℝ≥0)) := by
    apply tsum_congr
    intro r
    simp [G, x₁, pathJump, leftLim_apply_of_isCadlag hx₁ 0 (r : ℝ≥0)]
  rwa [hfun, hlim] at hTendsto

/-- Step for [kallenberg2021], Theorem 20.2 (a): for an adapted process `X` with càdlàg paths and
a continuous function `g` vanishing near `0`, the process `∑_{s ≤ t} g(ΔX_s)` is adapted, càdlàg,
of locally finite variation, with jumps `g(ΔX)`. -/
theorem adapted_tsum_comp_pathJump {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} {g : ℝ → ℝ}
    (hX : Adapted 𝓕 X) (hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hg : Continuous g) (hg0 : ∀ᶠ x in 𝓝 (0 : ℝ), g x = 0) :
    Adapted 𝓕 (fun (t : ℝ≥0) (ω : Ω) ↦
        ∑' s : Set.Iic t, g (pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0))) ∧
      (∀ᵐ ω ∂P, IsCadlag fun t : ℝ≥0 ↦
        ∑' s : Set.Iic t, g (pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0))) ∧
      HasLocallyFiniteVariation P (fun (t : ℝ≥0) (ω : Ω) ↦
        ∑' s : Set.Iic t, g (pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0))) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        pathJump (fun r : ℝ≥0 ↦ ∑' s : Set.Iic r,
            g (pathJump (fun q : ℝ≥0 ↦ X q ω) (s : ℝ≥0))) t =
          g (pathJump (fun r : ℝ≥0 ↦ X r ω) t)) := by
  classical
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hg0
  have hg0_val : g 0 = 0 := hδ (by simpa using hδpos)
  have hδhalf : 0 < δ / 2 := half_pos hδpos
  let S : ℝ≥0 → Ω → ℝ := fun t ω =>
    ∑' s : Set.Iic t, g (pathJump (fun r ↦ X r ω) (s : ℝ≥0))
  have hfinite : ∀ ω, IsCadlag (fun t ↦ X t ω) →
      ∀ t : ℝ≥0, {s : ℝ≥0 | s ≤ t ∧ g (pathJump (fun r ↦ X r ω) s) ≠ 0}.Finite := by
    intro ω hω t
    refine (finite_setOf_lt_abs_pathJump hω hδhalf (t := t)).subset ?_
    intro s hs
    refine ⟨hs.1, ?_⟩
    by_contra hle
    have hdist : dist (pathJump (fun r ↦ X r ω) s) 0 < δ := by
      simpa [Real.dist_eq] using lt_of_le_of_lt (not_lt.mp hle) (half_lt_self hδpos)
    exact hs.2 (hδ hdist)
  have hAd : Adapted 𝓕 S := by
    intro t
    let Y : ℕ → Ω → ℝ := fun n ω =>
      ∑ k ∈ Finset.range (2 ^ n),
        g (X (dyadicPartition t n (k + 1)) ω - X (dyadicPartition t n k) ω)
    have hYmeas : ∀ n, Measurable[𝓕 t] (Y n) := by
      intro n
      refine Finset.measurable_sum _ fun k hk => ?_
      have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
      have hk1 : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt hk_lt
      have hk0 : k ≤ 2 ^ n := le_of_lt hk_lt
      have h1 : Measurable[𝓕 t] (fun ω => X (dyadicPartition t n (k + 1)) ω) :=
        (hX _).mono (𝓕.mono (dyadicPartition_le_top t n hk1)) le_rfl
      have h0 : Measurable[𝓕 t] (fun ω => X (dyadicPartition t n k) ω) :=
        (hX _).mono (𝓕.mono (dyadicPartition_le_top t n hk0)) le_rfl
      exact hg.measurable.comp (h1.sub h0)
    have hYtend : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (S t ω)) :=
      hXcad.mono fun ω hω => tendsto_dyadic_tsum_comp_pathJump hω hg hg0 t
    let Z : Ω → ℝ := fun ω => liminf (fun n => Y n ω) atTop
    have hZmeas : Measurable[𝓕 t] Z := Measurable.liminf hYmeas
    have hZS : S t =ᵐ[P] Z := by
      filter_upwards [hYtend] with ω hω
      exact hω.liminf_eq.symm
    exact measurable_of_ae_eq_of_measurable h𝓕 hZmeas hZS
  have hsum : ∀ ω, IsCadlag (fun t ↦ X t ω) →
      ∀ t : ℝ≥0, Summable fun s : Set.Iic t ↦ |g (pathJump (fun r ↦ X r ω) (s : ℝ≥0))| :=
    fun ω hω t ↦ summable_abs_of_finite_setOf_ne_zero (f := fun s ↦ g (pathJump (fun r ↦ X r ω) s)) (hfinite ω hω t)
  have hzero (ω : Ω) : g (pathJump (fun r ↦ X r ω) 0) = 0 := by
    rw [Kallenberg.Internal.Compensator.pathJump_zero, hg0_val]
  refine ⟨hAd, ?_, ?_, ?_⟩
  · filter_upwards [hXcad] with ω hω
    exact isCadlag_tsum_Iic (a := fun s ↦ g (pathJump (fun r ↦ X r ω) s)) (hsum ω hω)
  · filter_upwards [hXcad] with ω hω
    exact locallyBoundedVariationOn_tsum_Iic (a := fun s ↦ g (pathJump (fun r ↦ X r ω) s))
      (hsum ω hω)
  · filter_upwards [hXcad] with ω hω t
    exact pathJump_tsum_Iic (a := fun s ↦ g (pathJump (fun r ↦ X r ω) s)) (hzero ω) (hsum ω hω) t

/-! ### Square-summable jumps and convergence of the truncated square sums -/

private lemma tendsto_sqJumpApprox (y : ℝ) :
    Tendsto (fun m : ℕ => sqJumpApprox (1 / ((m : ℝ) + 1)) y) atTop (𝓝 (y ^ 2)) := by
  by_cases hy : y = 0
  · subst hy
    have hzero : ∀ m : ℕ, sqJumpApprox (1 / ((m : ℝ) + 1)) (0 : ℝ) = 0 := by
      intro m
      apply sqJumpApprox_eq_zero_of_abs_le
      have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
      simpa using le_of_lt hpos
    simp_rw [hzero]
    simp
  · have hypos : 0 < |y| := abs_pos.mpr hy
    have hlim : Tendsto (fun m : ℕ => 2 * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
    have hev : ∀ᶠ m : ℕ in atTop, 2 * (1 / ((m : ℝ) + 1)) ≤ |y| :=
      (hlim.eventually (Iio_mem_nhds hypos)).mono fun m hm => le_of_lt hm
    refine Tendsto.congr' ?_ (tendsto_const_nhds (x := y ^ 2))
    filter_upwards [hev] with m hm
    exact (sqJumpApprox_eq_sq_of_two_mul_le_abs hm).symm

private lemma sqJumpApprox_eventually_zero (m : ℕ) :
    ∀ᶠ x in 𝓝 (0 : ℝ), sqJumpApprox (1 / ((m : ℝ) + 1)) x = 0 := by
  have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have hmem : Metric.ball (0 : ℝ) (1 / ((m : ℝ) + 1)) ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds 0 hpos
  filter_upwards [hmem] with x hx
  apply sqJumpApprox_eq_zero_of_abs_le
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  exact le_of_lt hx

private lemma tendsto_tsum_sqJumpApprox {x : ℝ≥0 → ℝ} {t : ℝ≥0}
    (h : ∑' s : Set.Iic t, ‖pathJump x (s : ℝ≥0)‖ₑ ^ 2 < ∞) :
    Tendsto (fun m : ℕ => ∑' s : Set.Iic t,
        sqJumpApprox (1 / ((m : ℝ) + 1)) (pathJump x (s : ℝ≥0))) atTop
      (𝓝 (∑' s : Set.Iic t, (pathJump x (s : ℝ≥0)) ^ 2)) := by
  have hsumm := summable_sq_of_tsum_enorm_sq_ne_top h.ne
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun s : Set.Iic t => (pathJump x (s : ℝ≥0)) ^ 2) hsumm ?_ ?_
  · intro s
    exact tendsto_sqJumpApprox (pathJump x (s : ℝ≥0))
  · exact Eventually.of_forall fun m s => by
      have hnonneg := sqJumpApprox_nonneg (1 / ((m : ℝ) + 1)) (pathJump x (s : ℝ≥0))
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact sqJumpApprox_le_sq _ _

/-- Step for [kallenberg2021], Theorem 20.2 (b): if an adapted process `X` with càdlàg paths has
square-summable jumps on `[0, t]` almost surely for every `t`, then `S_t = ∑_{s ≤ t} (ΔX_s)²` is
adapted, nondecreasing and right-continuous, with jumps `ΔS_t = (ΔX_t)²`. -/
theorem adapted_tsum_sq_pathJump {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X) (hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∑' s : Set.Iic t, ‖pathJump (fun r ↦ X r ω) (s : ℝ≥0)‖ₑ ^ 2 < ∞) :
    Adapted 𝓕 (fun (t : ℝ≥0) (ω : Ω) ↦
        ∑' s : Set.Iic t, (pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0)) ^ 2) ∧
      (∀ᵐ ω ∂P, Monotone fun t : ℝ≥0 ↦
        ∑' s : Set.Iic t, (pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0)) ^ 2) ∧
      (∀ᵐ ω ∂P, IsRightContinuous fun t : ℝ≥0 ↦
        ∑' s : Set.Iic t, (pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0)) ^ 2) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        pathJump (fun r : ℝ≥0 ↦ ∑' s : Set.Iic r,
            (pathJump (fun q : ℝ≥0 ↦ X q ω) (s : ℝ≥0)) ^ 2) t =
          (pathJump (fun r : ℝ≥0 ↦ X r ω) t) ^ 2) := by
  classical
  have hsumm : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Summable fun s : Set.Iic t => (pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0)) ^ 2 := by
    filter_upwards [hfin] with ω hω t
    exact summable_sq_of_tsum_enorm_sq_ne_top (hω t).ne
  have hAd : Adapted 𝓕 (fun (t : ℝ≥0) (ω : Ω) ↦
      ∑' s : Set.Iic t, (pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0)) ^ 2) := by
    intro t
    let Sm : ℕ → Ω → ℝ := fun m ω =>
      ∑' s : Set.Iic t,
        sqJumpApprox (1 / ((m : ℝ) + 1)) (pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0))
    have hYmeas : ∀ m : ℕ, Measurable[𝓕 t] (Sm m) := by
      intro m
      exact (adapted_tsum_comp_pathJump h𝓕 hX hXcad
        (continuous_sqJumpApprox _) (sqJumpApprox_eventually_zero m)).1 t
    have hYtend : ∀ᵐ ω ∂P, Tendsto (fun m => Sm m ω) atTop
        (𝓝 (∑' s : Set.Iic t, (pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0)) ^ 2)) := by
      filter_upwards [hfin] with ω hω
      exact tendsto_tsum_sqJumpApprox (hω t)
    let Z : Ω → ℝ := fun ω => liminf (fun m => Sm m ω) atTop
    have hZmeas : Measurable[𝓕 t] Z := Measurable.liminf hYmeas
    have hZS : (fun ω => ∑' s : Set.Iic t,
        (pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0)) ^ 2) =ᵐ[P] Z := by
      filter_upwards [hYtend] with ω hω
      exact hω.liminf_eq.symm
    exact measurable_of_ae_eq_of_measurable h𝓕 hZmeas hZS
  have hsq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Summable fun s : Set.Iic t => |(pathJump (fun r : ℝ≥0 ↦ X r ω) (s : ℝ≥0)) ^ 2| :=
    hsumm.mono fun ω hω t ↦ (hω t).abs
  have hzero (ω : Ω) : pathJump (fun r ↦ X r ω) 0 ^ 2 = 0 := by
    rw [Kallenberg.Internal.Compensator.pathJump_zero, zero_pow two_ne_zero]
  refine ⟨hAd, ?_, ?_, ?_⟩
  · filter_upwards [hsumm] with ω hω
    exact monotone_tsum_Iic_of_nonneg (b := fun s ↦ pathJump (fun r ↦ X r ω) s ^ 2)
      (fun s ↦ sq_nonneg _) hω
  · filter_upwards [hsq] with ω hω
    exact (isCadlag_tsum_Iic (a := fun s ↦ pathJump (fun r ↦ X r ω) s ^ 2) hω).isRightContinuous
  · filter_upwards [hsq] with ω hω t
    exact pathJump_tsum_Iic (a := fun s ↦ pathJump (fun r ↦ X r ω) s ^ 2) (hzero ω) hω t

end Kallenberg.Internal.Semimartingales
