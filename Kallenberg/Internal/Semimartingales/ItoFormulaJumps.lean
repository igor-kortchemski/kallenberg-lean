/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.StochasticCalculus.ItoFormulaChecks
public import Kallenberg.Internal.Semimartingales.JumpSums
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths
public import Kallenberg.Internal.Semimartingales.CadlagPaths

/-! # Itô's formula with jumps in ℝ^d (Theorem 20.7)

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SubstitutionRule`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-- The second-order Taylor remainder. -/
private noncomputable def taylorRemainder {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (x y : Fin d → ℝ) : ℝ :=
  f y - f x - ∑ i, partialDeriv i f x * (y i - x i) -
    (1 / 2) * ∑ i, ∑ j, partialDeriv i (partialDeriv j f) x * (y i - x i) * (y j - x j)

private lemma sum_sum_abs_mul_le_sq {d : ℕ} (h : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, |h i * h j| ≤ (d : ℝ) ^ 2 * ∑ i : Fin d, (h i) ^ 2 := by
  have hterm : ∀ i j : Fin d, |h i * h j| ≤ ∑ k : Fin d, (h k) ^ 2 := by
    intro i j
    have hi : (h i) ^ 2 ≤ ∑ k : Fin d, (h k) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin d => (h k) ^ 2)
        (fun k _ => sq_nonneg (h k)) (Finset.mem_univ i)
    have hj : (h j) ^ 2 ≤ ∑ k : Fin d, (h k) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin d => (h k) ^ 2)
        (fun k _ => sq_nonneg (h k)) (Finset.mem_univ j)
    have hamgm : |h i * h j| ≤ ((h i) ^ 2 + (h j) ^ 2) / 2 := by
      rw [abs_mul]
      have h1 : 0 ≤ (|h i| - |h j|) ^ 2 := sq_nonneg _
      have h2 : |h i| * |h i| = (h i) ^ 2 := by rw [← sq, sq_abs]
      have h3 : |h j| * |h j| = (h j) ^ 2 := by rw [← sq, sq_abs]
      nlinarith
    linarith
  calc ∑ i : Fin d, ∑ j : Fin d, |h i * h j|
      ≤ ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, (h k) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (d : ℝ) ^ 2 * ∑ k : Fin d, (h k) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
        ring

private lemma secondDerivModulus_bddAbove {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (m : ℕ) (δ : ℝ) :
    BddAbove (insert (0 : ℝ) { r : ℝ | ∃ x z : Fin d → ℝ, ‖x‖ ≤ (m : ℝ) ∧ ‖z‖ ≤ (m : ℝ) ∧
      dist z x ≤ δ ∧ ∃ i j : Fin d,
      r = |partialDeriv i (partialDeriv j f) z - partialDeriv i (partialDeriv j f) x| }) := by
  let G : (Fin d → ℝ) → ℝ := fun x => ∑ i, ∑ j, |partialDeriv i (partialDeriv j f) x|
  have hGcont : Continuous G := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (continuous_hessian_entry hf i j).abs
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (m : ℝ)).exists_bound_of_continuousOn
    hGcont.continuousOn
  have hC_nonneg : 0 ≤ C := by
    have h0 : (0 : Fin d → ℝ) ∈ Metric.closedBall (0 : Fin d → ℝ) (m : ℝ) := by simp
    exact (norm_nonneg (G 0)).trans (hC 0 h0)
  refine ⟨2 * C, ?_⟩
  intro r hr
  rcases hr with rfl | ⟨x, z, hx, hz, hdist, i, j, rfl⟩
  · linarith
  · have hxK : x ∈ Metric.closedBall (0 : Fin d → ℝ) (m : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hzK : z ∈ Metric.closedBall (0 : Fin d → ℝ) (m : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hGx_norm : ‖G x‖ ≤ C := hC x hxK
    have hGz_norm : ‖G z‖ ≤ C := hC z hzK
    have hGx : G x ≤ C := by
      have hGx_nonneg : 0 ≤ G x := Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => abs_nonneg _
      simpa [Real.norm_eq_abs, abs_of_nonneg hGx_nonneg] using hGx_norm
    have hGz : G z ≤ C := by
      have hGz_nonneg : 0 ≤ G z := Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => abs_nonneg _
      simpa [Real.norm_eq_abs, abs_of_nonneg hGz_nonneg] using hGz_norm
    have hterm_x : |partialDeriv i (partialDeriv j f) x| ≤ G x := by
      refine (Finset.single_le_sum (f := fun j' => |partialDeriv i (partialDeriv j' f) x|)
        (fun j' _ => abs_nonneg _) (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum (f := fun i' => ∑ j', |partialDeriv i' (partialDeriv j' f) x|)
        (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg _) (Finset.mem_univ i)
    have hterm_z : |partialDeriv i (partialDeriv j f) z| ≤ G z := by
      refine (Finset.single_le_sum (f := fun j' => |partialDeriv i (partialDeriv j' f) z|)
        (fun j' _ => abs_nonneg _) (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum (f := fun i' => ∑ j', |partialDeriv i' (partialDeriv j' f) z|)
        (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg _) (Finset.mem_univ i)
    have htri : |partialDeriv i (partialDeriv j f) z - partialDeriv i (partialDeriv j f) x| ≤
        |partialDeriv i (partialDeriv j f) z| + |partialDeriv i (partialDeriv j f) x| := by
      calc |partialDeriv i (partialDeriv j f) z - partialDeriv i (partialDeriv j f) x|
          = |partialDeriv i (partialDeriv j f) z + (-(partialDeriv i (partialDeriv j f) x))| := by
            ring_nf
        _ ≤ |partialDeriv i (partialDeriv j f) z| +
              |-(partialDeriv i (partialDeriv j f) x)| := abs_add_le _ _
        _ = |partialDeriv i (partialDeriv j f) z| + |partialDeriv i (partialDeriv j f) x| := by
            simp
    calc |partialDeriv i (partialDeriv j f) z - partialDeriv i (partialDeriv j f) x|
        ≤ |partialDeriv i (partialDeriv j f) z| +
            |partialDeriv i (partialDeriv j f) x| := htri
      _ ≤ G z + G x := add_le_add hterm_z hterm_x
      _ ≤ C + C := add_le_add hGz hGx
      _ = 2 * C := by ring

private lemma secondDerivModulus_bound {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {m : ℕ} {δ : ℝ} {x z : Fin d → ℝ} {i j : Fin d}
    (hx : ‖x‖ ≤ (m : ℝ)) (hz : ‖z‖ ≤ (m : ℝ)) (hdist : dist z x ≤ δ) :
    |partialDeriv i (partialDeriv j f) z - partialDeriv i (partialDeriv j f) x| ≤
      secondDerivModulus f m δ := by
  refine le_csSup (secondDerivModulus_bddAbove hf m δ) ?_
  exact Or.inr ⟨x, z, hx, hz, hdist, i, j, rfl⟩

private lemma secondDerivModulus_nonneg {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (m : ℕ) (δ : ℝ) : 0 ≤ secondDerivModulus f m δ := by
  refine le_csSup (secondDerivModulus_bddAbove hf m δ) ?_
  exact Set.mem_insert 0 _

private lemma tendsto_secondDerivModulus_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (m : ℕ) :
    Tendsto (fun δ : ℝ => secondDerivModulus f m δ) (𝓝 0) (𝓝 0) := by
  let Hess : (Fin d → ℝ) → (Fin d → Fin d → ℝ) :=
    fun x i j => partialDeriv i (partialDeriv j f) x
  have hHess_cont : Continuous Hess :=
    continuous_pi fun i => continuous_pi fun j => continuous_hessian_entry hf i j
  have hunif : UniformContinuousOn Hess (Metric.closedBall (0 : Fin d → ℝ) (m : ℝ)) :=
    (isCompact_closedBall (0 : Fin d → ℝ) (m : ℝ)).uniformContinuousOn_of_continuous hHess_cont.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 hunif (ε / 2) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hηpos] with δ hδ
  rw [Real.dist_eq, sub_zero]
  have hδlt : δ < η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
    exact (abs_lt.mp hδ).2
  have hsup_le : secondDerivModulus f m δ ≤ ε / 2 := by
    refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
    intro r hr
    rcases hr with rfl | ⟨x, z, hx, hz, hdist, i, j, rfl⟩
    · linarith
    · have hxK : x ∈ Metric.closedBall (0 : Fin d → ℝ) (m : ℝ) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hzK : z ∈ Metric.closedBall (0 : Fin d → ℝ) (m : ℝ) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hdist_lt : dist z x < η := hdist.trans_lt hδlt
      have hHdist : dist (Hess z) (Hess x) < ε / 2 := hη z hzK x hxK hdist_lt
      have hcoord : |partialDeriv i (partialDeriv j f) z - partialDeriv i (partialDeriv j f) x| ≤
          ‖Hess z - Hess x‖ := by
        have h1 : |partialDeriv i (partialDeriv j f) z - partialDeriv i (partialDeriv j f) x| =
            ‖(Hess z - Hess x) i j‖ := by
          simp [Hess, Real.norm_eq_abs]
        rw [h1]
        exact (norm_le_pi_norm ((Hess z - Hess x) i) j).trans (norm_le_pi_norm (Hess z - Hess x) i)
      exact hcoord.trans hHdist.le
  have hval_nonneg := secondDerivModulus_nonneg hf m δ
  rw [abs_of_nonneg hval_nonneg]
  linarith

private lemma abs_taylorRemainder_le {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {x y : Fin d → ℝ} {w : ℝ}
    (hosc : ∀ c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 → ∀ i j : Fin d,
      |partialDeriv i (partialDeriv j f) (x + c • (y - x)) -
        partialDeriv i (partialDeriv j f) x| ≤ w) :
    |taylorRemainder f x y| ≤ (1 / 2) * w *
      (∑ i, ∑ j, |(y i - x i) * (y j - x j)|) := by
  exact taylor_second_order_bound hf x y hosc

private lemma abs_taylorRemainder_le_modulus {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {m : ℕ} {δ : ℝ} {x y : Fin d → ℝ}
    (hx : ‖x‖ ≤ (m : ℝ)) (hy : ‖y‖ ≤ (m : ℝ)) (hdist : dist y x ≤ δ) :
    |taylorRemainder f x y| ≤ (1 / 2) * secondDerivModulus f m δ *
      (∑ i, ∑ j, |(y i - x i) * (y j - x j)|) := by
  apply abs_taylorRemainder_le hf
  intro c hc i j
  have hxK : x ∈ Metric.closedBall (0 : Fin d → ℝ) (m : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hyK : y ∈ Metric.closedBall (0 : Fin d → ℝ) (m : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hseg : x + c • (y - x) ∈ Metric.closedBall (0 : Fin d → ℝ) (m : ℝ) := by
    apply (convex_closedBall (0 : Fin d → ℝ) (m : ℝ)).segment_subset hxK hyK
    refine ⟨1 - c, c, sub_nonneg.2 hc.2, hc.1, by ring, ?_⟩
    module
  have hnorm : ‖x + c • (y - x)‖ ≤ (m : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hseg
  have hdist' : dist (x + c • (y - x)) x ≤ δ := by
    have heq : dist (x + c • (y - x)) x = c * dist y x := by
      simp [dist_eq_norm, norm_smul, abs_of_nonneg hc.1]
    rw [heq]
    exact (mul_le_of_le_one_left dist_nonneg hc.2).trans hdist
  exact secondDerivModulus_bound hf hx hnorm hdist'

private lemma continuous_taylorRemainder {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (Function.uncurry (taylorRemainder f)) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hp (i : Fin d) : Continuous (partialDeriv i f) := continuous_partialDeriv i hf1
  have hh (i j : Fin d) : Continuous (partialDeriv i (partialDeriv j f)) :=
    continuous_hessian_entry hf i j
  unfold taylorRemainder Function.uncurry
  fun_prop

private noncomputable def jumpCutoff (ε r : ℝ) : ℝ := max 0 (min 1 ((r - ε) / ε))

private lemma continuous_jumpCutoff (ε : ℝ) : Continuous (jumpCutoff ε) := by
  unfold jumpCutoff
  fun_prop

private lemma jumpCutoff_nonneg (ε r : ℝ) : 0 ≤ jumpCutoff ε r := by
  exact le_max_left _ _

private lemma jumpCutoff_le_one (ε r : ℝ) : jumpCutoff ε r ≤ 1 := by
  exact max_le (by norm_num) (min_le_left _ _)

private lemma jumpCutoff_eq_zero {ε r : ℝ} (hε : 0 < ε) (hr : r ≤ ε) : jumpCutoff ε r = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr) hε.le)

private lemma jumpCutoff_eq_one {ε r : ℝ} (hε : 0 < ε) (hr : 2 * ε ≤ r) : jumpCutoff ε r = 1 := by
  have hq : 1 ≤ (r - ε) / ε := (le_div_iff₀ hε).2 (by linarith)
  simp [jumpCutoff, min_eq_left hq]

private noncomputable def cutTaylorRemainder {d : ℕ} (ε : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x y : Fin d → ℝ) : ℝ := jumpCutoff ε ‖y - x‖ * taylorRemainder f x y

private lemma continuous_cutTaylorRemainder {d : ℕ} {ε : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (Function.uncurry (cutTaylorRemainder ε f)) := by
  apply Continuous.mul
  · exact (continuous_jumpCutoff ε).comp
      (continuous_norm.comp (continuous_snd.sub continuous_fst))
  · exact continuous_taylorRemainder hf

private lemma cutTaylorRemainder_eq_zero {d : ℕ} {ε : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hε : 0 < ε) {x y : Fin d → ℝ} (hxy : ‖y - x‖ ≤ ε) : cutTaylorRemainder ε f x y = 0 := by
  simp [cutTaylorRemainder, jumpCutoff_eq_zero hε hxy]

private lemma taylorRemainder_sub_cut_eq_zero {d : ℕ} {ε : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hε : 0 < ε) {x y : Fin d → ℝ} (hxy : 2 * ε ≤ ‖y - x‖) :
    taylorRemainder f x y - cutTaylorRemainder ε f x y = 0 := by
  simp [cutTaylorRemainder, jumpCutoff_eq_one hε hxy]

private lemma abs_taylorRemainder_sub_cut_le {d : ℕ} {ε : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {m : ℕ} {x y : Fin d → ℝ}
    (hx : ‖x‖ ≤ (m : ℝ)) (hy : ‖y‖ ≤ (m : ℝ)) (hdist : dist y x ≤ 2 * ε) :
    |taylorRemainder f x y - cutTaylorRemainder ε f x y| ≤
      (1 / 2) * secondDerivModulus f m (2 * ε) *
        (∑ i, ∑ j, |(y i - x i) * (y j - x j)|) := by
  have hR := abs_taylorRemainder_le_modulus hf hx hy hdist
  have hc0 := jumpCutoff_nonneg ε ‖y - x‖
  have hc1 := jumpCutoff_le_one ε ‖y - x‖
  have heq : taylorRemainder f x y - cutTaylorRemainder ε f x y =
      (1 - jumpCutoff ε ‖y - x‖) * taylorRemainder f x y := by
    unfold cutTaylorRemainder
    ring
  rw [heq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - jumpCutoff ε ‖y - x‖)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hR

private noncomputable def jumpSquare {d : ℕ} (x : ℝ≥0 → Fin d → ℝ) (s : ℝ≥0) : ℝ :=
  ∑ i, (x s i - Function.leftLim x s i) ^ 2

private noncomputable def incrementSquare {d : ℕ} (x : ℝ≥0 → Fin d → ℝ) (a b : ℝ≥0) : ℝ :=
  ∑ i, (x b i - x a i) ^ 2

private lemma jumpSquare_nonneg {d : ℕ} (x : ℝ≥0 → Fin d → ℝ) (s : ℝ≥0) :
    0 ≤ jumpSquare x s := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma incrementSquare_nonneg {d : ℕ} (x : ℝ≥0 → Fin d → ℝ) (a b : ℝ≥0) :
    0 ≤ incrementSquare x a b := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma exists_nat_norm_path_leftLim_le {d : ℕ} {x : ℝ≥0 → Fin d → ℝ}
    (hx : IsCadlag x) (t : ℝ≥0) :
    ∃ m : ℕ, (∀ s ≤ t, ‖x s‖ ≤ (m : ℝ)) ∧
      ∀ s ≤ t, ‖Function.leftLim x s‖ ≤ (m : ℝ) := by
  obtain ⟨M, hM⟩ :=
    (isBounded_image_of_isCadlag_of_isCompact hx isCompact_Icc).exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_gt M
  have hpath : ∀ s ≤ t, ‖x s‖ ≤ (m : ℝ) := by
    intro s hs
    exact (hM (x s) ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans hm.le
  refine ⟨m, hpath, fun s hs => ?_⟩
  by_cases hbot : 𝓝[<] s = ⊥
  · rw [leftLim_eq_of_eq_bot _ hbot]
    exact hpath s hs
  · have hne : (𝓝[<] s).NeBot := neBot_iff.2 hbot
    apply le_of_tendsto (tendsto_norm.comp (hx.tendsto_nhdsLT_leftLim s))
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hpath r ((le_of_lt hr).trans hs)

private lemma dist_path_leftLim_le {d : ℕ} {x : ℝ≥0 → Fin d → ℝ} {m : ℕ} {s : ℝ≥0}
    (hx : ‖x s‖ ≤ (m : ℝ)) (hxl : ‖Function.leftLim x s‖ ≤ (m : ℝ)) :
    dist (x s) (Function.leftLim x s) ≤ 2 * (m : ℝ) := by
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith)

private lemma summable_abs_taylorRemainder {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {x : ℝ≥0 → Fin d → ℝ} {t : ℝ≥0} {m : ℕ}
    (hx : ∀ s ≤ t, ‖x s‖ ≤ (m : ℝ)) (hxl : ∀ s ≤ t, ‖Function.leftLim x s‖ ≤ (m : ℝ))
    (hsq : Summable fun s : Set.Iic t => jumpSquare x (s : ℝ≥0)) :
    Summable fun s : Set.Iic t => |taylorRemainder f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0))| := by
  let C : ℝ := (1 / 2) * secondDerivModulus f m (2 * (m : ℝ)) * (d : ℝ) ^ 2
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (by norm_num) (secondDerivModulus_nonneg hf m _)) (sq_nonneg _)
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (g := fun s : Set.Iic t =>
    |taylorRemainder f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0))|)
    (f := fun s : Set.Iic t => C * jumpSquare x (s : ℝ≥0))
  · intro s
    calc |taylorRemainder f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0))|
        ≤ (1 / 2) * secondDerivModulus f m (2 * (m : ℝ)) *
          (∑ i, ∑ j, |(x (s : ℝ≥0) i - Function.leftLim x (s : ℝ≥0) i) *
            (x (s : ℝ≥0) j - Function.leftLim x (s : ℝ≥0) j)|) :=
          abs_taylorRemainder_le_modulus hf (hxl s s.2) (hx s s.2)
            (dist_path_leftLim_le (hx s s.2) (hxl s s.2))
      _ ≤ (1 / 2) * secondDerivModulus f m (2 * (m : ℝ)) *
          ((d : ℝ) ^ 2 * jumpSquare x (s : ℝ≥0)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num)
          (secondDerivModulus_nonneg hf m _))
        exact sum_sum_abs_mul_le_sq _
      _ = C * jumpSquare x (s : ℝ≥0) := by simp only [C]; ring
  · exact hsq.mul_left C

private lemma summable_taylorRemainder {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {x : ℝ≥0 → Fin d → ℝ} {t : ℝ≥0} {m : ℕ}
    (hx : ∀ s ≤ t, ‖x s‖ ≤ (m : ℝ)) (hxl : ∀ s ≤ t, ‖Function.leftLim x s‖ ≤ (m : ℝ))
    (hsq : Summable fun s : Set.Iic t => jumpSquare x (s : ℝ≥0)) :
    Summable fun s : Set.Iic t => taylorRemainder f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0)) :=
  Summable.of_norm (summable_abs_taylorRemainder hf hx hxl hsq)

private lemma summable_cutTaylorRemainder {d : ℕ} {ε : ℝ} {f : (Fin d → ℝ) → ℝ}
    {x : ℝ≥0 → Fin d → ℝ} (hx : IsCadlag x) (hε : 0 < ε) (t : ℝ≥0) :
    Summable fun s : Set.Iic t => cutTaylorRemainder ε f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0)) := by
  apply summable_of_hasFiniteSupport
  have hfin : (Subtype.val ⁻¹' {s : ℝ≥0 | s ≤ t ∧ ε < ‖x s - Function.leftLim x s‖} :
      Set (Set.Iic t)).Finite :=
    (finite_setOf_lt_norm_jump hx hε (t := t)).preimage Subtype.val_injective.injOn
  apply hfin.subset
  intro s hs
  simp only [Function.mem_support] at hs
  refine ⟨s.2, ?_⟩
  by_contra hle
  exact hs (cutTaylorRemainder_eq_zero hε (not_lt.mp hle))

private lemma abs_sum_taylorRemainder_sub_cut_le {d : ℕ} {ε : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hε : 0 < ε) {m : ℕ}
    {κ : ℕ} {a b : ℕ → Fin d → ℝ} (ha : ∀ k < κ, ‖a k‖ ≤ (m : ℝ))
    (hb : ∀ k < κ, ‖b k‖ ≤ (m : ℝ)) :
    |∑ k ∈ Finset.range κ, (taylorRemainder f (a k) (b k) - cutTaylorRemainder ε f (a k) (b k))| ≤
      ((1 / 2) * secondDerivModulus f m (2 * ε) * (d : ℝ) ^ 2) *
        ∑ k ∈ Finset.range κ, ∑ i, (b k i - a k i) ^ 2 := by
  let C : ℝ := (1 / 2) * secondDerivModulus f m (2 * ε) * (d : ℝ) ^ 2
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (by norm_num) (secondDerivModulus_nonneg hf m _)) (sq_nonneg _)
  calc |∑ k ∈ Finset.range κ, (taylorRemainder f (a k) (b k) - cutTaylorRemainder ε f (a k) (b k))|
      ≤ ∑ k ∈ Finset.range κ, |taylorRemainder f (a k) (b k) - cutTaylorRemainder ε f (a k) (b k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range κ, C * ∑ i, (b k i - a k i) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hklt := Finset.mem_range.mp hk
      by_cases hlarge : 2 * ε ≤ ‖b k - a k‖
      · rw [taylorRemainder_sub_cut_eq_zero hε hlarge, abs_zero]
        exact mul_nonneg hC (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · have hdist : dist (b k) (a k) ≤ 2 * ε := by simpa [dist_eq_norm] using le_of_not_ge hlarge
        calc |taylorRemainder f (a k) (b k) - cutTaylorRemainder ε f (a k) (b k)|
            ≤ (1 / 2) * secondDerivModulus f m (2 * ε) *
              (∑ i, ∑ j, |(b k i - a k i) * (b k j - a k j)|) :=
              abs_taylorRemainder_sub_cut_le hf (ha k hklt) (hb k hklt) hdist
          _ ≤ C * ∑ i, (b k i - a k i) ^ 2 := by
            dsimp only [C]
            have hmod : 0 ≤ (1 / 2) * secondDerivModulus f m (2 * ε) :=
              mul_nonneg (by norm_num) (secondDerivModulus_nonneg hf m _)
            calc (1 / 2) * secondDerivModulus f m (2 * ε) *
                (∑ i, ∑ j, |(b k i - a k i) * (b k j - a k j)|)
                ≤ (1 / 2) * secondDerivModulus f m (2 * ε) *
                  ((d : ℝ) ^ 2 * ∑ i, (b k i - a k i) ^ 2) :=
                    mul_le_mul_of_nonneg_left (sum_sum_abs_mul_le_sq _) hmod
              _ = (1 / 2) * secondDerivModulus f m (2 * ε) * (d : ℝ) ^ 2 *
                  ∑ i, (b k i - a k i) ^ 2 := by ring
    _ = C * ∑ k ∈ Finset.range κ, ∑ i, (b k i - a k i) ^ 2 := by rw [Finset.mul_sum]

private lemma abs_tsum_taylorRemainder_sub_cut_le {d : ℕ} {ε : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hε : 0 < ε)
    {x : ℝ≥0 → Fin d → ℝ} (hx : IsCadlag x) {t : ℝ≥0} {m : ℕ}
    (hxp : ∀ s ≤ t, ‖x s‖ ≤ (m : ℝ)) (hxl : ∀ s ≤ t, ‖Function.leftLim x s‖ ≤ (m : ℝ))
    (hsq : Summable fun s : Set.Iic t => jumpSquare x (s : ℝ≥0)) :
    |(∑' s : Set.Iic t, (taylorRemainder f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0)) -
      cutTaylorRemainder ε f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0))))| ≤
      ((1 / 2) * secondDerivModulus f m (2 * ε) * (d : ℝ) ^ 2) *
        ∑' s : Set.Iic t, jumpSquare x (s : ℝ≥0) := by
  let C : ℝ := (1 / 2) * secondDerivModulus f m (2 * ε) * (d : ℝ) ^ 2
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (by norm_num) (secondDerivModulus_nonneg hf m _)) (sq_nonneg _)
  have hR := summable_taylorRemainder hf hxp hxl hsq
  have hRc := summable_cutTaylorRemainder (f := f) hx hε t
  have hdiff := hR.sub hRc
  calc |(∑' s : Set.Iic t, (taylorRemainder f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0)) -
      cutTaylorRemainder ε f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0))))|
      = ‖∑' s : Set.Iic t, (taylorRemainder f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0)) -
        cutTaylorRemainder ε f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0)))‖ := by
          rw [Real.norm_eq_abs]
    _ ≤ ∑' s : Set.Iic t, ‖taylorRemainder f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0)) -
        cutTaylorRemainder ε f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0))‖ :=
        norm_tsum_le_tsum_norm hdiff.norm
    _ ≤ ∑' s : Set.Iic t, C * jumpSquare x (s : ℝ≥0) := by
      apply Summable.tsum_le_tsum _ hdiff.norm (hsq.mul_left C)
      intro s
      rw [Real.norm_eq_abs]
      by_cases hlarge : 2 * ε ≤ ‖x (s : ℝ≥0) - Function.leftLim x (s : ℝ≥0)‖
      · rw [taylorRemainder_sub_cut_eq_zero hε hlarge, abs_zero]
        exact mul_nonneg hC (jumpSquare_nonneg _ _)
      · have hdist : dist (x (s : ℝ≥0)) (Function.leftLim x (s : ℝ≥0)) ≤ 2 * ε := by
          simpa [dist_eq_norm] using le_of_not_ge hlarge
        calc |taylorRemainder f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0)) -
            cutTaylorRemainder ε f (Function.leftLim x (s : ℝ≥0)) (x (s : ℝ≥0))|
            ≤ (1 / 2) * secondDerivModulus f m (2 * ε) *
              (∑ i, ∑ j, |(x (s : ℝ≥0) i - Function.leftLim x (s : ℝ≥0) i) *
                (x (s : ℝ≥0) j - Function.leftLim x (s : ℝ≥0) j)|) :=
              abs_taylorRemainder_sub_cut_le hf (hxl s s.2) (hxp s s.2) hdist
          _ ≤ C * jumpSquare x (s : ℝ≥0) := by
            dsimp only [C]
            have hmod : 0 ≤ (1 / 2) * secondDerivModulus f m (2 * ε) :=
              mul_nonneg (by norm_num) (secondDerivModulus_nonneg hf m _)
            calc (1 / 2) * secondDerivModulus f m (2 * ε) *
                (∑ i, ∑ j, |(x (s : ℝ≥0) i - Function.leftLim x (s : ℝ≥0) i) *
                  (x (s : ℝ≥0) j - Function.leftLim x (s : ℝ≥0) j)|)
                ≤ (1 / 2) * secondDerivModulus f m (2 * ε) *
                  ((d : ℝ) ^ 2 * jumpSquare x (s : ℝ≥0)) :=
                    mul_le_mul_of_nonneg_left (sum_sum_abs_mul_le_sq _) hmod
              _ = (1 / 2) * secondDerivModulus f m (2 * ε) * (d : ℝ) ^ 2 *
                  jumpSquare x (s : ℝ≥0) := by ring
    _ = C * ∑' s : Set.Iic t, jumpSquare x (s : ℝ≥0) := tsum_mul_left

private lemma tendsto_sum_taylorRemainder {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {x : ℝ≥0 → Fin d → ℝ} (hx : IsCadlag x)
    {t : ℝ≥0} {κ : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0}
    (hs0 : ∀ n, s n 0 = 0) (hst : ∀ n, s n (κ n) = t)
    (hmono : ∀ n, ∀ k < κ n, s n k ≤ s n (k + 1))
    (hmesh : Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 0))
    {q : ℝ} (hQ : Tendsto (fun n => ∑ k ∈ Finset.range (κ n), incrementSquare x (s n k) (s n (k + 1)))
      atTop (𝓝 q))
    (hsq : Summable fun r : Set.Iic t => jumpSquare x (r : ℝ≥0)) :
    Tendsto (fun n => ∑ k ∈ Finset.range (κ n),
      taylorRemainder f (x (s n k)) (x (s n (k + 1)))) atTop
      (𝓝 (∑' r : Set.Iic t, taylorRemainder f (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0)))) := by
  classical
  obtain ⟨m, hxp, hxl⟩ := exists_nat_norm_path_leftLim_le hx t
  obtain ⟨K, hK⟩ := hQ.bddAbove_range
  have hQK (n : ℕ) : (∑ k ∈ Finset.range (κ n), incrementSquare x (s n k) (s n (k + 1))) ≤ K :=
    hK ⟨n, rfl⟩
  have hK0 : 0 ≤ K := by
    exact (Finset.sum_nonneg fun k _ => incrementSquare_nonneg _ _ _).trans (hQK 0)
  let J : ℝ := ∑' r : Set.Iic t, jumpSquare x (r : ℝ≥0)
  have hJ : 0 ≤ J := tsum_nonneg fun r => jumpSquare_nonneg _ _
  let A : ℝ → ℝ := fun ε => (1 / 2) * secondDerivModulus f m (2 * ε) * (d : ℝ) ^ 2
  let B : ℝ := K + J + 1
  let E : ℝ → ℝ := fun ε => A ε * B
  have hA_nonneg (ε : ℝ) : 0 ≤ A ε := mul_nonneg
    (mul_nonneg (by norm_num) (secondDerivModulus_nonneg hf m _)) (sq_nonneg _)
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have htwo : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hmod := (tendsto_secondDerivModulus_zero hf m).comp htwo
  have hA : Tendsto A (𝓝 0) (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hmod).mul
      (tendsto_const_nhds (x := (d : ℝ) ^ 2))
    simpa [A] using h
  have hE : Tendsto E (𝓝 0) (𝓝 0) := by
    simpa [E] using hA.mul (tendsto_const_nhds (x := B))
  have hR := summable_taylorRemainder hf hxp hxl hsq
  rw [Metric.tendsto_nhds]
  intro η hη
  have hEv : ∀ᶠ ε in 𝓝 (0 : ℝ), dist (E ε) 0 < η / 3 :=
    Metric.tendsto_nhds.1 hE (η / 3) (by positivity)
  obtain ⟨δ, hδ, hEδ⟩ := Metric.eventually_nhds_iff.mp hEv
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hEε : dist (E ε) 0 < η / 3 := by
    apply hEδ
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    dsimp [ε]
    linarith
  have hE_nonneg : 0 ≤ E ε := mul_nonneg (hA_nonneg ε) hB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hE_nonneg] at hEε
  have hcut : Tendsto (fun n => ∑ k ∈ Finset.range (κ n),
      cutTaylorRemainder ε f (x (s n k)) (x (s n (k + 1)))) atTop
      (𝓝 (∑' r : Set.Iic t, cutTaylorRemainder ε f (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0)))) :=
    tendsto_sum_increments_of_vanishing hx hε (continuous_cutTaylorRemainder hf)
      (fun a b hab => cutTaylorRemainder_eq_zero hε hab) hs0 hst hmono hmesh
  have hcut_ev : ∀ᶠ n in atTop, dist
      (∑ k ∈ Finset.range (κ n), cutTaylorRemainder ε f (x (s n k)) (x (s n (k + 1))))
      (∑' r : Set.Iic t, cutTaylorRemainder ε f (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0))) < η / 3 :=
    Metric.tendsto_nhds.1 hcut (η / 3) (by positivity)
  filter_upwards [hcut_ev] with n hn
  let Rn : ℝ := ∑ k ∈ Finset.range (κ n), taylorRemainder f (x (s n k)) (x (s n (k + 1)))
  let Cn : ℝ := ∑ k ∈ Finset.range (κ n), cutTaylorRemainder ε f (x (s n k)) (x (s n (k + 1)))
  let Rt : ℝ := ∑' r : Set.Iic t, taylorRemainder f (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0))
  let Ct : ℝ := ∑' r : Set.Iic t, cutTaylorRemainder ε f (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0))
  have hp : dist Rn Cn ≤ E ε := by
    have hpoint (k : ℕ) (hk : k ≤ κ n) : s n k ≤ t := by
      rw [← hst n]
      exact monotone_partition (hmono n) hk le_rfl
    have hsum := abs_sum_taylorRemainder_sub_cut_le hf hε
      (a := fun k => x (s n k)) (b := fun k => x (s n (k + 1)))
      (fun k hk => hxp _ (hpoint k (Nat.le_of_lt hk)))
      (fun k hk => hxp _ (hpoint (k + 1) (Nat.succ_le_of_lt hk)))
    rw [Real.dist_eq]
    calc |Rn - Cn| = |∑ k ∈ Finset.range (κ n),
          (taylorRemainder f (x (s n k)) (x (s n (k + 1))) -
            cutTaylorRemainder ε f (x (s n k)) (x (s n (k + 1))))| := by
            dsimp [Rn, Cn]
            rw [Finset.sum_sub_distrib]
      _ ≤ A ε * ∑ k ∈ Finset.range (κ n), incrementSquare x (s n k) (s n (k + 1)) := by
            simpa [A, incrementSquare] using hsum
      _ ≤ A ε * K := mul_le_mul_of_nonneg_left (hQK n) (hA_nonneg ε)
      _ ≤ E ε := by
          apply mul_le_mul_of_nonneg_left _ (hA_nonneg ε)
          dsimp [E, B]
          linarith
  have hRc := summable_cutTaylorRemainder (f := f) hx hε t
  have hj : dist Ct Rt ≤ E ε := by
    rw [Real.dist_eq, abs_sub_comm]
    calc |Rt - Ct| = |∑' r : Set.Iic t,
        (taylorRemainder f (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0)) -
          cutTaylorRemainder ε f (Function.leftLim x (r : ℝ≥0)) (x (r : ℝ≥0)))| := by
            dsimp [Rt, Ct]
            rw [hR.tsum_sub hRc]
      _ ≤ A ε * J := by simpa [A, J] using
        abs_tsum_taylorRemainder_sub_cut_le hf hε hx hxp hxl hsq
      _ ≤ E ε := by
        apply mul_le_mul_of_nonneg_left _ (hA_nonneg ε)
        dsimp [E, B]
        linarith
  have htri : dist Rn Rt ≤ dist Rn Cn + (dist Cn Ct + dist Ct Rt) :=
    (dist_triangle Rn Cn Rt).trans (add_le_add le_rfl (dist_triangle Cn Ct Rt))
  change dist Rn Rt < η
  change dist Cn Ct < η / 3 at hn
  linarith

private lemma leftLim_comp_of_isCadlag {E : Type*} [TopologicalSpace E]
    {x : ℝ≥0 → E} (hx : IsCadlag x) {g : E → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    Function.leftLim (fun s ↦ g (x s)) t = g (Function.leftLim x t) := by
  by_cases h : 𝓝[<] t = ⊥
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]
  · exact leftLim_eq_of_tendsto (h := neBot_iff.2 h)
      (hg.continuousAt.tendsto.comp (hx.tendsto_nhdsLT_leftLim t))

private noncomputable def firstIncrementSum {Ω : Type*} {d : ℕ}
    (f : (Fin d → ℝ) → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), partialDeriv i f (X (dyadicPartition t n k) ω) *
    (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i)

private noncomputable def secondIncrementSum {Ω : Type*} {d : ℕ}
    (f : (Fin d → ℝ) → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω)
    (i j : Fin d) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), partialDeriv i (partialDeriv j f) (X (dyadicPartition t n k) ω) *
    (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) *
    (X (dyadicPartition t n (k + 1)) ω j - X (dyadicPartition t n k) ω j)

private noncomputable def coordinateSquareSum {Ω : Type*} {d : ℕ}
    (X : ℝ≥0 → Ω → Fin d → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) ^ 2

private noncomputable def remainderIncrementSum {Ω : Type*} {d : ℕ}
    (f : (Fin d → ℝ) → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    taylorRemainder f (X (dyadicPartition t n k) ω) (X (dyadicPartition t n (k + 1)) ω)

private lemma taylor_telescope {Ω : Type*} {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (X : ℝ≥0 → Ω → Fin d → ℝ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    f (X t ω) - f (X 0 ω) = (∑ i, firstIncrementSum f X t n ω i) +
      (1 / 2) * ∑ i, ∑ j, secondIncrementSum f X t n ω i j + remainderIncrementSum f X t n ω := by
  let N : ℕ := 2 ^ n
  let x : ℕ → Fin d → ℝ := fun k => X (dyadicPartition t n k) ω
  have htel : ∑ k ∈ Finset.range N, (f (x (k + 1)) - f (x k)) = f (X t ω) - f (X 0 ω) := by
    have h := Finset.sum_range_sub (f := fun k => f (x k)) N
    have hN : x N = X t ω := by dsimp [x, N]; rw [dyadicPartition_top]
    have h0 : x 0 = X 0 ω := by dsimp [x]; rw [dyadicPartition_zero]
    simpa [hN, h0] using h
  have hfirst : (∑ i, firstIncrementSum f X t n ω i) =
      ∑ k ∈ Finset.range N, ∑ i, partialDeriv i f (x k) * (x (k + 1) i - x k i) := by
    dsimp [firstIncrementSum, N, x]
    rw [Finset.sum_comm]
  have hsecond : (∑ i, ∑ j, secondIncrementSum f X t n ω i j) =
      ∑ k ∈ Finset.range N, ∑ i, ∑ j, partialDeriv i (partialDeriv j f) (x k) *
        (x (k + 1) i - x k i) * (x (k + 1) j - x k j) := by
    dsimp [secondIncrementSum, N, x]
    calc (∑ i, ∑ j, ∑ k ∈ Finset.range (2 ^ n),
        partialDeriv i (partialDeriv j f) (X (dyadicPartition t n k) ω) *
          (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) *
          (X (dyadicPartition t n (k + 1)) ω j - X (dyadicPartition t n k) ω j))
        = ∑ i, ∑ k ∈ Finset.range (2 ^ n), ∑ j,
          partialDeriv i (partialDeriv j f) (X (dyadicPartition t n k) ω) *
            (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) *
            (X (dyadicPartition t n (k + 1)) ω j - X (dyadicPartition t n k) ω j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  have hrem : remainderIncrementSum f X t n ω = (f (X t ω) - f (X 0 ω)) -
      (∑ k ∈ Finset.range N, ∑ i, partialDeriv i f (x k) * (x (k + 1) i - x k i)) -
      (1 / 2) * ∑ k ∈ Finset.range N, ∑ i, ∑ j, partialDeriv i (partialDeriv j f) (x k) *
        (x (k + 1) i - x k i) * (x (k + 1) j - x k j) := by
    unfold remainderIncrementSum taylorRemainder
    change (∑ k ∈ Finset.range N, (f (x (k + 1)) - f (x k) -
      (∑ i, partialDeriv i f (x k) * (x (k + 1) i - x k i)) -
      (1 / 2) * ∑ i, ∑ j, partialDeriv i (partialDeriv j f) (x k) *
        (x (k + 1) i - x k i) * (x (k + 1) j - x k j))) = _
    rw [← htel]
    rw [← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
  rw [hfirst, hsecond, hrem]
  ring

private lemma tendstoInMeasure_sub_target_zero {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {Z : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (h : TendstoInMeasure P Z atTop L) :
    TendstoInMeasure P (fun n ω => Z n ω - L ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  simpa using h

private lemma tendstoInMeasure_abs_sub_target_zero {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {Z : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (h : TendstoInMeasure P Z atTop L) :
    TendstoInMeasure P (fun n ω => |Z n ω - L ω|) atTop (fun _ => 0) := by
  have h' := tendstoInMeasure_sub_target_zero h
  rw [tendstoInMeasure_iff_norm] at h' ⊢
  simpa [Real.norm_eq_abs, abs_abs] using h'

private lemma tendsto_of_abs_sub_le {A : ℕ → ℝ} {B : ℝ}
    {Z : ℕ → ℝ} (hZ : Tendsto Z atTop (𝓝 0)) (hle : ∀ n, |A n - B| ≤ Z n) :
    Tendsto A atTop (𝓝 B) := by
  apply tendsto_iff_dist_tendsto_zero.2
  simpa only [Real.dist_eq] using
    squeeze_zero (fun n => abs_nonneg (A n - B)) hle hZ

private lemma ito_fixed_time_full {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorSemimartingale 𝓕 P X) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {I : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hI : ∀ i, IsPredictableIntegral 𝓕 P (fun t ω ↦ X t ω i)
      (fun t ω ↦ partialDeriv i f (leftLimProcess X t ω)) (I i))
    (hC : ∀ i j, IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j))
    (t : ℝ≥0) :
    (fun ω => f (X t ω)) =ᵐ[P] (fun ω => f (X 0 ω) + ∑ i, I i t ω +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω)) (C i j) t ω +
      ∑' s : Set.Iic t, taylorRemainder f (leftLimProcess X s ω) (X s ω)) := by
  classical
  have hXad (i : Fin d) : Adapted 𝓕 (fun t ω => X t ω i) := adapted_of_isSemimartingale (hX i)
  have hXcad_coord (i : Fin d) : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω i :=
    ae_isCadlag_of_isSemimartingale (hX i)
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω := by
    filter_upwards [ae_all_iff.2 hXcad_coord] with ω hω
    exact isCadlag_pi hω
  have hXadvec : Adapted 𝓕 X := fun s =>
    (@measurable_pi_iff Ω (Fin d) (fun _ => ℝ) (𝓕 s) _ (X s)).mpr fun i => hXad i s
  have hp (i : Fin d) : Continuous (partialDeriv i f) :=
    continuous_partialDeriv i (hf.of_le (by norm_num))
  have hh (i j : Fin d) : Continuous (partialDeriv i (partialDeriv j f)) :=
    continuous_hessian_entry hf i j
  have hleft1 (i : Fin d) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      leftLimProcess (fun t ω => partialDeriv i f (X t ω)) s ω =
        partialDeriv i f (leftLimProcess X s ω) := by
    filter_upwards [hXcad] with ω hω s
    exact leftLim_comp_of_isCadlag hω (hp i) s
  have hleft (i j : Fin d) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      leftLimProcess (fun t ω => partialDeriv i (partialDeriv j f) (X t ω)) s ω =
        partialDeriv i (partialDeriv j f) (leftLimProcess X s ω) := by
    filter_upwards [hXcad] with ω hω s
    exact leftLim_comp_of_isCadlag hω (hh i j) s
  have hS1 (i : Fin d) : TendstoInMeasure P (fun n ω => firstIncrementSum f X t n ω i)
      atTop (fun ω => I i t ω) := by
    have hHad : Adapted 𝓕 (fun s ω => partialDeriv i f (X s ω)) := fun s =>
      (hp i).measurable.comp (hXadvec s)
    have hHcad : ∀ᵐ ω ∂P, IsCadlag fun s => partialDeriv i f (X s ω) := by
      filter_upwards [hXcad] with ω hω
      exact hω.continuous_comp (hp i)
    have hI' : IsPredictableIntegral 𝓕 P (fun t ω => X t ω i)
        (leftLimProcess fun t ω => partialDeriv i f (X t ω)) (I i) := by
      apply IsPredictableIntegral.congr h𝓕 (hI i) (.refl P _)
        (isLocallyBoundedPredictable_leftLimProcess h𝓕 hHad hHcad).isPredictableProcess _ (.refl P _)
      filter_upwards [hleft1 i] with ω hω t _
      exact (hω t).symm
    simpa only [firstIncrementSum] using
      (tendstoInMeasure_riemannSum_predictableIntegral h𝓕 hHad hHcad hI'
        (fun n => dyadicPartition_zero t n) (fun n => dyadicPartition_top t n)
        (fun n k _ => dyadicPartition_mono t n (Nat.le_succ k)) (tendsto_dyadicPartition_mesh t))
  have hS2 (i j : Fin d) : TendstoInMeasure P (fun n ω => secondIncrementSum f X t n ω i j)
      atTop (fun ω => finiteVariationIntegral
        (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω)) (C i j) t ω) := by
    have hHad : Adapted 𝓕 (fun s ω => partialDeriv i (partialDeriv j f) (X s ω)) := fun s =>
      (hh i j).measurable.comp (hXadvec s)
    have hHcad : ∀ᵐ ω ∂P, IsCadlag fun s => partialDeriv i (partialDeriv j f) (X s ω) := by
      filter_upwards [hXcad] with ω hω
      exact hω.continuous_comp (hh i j)
    have hraw := tendstoInMeasure_sum_mul_increments_of_isOptionalCovariation h𝓕 hHad hHcad (hC i j)
      (fun n => dyadicPartition_zero t n) (fun n => dyadicPartition_top t n)
      (fun n k _ => dyadicPartition_mono t n (Nat.le_succ k)) (tendsto_dyadicPartition_mesh t)
    apply TendstoInMeasure.congr (fun _ => EventuallyEq.rfl) ?_ hraw
    filter_upwards [hleft i j] with ω hω
    simp only [finiteVariationIntegral]
    congr 1
    funext s
    exact hω s
  have hQ (i : Fin d) : TendstoInMeasure P (fun n ω => coordinateSquareSum X t n ω i)
      atTop (fun ω => C i i t ω) := by
    have hraw := tendstoInMeasure_sum_increments_of_isOptionalCovariation h𝓕 (hC i i)
      (fun n => dyadicPartition_zero t n) (fun n => dyadicPartition_top t n)
      (fun n k _ => dyadicPartition_mono t n (Nat.le_succ k)) (tendsto_dyadicPartition_mesh t)
    apply hraw.congr_left
    intro n
    apply EventuallyEq.of_eq
    funext ω
    dsimp [coordinateSquareSum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hE1 (i : Fin d) : TendstoInMeasure P
      (fun n ω => |firstIncrementSum f X t n ω i - I i t ω|) atTop (fun _ => 0) :=
    tendstoInMeasure_abs_sub_target_zero (hS1 i)
  have hE2 (i j : Fin d) : TendstoInMeasure P
      (fun n ω => |secondIncrementSum f X t n ω i j - finiteVariationIntegral
        (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω)) (C i j) t ω|)
      atTop (fun _ => 0) := tendstoInMeasure_abs_sub_target_zero (hS2 i j)
  have hE3 (i : Fin d) : TendstoInMeasure P
      (fun n ω => |coordinateSquareSum X t n ω i - C i i t ω|) atTop (fun _ => 0) :=
    tendstoInMeasure_abs_sub_target_zero (hQ i)
  let Z : ℕ → Ω → ℝ := fun n ω =>
    (∑ i, |firstIncrementSum f X t n ω i - I i t ω|) +
    (∑ i, ∑ j, |secondIncrementSum f X t n ω i j - finiteVariationIntegral
      (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω)) (C i j) t ω|) +
    ∑ i, |coordinateSquareSum X t n ω i - C i i t ω|
  have hZ1 : TendstoInMeasure P (fun n ω => ∑ i, |firstIncrementSum f X t n ω i - I i t ω|)
      atTop (fun _ => 0) := tendstoInMeasure_zero_finset_sum_real Finset.univ fun i _ => hE1 i
  have hZ2 : TendstoInMeasure P (fun n ω => ∑ i, ∑ j, |secondIncrementSum f X t n ω i j -
      finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (C i j) t ω|) atTop (fun _ => 0) := by
    apply tendstoInMeasure_zero_finset_sum_real Finset.univ
    intro i _
    exact tendstoInMeasure_zero_finset_sum_real Finset.univ fun j _ => hE2 i j
  have hZ3 : TendstoInMeasure P (fun n ω => ∑ i, |coordinateSquareSum X t n ω i - C i i t ω|)
      atTop (fun _ => 0) := tendstoInMeasure_zero_finset_sum_real Finset.univ fun i _ => hE3 i
  have hZ : TendstoInMeasure P Z atTop (fun _ => 0) := by
    exact tendstoInMeasure_zero_add_real (tendstoInMeasure_zero_add_real hZ1 hZ2) hZ3
  obtain ⟨φ, hφmono, hφ⟩ := hZ.exists_seq_tendsto_ae
  have hsqcoord (i : Fin d) : ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      Summable fun s : Set.Iic u => pathJump (fun r => X r ω i) (s : ℝ≥0) ^ 2 := by
    filter_upwards [ae_tsum_sq_pathJump_le h𝓕 (hC i i)] with ω hω u
    exact (hω u).1
  filter_upwards [hφ, hXcad, ae_all_iff.2 hsqcoord] with ω hZω hXω hsqω
  have hsecond_nonneg (n : ℕ) : 0 ≤ ∑ i, ∑ j, |secondIncrementSum f X t n ω i j -
      finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (C i j) t ω| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hthird_nonneg (n : ℕ) : 0 ≤ ∑ i, |coordinateSquareSum X t n ω i - C i i t ω| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle1 (i : Fin d) (n : ℕ) : |firstIncrementSum f X t (φ n) ω i - I i t ω| ≤ Z (φ n) ω := by
    calc |firstIncrementSum f X t (φ n) ω i - I i t ω|
        ≤ ∑ i', |firstIncrementSum f X t (φ n) ω i' - I i' t ω| :=
          Finset.single_le_sum (f := fun i' => |firstIncrementSum f X t (φ n) ω i' - I i' t ω|)
            (fun i' _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ Z (φ n) ω := by
        dsimp [Z]
        linarith [hsecond_nonneg (φ n), hthird_nonneg (φ n)]
  have hle2 (i j : Fin d) (n : ℕ) : |secondIncrementSum f X t (φ n) ω i j -
      finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (C i j) t ω| ≤ Z (φ n) ω := by
    refine (Finset.single_le_sum (f := fun j' => |secondIncrementSum f X t (φ n) ω i j' -
      finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j' f) (leftLimProcess X s ω))
        (C i j') t ω|) (fun j' _ => abs_nonneg _) (Finset.mem_univ j)).trans ?_
    refine (Finset.single_le_sum (f := fun i' => ∑ j', |secondIncrementSum f X t (φ n) ω i' j' -
      finiteVariationIntegral (fun s ω => partialDeriv i' (partialDeriv j' f) (leftLimProcess X s ω))
        (C i' j') t ω|) (fun i' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans ?_
    dsimp [Z]
    have hfirst_nonneg : 0 ≤ ∑ i', |firstIncrementSum f X t (φ n) ω i' - I i' t ω| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [hthird_nonneg (φ n)]
  have hle3 (i : Fin d) (n : ℕ) : |coordinateSquareSum X t (φ n) ω i - C i i t ω| ≤ Z (φ n) ω := by
    calc |coordinateSquareSum X t (φ n) ω i - C i i t ω|
        ≤ ∑ i', |coordinateSquareSum X t (φ n) ω i' - C i' i' t ω| :=
          Finset.single_le_sum (f := fun i' => |coordinateSquareSum X t (φ n) ω i' - C i' i' t ω|)
            (fun i' _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ Z (φ n) ω := by
        dsimp [Z]
        have hfirst_nonneg : 0 ≤ ∑ i', |firstIncrementSum f X t (φ n) ω i' - I i' t ω| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith [hsecond_nonneg (φ n)]
  have hS1ω (i : Fin d) : Tendsto (fun n => firstIncrementSum f X t (φ n) ω i)
      atTop (𝓝 (I i t ω)) := tendsto_of_abs_sub_le hZω (hle1 i)
  have hS2ω (i j : Fin d) : Tendsto (fun n => secondIncrementSum f X t (φ n) ω i j)
      atTop (𝓝 (finiteVariationIntegral
        (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω)) (C i j) t ω)) :=
    tendsto_of_abs_sub_le hZω (hle2 i j)
  have hQω (i : Fin d) : Tendsto (fun n => coordinateSquareSum X t (φ n) ω i)
      atTop (𝓝 (C i i t ω)) := tendsto_of_abs_sub_le hZω (hle3 i)
  have hQsum : Tendsto (fun n => ∑ i, coordinateSquareSum X t (φ n) ω i)
      atTop (𝓝 (∑ i, C i i t ω)) := tendsto_finsetSum Finset.univ fun i _ => hQω i
  have hQinc : Tendsto (fun n => ∑ k ∈ Finset.range (2 ^ (φ n)),
      incrementSquare (fun r => X r ω) (dyadicPartition t (φ n) k) (dyadicPartition t (φ n) (k + 1)))
      atTop (𝓝 (∑ i, C i i t ω)) := by
    convert hQsum using 1
    funext n
    simp only [coordinateSquareSum, incrementSquare]
    rw [Finset.sum_comm]
  have hjump (i : Fin d) (s : ℝ≥0) : pathJump (fun r => X r ω i) s =
      X s ω i - (Function.leftLim (fun r => X r ω) s) i := by
    simp only [pathJump]
    rw [← leftLim_apply_of_isCadlag hXω i s]
  have hjumpSquare (s : ℝ≥0) : jumpSquare (fun r => X r ω) s =
      ∑ i, pathJump (fun r => X r ω i) s ^ 2 := by
    unfold jumpSquare
    apply Finset.sum_congr rfl
    intro i _
    rw [hjump i s]
  have hsq : Summable fun s : Set.Iic t => jumpSquare (fun r => X r ω) (s : ℝ≥0) := by
    rw [show (fun s : Set.Iic t => jumpSquare (fun r => X r ω) (s : ℝ≥0)) =
      (fun s : Set.Iic t => ∑ i, pathJump (fun r => X r ω i) (s : ℝ≥0) ^ 2) from
        funext fun s => hjumpSquare (s : ℝ≥0)]
    exact summable_sum (s := Finset.univ) fun i _ => hsqω i t
  have hRω : Tendsto (fun n => remainderIncrementSum f X t (φ n) ω) atTop
      (𝓝 (∑' s : Set.Iic t, taylorRemainder f (leftLimProcess X s ω) (X s ω))) := by
    have hmeshφ := (tendsto_dyadicPartition_mesh t).comp hφmono.tendsto_atTop
    exact tendsto_sum_taylorRemainder hf hXω
      (fun n => dyadicPartition_zero t (φ n)) (fun n => dyadicPartition_top t (φ n))
      (fun n k _ => dyadicPartition_mono t (φ n) (Nat.le_succ k)) hmeshφ hQinc hsq
  have hS1sum : Tendsto (fun n => ∑ i, firstIncrementSum f X t (φ n) ω i)
      atTop (𝓝 (∑ i, I i t ω)) := tendsto_finsetSum Finset.univ fun i _ => hS1ω i
  have hS2sum : Tendsto (fun n => ∑ i, ∑ j, secondIncrementSum f X t (φ n) ω i j)
      atTop (𝓝 (∑ i, ∑ j, finiteVariationIntegral
        (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω)) (C i j) t ω)) := by
    apply tendsto_finsetSum Finset.univ
    intro i _
    exact tendsto_finsetSum Finset.univ fun j _ => hS2ω i j
  have hS2half : Tendsto (fun n => (1 / 2) * ∑ i, ∑ j, secondIncrementSum f X t (φ n) ω i j)
      atTop (𝓝 ((1 / 2) * ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω)) (C i j) t ω)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hS2sum
  have hlim := (hS1sum.add hS2half).add hRω
  have heq : (fun n => (∑ i, firstIncrementSum f X t (φ n) ω i) +
      (1 / 2) * ∑ i, ∑ j, secondIncrementSum f X t (φ n) ω i j + remainderIncrementSum f X t (φ n) ω) =
      (fun _ => f (X t ω) - f (X 0 ω)) := by
    funext n
    exact (taylor_telescope f X t (φ n) ω).symm
  rw [heq] at hlim
  have heq0 := tendsto_nhds_unique (tendsto_const_nhds (x := f (X t ω) - f (X 0 ω))) hlim
  linarith [heq0]

private noncomputable def jumpCorrection {Ω : Type*} {d : ℕ}
    (f : (Fin d → ℝ) → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  f (X s ω) - f (leftLimProcess X s ω) -
    ∑ i, partialDeriv i f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω i) s

private noncomputable def weightedJump {Ω : Type*} {d : ℕ}
    (f : (Fin d → ℝ) → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ) (s : ℝ≥0) (ω : Ω) (i j : Fin d) : ℝ :=
  partialDeriv i (partialDeriv j f) (leftLimProcess X s ω) *
    pathJump (fun r ↦ X r ω i) s * pathJump (fun r ↦ X r ω j) s

private lemma taylorRemainder_eq_jumpCorrection_sub {Ω : Type*} {d : ℕ}
    (f : (Fin d → ℝ) → ℝ) {X : ℝ≥0 → Ω → Fin d → ℝ} {ω : Ω}
    (hX : IsCadlag fun t => X t ω) (s : ℝ≥0) :
    taylorRemainder f (leftLimProcess X s ω) (X s ω) = jumpCorrection f X s ω -
      (1 / 2) * ∑ i, ∑ j, weightedJump f X s ω i j := by
  unfold taylorRemainder jumpCorrection weightedJump leftLimProcess pathJump
  have hi (i : Fin d) := leftLim_apply_of_isCadlag hX i s
  simp only [← hi]

private lemma summable_weightedJump {Ω : Type*} {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {X : ℝ≥0 → Ω → Fin d → ℝ} {ω : Ω}
    (hX : IsCadlag fun t => X t ω) (t : ℝ≥0)
    (hsq : ∀ i, Summable fun s : Set.Iic t => pathJump (fun r => X r ω i) (s : ℝ≥0) ^ 2)
    (i j : Fin d) : Summable fun s : Set.Iic t => weightedJump f X (s : ℝ≥0) ω i j := by
  obtain ⟨m, hxp, hxl⟩ := exists_nat_norm_path_leftLim_le hX t
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (m : ℝ)).exists_bound_of_continuousOn
    (continuous_hessian_entry hf i j).continuousOn
  have hKl (s : Set.Iic t) : |partialDeriv i (partialDeriv j f) (leftLimProcess X (s : ℝ≥0) ω)| ≤ K := by
    have hnorm : ‖leftLimProcess X (s : ℝ≥0) ω‖ ≤ (m : ℝ) := hxl _ s.2
    have hmem : leftLimProcess X (s : ℝ≥0) ω ∈ Metric.closedBall (0 : Fin d → ℝ) (m : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
    simpa [Real.norm_eq_abs] using hK _ hmem
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hKl ⟨0, by simp⟩)
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (g := fun s : Set.Iic t => ‖weightedJump f X (s : ℝ≥0) ω i j‖)
    (f := fun s : Set.Iic t => (K / 2) *
      (pathJump (fun r => X r ω i) (s : ℝ≥0) ^ 2 + pathJump (fun r => X r ω j) (s : ℝ≥0) ^ 2))
  · intro s
    exact norm_nonneg _
  · intro s
    let a := pathJump (fun r => X r ω i) (s : ℝ≥0)
    let b := pathJump (fun r => X r ω j) (s : ℝ≥0)
    have hab : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
      rw [abs_mul]
      have h1 : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
      have h2 : |a| * |a| = a ^ 2 := by rw [← sq, sq_abs]
      have h3 : |b| * |b| = b ^ 2 := by rw [← sq, sq_abs]
      nlinarith
    calc ‖weightedJump f X (s : ℝ≥0) ω i j‖
        = |partialDeriv i (partialDeriv j f) (leftLimProcess X (s : ℝ≥0) ω)| * |a * b| := by
          simp only [weightedJump, Real.norm_eq_abs, abs_mul, a, b]
          ring
      _ ≤ K * ((a ^ 2 + b ^ 2) / 2) := mul_le_mul (hKl s) hab (abs_nonneg _) hK0
      _ = (K / 2) * (a ^ 2 + b ^ 2) := by ring
  · exact ((hsq i).add (hsq j)).mul_left (K / 2)

private lemma summable_jumpCorrection {Ω : Type*} {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {X : ℝ≥0 → Ω → Fin d → ℝ} {ω : Ω}
    (hX : IsCadlag fun t => X t ω) (t : ℝ≥0)
    (hsq : ∀ i, Summable fun s : Set.Iic t => pathJump (fun r => X r ω i) (s : ℝ≥0) ^ 2) :
    Summable fun s : Set.Iic t => jumpCorrection f X (s : ℝ≥0) ω := by
  obtain ⟨m, hxp, hxl⟩ := exists_nat_norm_path_leftLim_le hX t
  have hjump (i : Fin d) (s : ℝ≥0) : pathJump (fun r => X r ω i) s =
      X s ω i - (Function.leftLim (fun r => X r ω) s) i := by
    simp only [pathJump]
    rw [← leftLim_apply_of_isCadlag hX i s]
  have hjumpSquare (s : ℝ≥0) : jumpSquare (fun r => X r ω) s =
      ∑ i, pathJump (fun r => X r ω i) s ^ 2 := by
    unfold jumpSquare
    apply Finset.sum_congr rfl
    intro i _
    rw [hjump i s]
  have hsqtotal : Summable fun s : Set.Iic t => jumpSquare (fun r => X r ω) (s : ℝ≥0) := by
    rw [show (fun s : Set.Iic t => jumpSquare (fun r => X r ω) (s : ℝ≥0)) =
      (fun s : Set.Iic t => ∑ i, pathJump (fun r => X r ω i) (s : ℝ≥0) ^ 2) from
        funext fun s => hjumpSquare (s : ℝ≥0)]
    exact summable_sum (s := Finset.univ) fun i _ => hsq i
  have hR := summable_taylorRemainder hf hxp hxl hsqtotal
  have hW (i j : Fin d) := summable_weightedJump hf hX t hsq i j
  have hWsum : Summable fun s : Set.Iic t => ∑ i, ∑ j, weightedJump f X (s : ℝ≥0) ω i j := by
    apply summable_sum (s := Finset.univ)
    intro i _
    exact summable_sum (s := Finset.univ) fun j _ => hW i j
  have heq : (fun s : Set.Iic t => jumpCorrection f X (s : ℝ≥0) ω) =
      (fun s : Set.Iic t => taylorRemainder f (leftLimProcess X (s : ℝ≥0) ω) (X (s : ℝ≥0) ω) +
        (1 / 2) * ∑ i, ∑ j, weightedJump f X (s : ℝ≥0) ω i j) := by
    funext s
    rw [taylorRemainder_eq_jumpCorrection_sub f hX]
    ring
  rw [heq]
  exact hR.add (hWsum.mul_left (1 / 2))

private lemma tsum_taylorRemainder_eq_sub {Ω : Type*} {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {X : ℝ≥0 → Ω → Fin d → ℝ} {ω : Ω}
    (hX : IsCadlag fun t => X t ω) (t : ℝ≥0)
    (hsq : ∀ i, Summable fun s : Set.Iic t => pathJump (fun r => X r ω i) (s : ℝ≥0) ^ 2) :
    (∑' s : Set.Iic t, taylorRemainder f (leftLimProcess X (s : ℝ≥0) ω) (X (s : ℝ≥0) ω)) =
      (∑' s : Set.Iic t, jumpCorrection f X (s : ℝ≥0) ω) -
        (1 / 2) * ∑ i, ∑ j, ∑' s : Set.Iic t, weightedJump f X (s : ℝ≥0) ω i j := by
  obtain ⟨m, hxp, hxl⟩ := exists_nat_norm_path_leftLim_le hX t
  have hjump (i : Fin d) (s : ℝ≥0) : pathJump (fun r => X r ω i) s =
      X s ω i - (Function.leftLim (fun r => X r ω) s) i := by
    simp only [pathJump]
    rw [← leftLim_apply_of_isCadlag hX i s]
  have hjumpSquare (s : ℝ≥0) : jumpSquare (fun r => X r ω) s =
      ∑ i, pathJump (fun r => X r ω i) s ^ 2 := by
    unfold jumpSquare
    apply Finset.sum_congr rfl
    intro i _
    rw [hjump i s]
  have hsqtotal : Summable fun s : Set.Iic t => jumpSquare (fun r => X r ω) (s : ℝ≥0) := by
    rw [show (fun s : Set.Iic t => jumpSquare (fun r => X r ω) (s : ℝ≥0)) =
      (fun s : Set.Iic t => ∑ i, pathJump (fun r => X r ω i) (s : ℝ≥0) ^ 2) from
        funext fun s => hjumpSquare (s : ℝ≥0)]
    exact summable_sum (s := Finset.univ) fun i _ => hsq i
  have hR := summable_taylorRemainder hf hxp hxl hsqtotal
  have hW (i j : Fin d) := summable_weightedJump hf hX t hsq i j
  have hWsum : Summable fun s : Set.Iic t => ∑ i, ∑ j, weightedJump f X (s : ℝ≥0) ω i j := by
    apply summable_sum (s := Finset.univ)
    intro i _
    exact summable_sum (s := Finset.univ) fun j _ => hW i j
  have hJ := summable_jumpCorrection hf hX t hsq
  calc (∑' s : Set.Iic t, taylorRemainder f (leftLimProcess X (s : ℝ≥0) ω) (X (s : ℝ≥0) ω))
      = ∑' s : Set.Iic t, (jumpCorrection f X (s : ℝ≥0) ω -
        (1 / 2) * ∑ i, ∑ j, weightedJump f X (s : ℝ≥0) ω i j) :=
        tsum_congr fun s => taylorRemainder_eq_jumpCorrection_sub f hX _
    _ = (∑' s : Set.Iic t, jumpCorrection f X (s : ℝ≥0) ω) -
        ∑' s : Set.Iic t, (1 / 2) * ∑ i, ∑ j, weightedJump f X (s : ℝ≥0) ω i j :=
        hJ.tsum_sub (hWsum.mul_left (1 / 2))
    _ = _ := by
      rw [tsum_mul_left, Summable.tsum_finsetSum fun i _ => summable_sum (s := Finset.univ) fun j _ => hW i j]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      rw [Summable.tsum_finsetSum fun j _ => hW i j]

private lemma ito_fixed_time {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorSemimartingale 𝓕 P X) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {I : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hI : ∀ i, IsPredictableIntegral 𝓕 P (fun t ω ↦ X t ω i)
      (fun t ω ↦ partialDeriv i f (leftLimProcess X t ω)) (I i))
    (hC : ∀ i j, IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j))
    (t : ℝ≥0) :
    (fun ω => f (X t ω)) =ᵐ[P] (fun ω => f (X 0 ω) + ∑ i, I i t ω +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (finiteVariationContinuousPart (C i j)) t ω +
      ∑' s : Set.Iic t, jumpCorrection f X (s : ℝ≥0) ω) := by
  classical
  have hXad (i : Fin d) : Adapted 𝓕 (fun t ω => X t ω i) := adapted_of_isSemimartingale (hX i)
  have hXcad_coord (i : Fin d) : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω i :=
    ae_isCadlag_of_isSemimartingale (hX i)
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω := by
    filter_upwards [ae_all_iff.2 hXcad_coord] with ω hω
    exact isCadlag_pi hω
  have hCprop (i j : Fin d) : ∀ᵐ ω ∂P,
      IsCadlag (fun t => C i j t ω) ∧ LocallyBoundedVariationOn (fun t => C i j t ω) Set.univ := by
    obtain ⟨-, hc, -, hv⟩ := (exists_isOptionalCovariation_and_unique h𝓕 (hX i) (hX j)).2.2 (C i j) (hC i j)
    filter_upwards [hc, hv] with ω h1 h2
    exact ⟨h1, h2⟩
  have hCjump (i j : Fin d) : ∀ᵐ ω ∂P, ∀ s,
      pathJump (fun r => C i j r ω) s = pathJump (fun r => X r ω i) s * pathJump (fun r => X r ω j) s :=
    ae_pathJump_optionalCovariation h𝓕 (hC i j)
  have hVint (i j : Fin d) : ∀ᵐ ω ∂P, ∀ x : ℝ≥0 → ℝ,
      LocallyBoundedVariationOn x Set.univ → IsRightContinuous x → ∀ u : ℝ≥0,
      IntegrableOn (fun s => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (Set.Ioc 0 u) (pathVariationMeasure x) := by
    have hV := isLocallyBoundedPredictable_comp_leftLimProcess h𝓕 hXad hXcad
      (continuous_hessian_entry hf i j)
    exact ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV
  have hsqcoord (i : Fin d) : ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      Summable fun s : Set.Iic u => pathJump (fun r => X r ω i) (s : ℝ≥0) ^ 2 := by
    filter_upwards [ae_tsum_sq_pathJump_le h𝓕 (hC i i)] with ω hω u
    exact (hω u).1
  filter_upwards [ito_fixed_time_full h𝓕 hX hf hI hC t, hXcad, ae_all_iff.2 hsqcoord,
    ae_all_iff.2 fun p : Fin d × Fin d => hCprop p.1 p.2,
    ae_all_iff.2 fun p : Fin d × Fin d => hCjump p.1 p.2,
    ae_all_iff.2 fun p : Fin d × Fin d => hVint p.1 p.2]
    with ω hfull hXω hsqω hCpropω hCjumpω hVintω
  have hdecomp (i j : Fin d) : finiteVariationIntegral
      (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω)) (C i j) t ω =
      finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (finiteVariationContinuousPart (C i j)) t ω +
      ∑' s : Set.Iic t, weightedJump f X (s : ℝ≥0) ω i j := by
    have h := (continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
      (hCpropω (i, j)).2 (hCpropω (i, j)).1.isRightContinuous).2.2.2.2
      (fun s => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω)) t
      (hVintω (i, j) _ (hCpropω (i, j)).2 (hCpropω (i, j)).1.isRightContinuous t)
    calc (finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (C i j) t ω) = finiteVariationIntegral
          (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
          (finiteVariationContinuousPart (C i j)) t ω +
          ∑' s : Set.Iic t, partialDeriv i (partialDeriv j f) (leftLimProcess X (s : ℝ≥0) ω) *
            pathJump (fun r => C i j r ω) (s : ℝ≥0) := h
      _ = _ := by
        congr 1
        apply tsum_congr
        intro s
        rw [hCjumpω (i, j) (s : ℝ≥0)]
        simp only [weightedJump]
        ring
  have hRsum := tsum_taylorRemainder_eq_sub hf hXω t (fun i => hsqω i t)
  have hFVsum : (∑ i, ∑ j, finiteVariationIntegral
      (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω)) (C i j) t ω) =
      (∑ i, ∑ j, finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (finiteVariationContinuousPart (C i j)) t ω) +
      ∑ i, ∑ j, ∑' s : Set.Iic t, weightedJump f X (s : ℝ≥0) ω i j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact hdecomp i j
  rw [hRsum, hFVsum] at hfull
  calc f (X t ω) = f (X 0 ω) + ∑ i, I i t ω +
      1 / 2 * ((∑ i, ∑ j, finiteVariationIntegral
        (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (finiteVariationContinuousPart (C i j)) t ω) +
        ∑ i, ∑ j, ∑' s : Set.Iic t, weightedJump f X (s : ℝ≥0) ω i j) +
      ((∑' s : Set.Iic t, jumpCorrection f X (s : ℝ≥0) ω) -
        1 / 2 * ∑ i, ∑ j, ∑' s : Set.Iic t, weightedJump f X (s : ℝ≥0) ω i j) := hfull
    _ = _ := by ring

/-- [kallenberg2021], Theorem 20.7 (Kunita–Watanabe): Itô's formula with jumps for a vector
semi-martingale and a `C²` function. -/
theorem ito_formula_of_isSemimartingale {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorSemimartingale 𝓕 P X) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {I : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hI : ∀ i, IsPredictableIntegral 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ partialDeriv i f (leftLimProcess X t ω)) (I i))
    (hC : ∀ i j, IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j)) :
    Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦ f (X 0 ω) + ∑ i, I i t ω +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (finiteVariationContinuousPart (C i j)) t ω +
      ∑' s : Set.Iic t, (f (X s ω) - f (leftLimProcess X s ω) -
        ∑ i, partialDeriv i f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω i) (s : ℝ≥0)) := by
  classical
  have hXcad_coord (i : Fin d) : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω i :=
    ae_isCadlag_of_isSemimartingale (hX i)
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω := by
    filter_upwards [ae_all_iff.2 hXcad_coord] with ω hω
    exact isCadlag_pi hω
  have hL : ∀ᵐ ω ∂P, IsRightContinuous fun t => f (X t ω) := by
    filter_upwards [hXcad] with ω hω
    exact (hω.continuous_comp hf.continuous).isRightContinuous
  have hXad (i : Fin d) : Adapted 𝓕 (fun t ω => X t ω i) := adapted_of_isSemimartingale (hX i)
  have hIcad (i : Fin d) : ∀ᵐ ω ∂P, IsCadlag fun t => I i t ω := by
    have hIs := ((exists_isPredictableIntegral_and_unique h𝓕 (hX i) (hI i).1).2.2 (I i) (hI i)).1
    exact ae_isCadlag_of_isSemimartingale hIs
  have hCprop (i j : Fin d) : ∀ᵐ ω ∂P,
      IsCadlag (fun t => C i j t ω) ∧ LocallyBoundedVariationOn (fun t => C i j t ω) Set.univ := by
    obtain ⟨-, hc, -, hv⟩ := (exists_isOptionalCovariation_and_unique h𝓕 (hX i) (hX j)).2.2 (C i j) (hC i j)
    filter_upwards [hc, hv] with ω h1 h2
    exact ⟨h1, h2⟩
  have hVint (i j : Fin d) : ∀ᵐ ω ∂P, ∀ x : ℝ≥0 → ℝ,
      LocallyBoundedVariationOn x Set.univ → IsRightContinuous x → ∀ u : ℝ≥0,
      IntegrableOn (fun s => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (Set.Ioc 0 u) (pathVariationMeasure x) := by
    have hV := isLocallyBoundedPredictable_comp_leftLimProcess h𝓕 hXad hXcad
      (continuous_hessian_entry hf i j)
    exact ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV
  have hFVcont (i j : Fin d) : ∀ᵐ ω ∂P, Continuous fun t =>
      finiteVariationIntegral (fun s ω => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (finiteVariationContinuousPart (C i j)) t ω := by
    filter_upwards [hCprop i j, hVint i j] with ω hCp hVi
    obtain ⟨-, hcont, -, hfv, -⟩ := continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
      hCp.2 hCp.1.isRightContinuous
    exact continuous_pathIntegral hfv hcont (fun u => hVi _ hfv hcont.isRightContinuous u)
  have hsqcoord (i : Fin d) : ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      Summable fun s : Set.Iic u => pathJump (fun r => X r ω i) (s : ℝ≥0) ^ 2 := by
    filter_upwards [ae_tsum_sq_pathJump_le h𝓕 (hC i i)] with ω hω u
    exact (hω u).1
  have hJrc : ∀ᵐ ω ∂P, IsRightContinuous fun (t : ℝ≥0) => ∑' s : Set.Iic t, jumpCorrection f X (s : ℝ≥0) ω := by
    filter_upwards [hXcad, ae_all_iff.2 hsqcoord] with ω hXω hsqω
    apply IsCadlag.isRightContinuous
    apply isCadlag_tsum_Iic (a := fun s => jumpCorrection f X s ω)
    intro u
    simpa only [Real.norm_eq_abs] using (summable_jumpCorrection hf hXω u (fun i => hsqω i u)).abs
  have hR : ∀ᵐ ω ∂P, IsRightContinuous fun t => f (X 0 ω) + ∑ i, I i t ω +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (finiteVariationContinuousPart (C i j)) t ω +
      ∑' s : Set.Iic t, jumpCorrection f X (s : ℝ≥0) ω := by
    filter_upwards [ae_all_iff.2 hIcad,
      ae_all_iff.2 fun p : Fin d × Fin d => hFVcont p.1 p.2, hJrc] with ω hIω hFVω hJω
    have hIsum : IsRightContinuous fun t => ∑ i, I i t ω :=
      isRightContinuous_finsetSum Finset.univ fun i _ => (hIω i).isRightContinuous
    have hFVsum : IsRightContinuous fun t => ∑ i, ∑ j,
        finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
          (finiteVariationContinuousPart (C i j)) t ω := by
      apply isRightContinuous_finsetSum Finset.univ
      intro i _
      apply isRightContinuous_finsetSum Finset.univ
      intro j _
      exact (hFVω (i, j)).isRightContinuous
    exact ((IsRightContinuous.const.add hIsum).add (IsRightContinuous.const.mul hFVsum)).add hJω
  apply indistinguishable_of_forall_ae_eq_of_isRightContinuous hL hR
  intro t
  filter_upwards [ito_fixed_time h𝓕 hX hf hI hC t] with ω hω
  simpa only [jumpCorrection] using hω

private lemma isSemimartingale_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) : IsSemimartingale 𝓕 P (0 : ℝ≥0 → Ω → ℝ) := by
  exact (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 0
    (fun _ => measurable_const) (.of_forall fun _ => IsCadlag.const) hasLocallyFiniteVariation_zero

private lemma isSemimartingale_finsetSum {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} (s : Finset ι) {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i ∈ s, IsSemimartingale 𝓕 P (X i)) :
    IsSemimartingale 𝓕 P fun t ω => ∑ i ∈ s, X i t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change IsSemimartingale 𝓕 P (0 : ℝ≥0 → Ω → ℝ)
    exact isSemimartingale_zero h𝓕
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.2 (X a)
      (fun t ω => ∑ i ∈ s, X i t ω) (hX a (Finset.mem_insert_self a s))
      (ih fun i hi => hX i (Finset.mem_insert_of_mem hi)) 1 1
    simpa using h

private lemma hasLocallyFiniteVariation_finsetSum {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ι : Type*} (s : Finset ι) {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i ∈ s, HasLocallyFiniteVariation P (X i)) :
    HasLocallyFiniteVariation P fun t ω => ∑ i ∈ s, X i t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change HasLocallyFiniteVariation P (0 : ℝ≥0 → Ω → ℝ)
    exact hasLocallyFiniteVariation_zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasLocallyFiniteVariation_add (hX a (Finset.mem_insert_self a s))
      (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))

/-- [kallenberg2021], Theorem 20.7 and its proof: `C²` functions of vector semi-martingales are
semi-martingales, with locally bounded predictable derivative integrands and absolutely summable
jump corrections. -/
theorem isSemimartingale_comp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorSemimartingale 𝓕 P X) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    IsSemimartingale 𝓕 P (fun t ω ↦ f (X t ω)) ∧
      (∀ i, IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ partialDeriv i f (leftLimProcess X t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Summable fun s : Set.Iic t ↦ |f (X s ω) - f (leftLimProcess X s ω) -
        ∑ i, partialDeriv i f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω i) (s : ℝ≥0)| := by
  classical
  have hXad (i : Fin d) : Adapted 𝓕 (fun t ω => X t ω i) := adapted_of_isSemimartingale (hX i)
  have hXcad_coord (i : Fin d) : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω i :=
    ae_isCadlag_of_isSemimartingale (hX i)
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω := by
    filter_upwards [ae_all_iff.2 hXcad_coord] with ω hω
    exact isCadlag_pi hω
  have hV (i : Fin d) : IsLocallyBoundedPredictable 𝓕 P
      (fun t ω ↦ partialDeriv i f (leftLimProcess X t ω)) :=
    isLocallyBoundedPredictable_comp_leftLimProcess h𝓕 hXad hXcad
      (continuous_partialDeriv i (hf.of_le (by norm_num)))
  choose I hI using fun i => (exists_isPredictableIntegral_and_unique h𝓕 (hX i) (hV i)).1
  choose C hC using fun i j => (exists_isOptionalCovariation_and_unique h𝓕 (hX i) (hX j)).1
  have hformula := ito_formula_of_isSemimartingale h𝓕 hX hf hI hC
  have hIsem (i : Fin d) : IsSemimartingale 𝓕 P (I i) :=
    ((exists_isPredictableIntegral_and_unique h𝓕 (hX i) (hV i)).2.2 (I i) (hI i)).1
  let M : ℝ≥0 → Ω → ℝ := fun t ω => ∑ i, I i t ω
  have hMsem : IsSemimartingale 𝓕 P M := isSemimartingale_finsetSum h𝓕 Finset.univ fun i _ => hIsem i
  let A : ℝ≥0 → Ω → ℝ := fun t ω => f (X t ω) - f (X 0 ω) - M t ω
  let B : ℝ≥0 → Ω → ℝ := fun t ω =>
    1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
      (finiteVariationContinuousPart (C i j)) t ω +
    ∑' s : Set.Iic t, jumpCorrection f X (s : ℝ≥0) ω
  have hAB : Indistinguishable P A B := by
    filter_upwards [hformula] with ω hω t
    dsimp [A, B, M]
    rw [hω t]
    simp only [jumpCorrection]
    ring
  have hXadvec : Adapted 𝓕 X := fun s =>
    (@measurable_pi_iff Ω (Fin d) (fun _ => ℝ) (𝓕 s) _ (X s)).mpr fun i => hXad i s
  have hfXad : Adapted 𝓕 (fun t ω => f (X t ω)) := fun t => hf.continuous.measurable.comp (hXadvec t)
  have hconstAd : Adapted 𝓕 (fun _ : ℝ≥0 => fun ω => f (X 0 ω)) := fun t =>
    (hfXad 0).mono (𝓕.mono zero_le) le_rfl
  have hAad : Adapted 𝓕 A := (hfXad.sub hconstAd).sub (adapted_of_isSemimartingale hMsem)
  have hAcad : ∀ᵐ ω ∂P, IsCadlag fun t => A t ω := by
    filter_upwards [hXcad, ae_isCadlag_of_isSemimartingale hMsem] with ω hXω hMω
    exact (hXω.continuous_comp hf.continuous).fun_sub IsCadlag.const |>.fun_sub hMω
  have hCprop (i j : Fin d) : ∀ᵐ ω ∂P,
      IsCadlag (fun t => C i j t ω) ∧ LocallyBoundedVariationOn (fun t => C i j t ω) Set.univ := by
    obtain ⟨-, hc, -, hv⟩ := (exists_isOptionalCovariation_and_unique h𝓕 (hX i) (hX j)).2.2 (C i j) (hC i j)
    filter_upwards [hc, hv] with ω h1 h2
    exact ⟨h1, h2⟩
  have hVint (i j : Fin d) : ∀ᵐ ω ∂P, ∀ x : ℝ≥0 → ℝ,
      LocallyBoundedVariationOn x Set.univ → IsRightContinuous x → ∀ u : ℝ≥0,
      IntegrableOn (fun s => partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (Set.Ioc 0 u) (pathVariationMeasure x) := by
    have hV2 := isLocallyBoundedPredictable_comp_leftLimProcess h𝓕 hXad hXcad
      (continuous_hessian_entry hf i j)
    exact ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV2
  have hFVvar (i j : Fin d) : HasLocallyFiniteVariation P
      (finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (leftLimProcess X s ω))
        (finiteVariationContinuousPart (C i j))) := by
    filter_upwards [hCprop i j, hVint i j] with ω hCp hVi
    obtain ⟨-, hcont, -, hfv, -⟩ := continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
      hCp.2 hCp.1.isRightContinuous
    exact locallyBoundedVariationOn_pathIntegral hfv hcont.isRightContinuous
      (fun u => hVi _ hfv hcont.isRightContinuous u)
  have hsqcoord (i : Fin d) : ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
      Summable fun s : Set.Iic u => pathJump (fun r => X r ω i) (s : ℝ≥0) ^ 2 := by
    filter_upwards [ae_tsum_sq_pathJump_le h𝓕 (hC i i)] with ω hω u
    exact (hω u).1
  have hJvar : HasLocallyFiniteVariation P (fun t ω => ∑' s : Set.Iic t, jumpCorrection f X (s : ℝ≥0) ω) := by
    filter_upwards [hXcad, ae_all_iff.2 hsqcoord] with ω hXω hsqω
    apply locallyBoundedVariationOn_tsum_Iic (a := fun s => jumpCorrection f X s ω)
    intro u
    simpa only [Real.norm_eq_abs] using (summable_jumpCorrection hf hXω u (fun i => hsqω i u)).abs
  have hBvar : HasLocallyFiniteVariation P B := by
    apply hasLocallyFiniteVariation_add
    · apply hasLocallyFiniteVariation_const_mul
      apply hasLocallyFiniteVariation_finsetSum Finset.univ
      intro i _
      apply hasLocallyFiniteVariation_finsetSum Finset.univ
      intro j _
      exact hFVvar i j
    · exact hJvar
  have hAvar : HasLocallyFiniteVariation P A := by
    filter_upwards [hAB, hBvar] with ω hABω hBω
    rw [show (fun t => A t ω) = (fun t => B t ω) from funext hABω]
    exact hBω
  have hAsem : IsSemimartingale 𝓕 P A :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 A hAad hAcad hAvar
  have hconstSem : IsSemimartingale 𝓕 P (fun _ : ℝ≥0 => fun ω => f (X 0 ω)) := by
    apply (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 _ hconstAd
    · exact .of_forall fun _ => IsCadlag.const
    · exact .of_forall fun ω => locallyBoundedVariationOn_of_monotone monotone_const
  have hsum₁ := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.2
    (fun _ : ℝ≥0 => fun ω => f (X 0 ω)) M hconstSem hMsem 1 1
  have hsum₂ := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.2
    (fun t ω => 1 * (fun _ : ℝ≥0 => fun ω => f (X 0 ω)) t ω + 1 * M t ω) A hsum₁ hAsem 1 1
  have hsemi : IsSemimartingale 𝓕 P (fun t ω ↦ f (X t ω)) := by
    convert hsum₂ using 1
    funext t ω
    dsimp [A]
    ring
  have hsumm : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Summable fun s : Set.Iic t ↦ |f (X s ω) - f (leftLimProcess X s ω) -
      ∑ i, partialDeriv i f (leftLimProcess X s ω) * pathJump (fun r ↦ X r ω i) (s : ℝ≥0)| := by
    filter_upwards [hXcad, ae_all_iff.2 hsqcoord] with ω hXω hsqω t
    simpa only [jumpCorrection] using (summable_jumpCorrection hf hXω t (fun i => hsqω i t)).abs
  exact ⟨hsemi, hV, hsumm⟩

end Kallenberg.Internal.Semimartingales
