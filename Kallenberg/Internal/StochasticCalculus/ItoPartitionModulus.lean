/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.ItoAlgebra

/-! # Partition moduli for Itô's formula

Spatial mesh, grid radius, Hessian and step moduli, and the associated Taylor increment
sums along dyadic partitions.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section PartitionAndModulus

section SpatialMesh

variable {Ω : Type*} {d : ℕ}

/-- The maximal spatial increment of `X` along the dyadic partition of `[0, t]`. -/
noncomputable def dyadicSpatialMesh (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (2 ^ n)).sup' ⟨0, Finset.mem_range.mpr (pow_pos (by norm_num : (0 : ℕ) < 2) n)⟩
    fun k => dist (X (dyadicPartition t n (k + 1)) ω) (X (dyadicPartition t n k) ω)

private lemma spatialMesh_nonneg (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ dyadicSpatialMesh t X n ω := by
  have hmem : 0 ∈ Finset.range (2 ^ n) :=
    Finset.mem_range.mpr (pow_pos (by norm_num : (0 : ℕ) < 2) n)
  have h := Finset.le_sup' (s := Finset.range (2 ^ n))
    (f := fun k => dist (X (dyadicPartition t n (k + 1)) ω) (X (dyadicPartition t n k) ω)) hmem
  exact dist_nonneg.trans h

private lemma spatialMesh_bound (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω)
    {k : ℕ} (hk : k < 2 ^ n) :
    dist (X (dyadicPartition t n (k + 1)) ω) (X (dyadicPartition t n k) ω) ≤ dyadicSpatialMesh t X n ω :=
  Finset.le_sup' (s := Finset.range (2 ^ n))
    (f := fun j => dist (X (dyadicPartition t n (j + 1)) ω) (X (dyadicPartition t n j) ω))
    (Finset.mem_range.mpr hk)

private lemma spatialMesh_tendsto (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (ω : Ω)
    (hcont : Continuous fun s => X s ω) :
    Tendsto (fun n : ℕ => dyadicSpatialMesh t X n ω) atTop (𝓝 0) := by
  have hunif : UniformContinuousOn (fun s => X s ω) (Set.Icc (0 : ℝ≥0) t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.1 hunif ε hε
  have hreal_mesh : Tendsto (fun n : ℕ => ((t / ((2 : ℝ≥0) ^ n) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    have h := (NNReal.tendsto_coe).mpr (tendsto_dyadicPartition_width t)
    simpa using h
  have hev : ∀ᶠ n : ℕ in atTop, ((t / ((2 : ℝ≥0) ^ n) : ℝ≥0) : ℝ) < η := by
    have h := (Metric.tendsto_nhds.1 hreal_mesh) η hηpos
    filter_upwards [h] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    rw [abs_of_nonneg (NNReal.coe_nonneg _)] at hn
    exact hn
  filter_upwards [hev] with n hn
  have hgt : dyadicSpatialMesh t X n ω < ε := by
    refine Finset.sup'_lt_iff _ |>.2 fun k hk => ?_
    have hklt : k < 2 ^ n := Finset.mem_range.mp hk
    have hk_le : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt hklt
    have hk0_le : k ≤ 2 ^ n := Nat.le_of_lt hklt
    have hk0 : dyadicPartition t n k ∈ Set.Icc (0 : ℝ≥0) t :=
      ⟨bot_le, dyadicPartition_le_top t n hk0_le⟩
    have hk1 : dyadicPartition t n (k + 1) ∈ Set.Icc (0 : ℝ≥0) t :=
      ⟨bot_le, dyadicPartition_le_top t n hk_le⟩
    have hab : dyadicPartition t n k ≤ dyadicPartition t n (k + 1) := dyadicPartition_mono t n (Nat.le_succ k)
    have hle : ((dyadicPartition t n k : ℝ≥0) : ℝ) ≤ ((dyadicPartition t n (k + 1) : ℝ≥0) : ℝ) := by
      exact_mod_cast hab
    have hdist_eq : dist (dyadicPartition t n k) (dyadicPartition t n (k + 1)) =
        ((t / ((2 : ℝ≥0) ^ n) : ℝ≥0) : ℝ) := by
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 hle)]
      have hstep := congrArg (fun r : ℝ≥0 => (r : ℝ)) (dyadicPartition_sub_succ t n k)
      rw [NNReal.coe_sub hab] at hstep
      have hstepR : ((t / ((2 : ℝ≥0) ^ n) : ℝ≥0) : ℝ) = (t : ℝ) / (2 : ℝ) ^ n := by
        push_cast
        rfl
      linarith
    have hdist_lt : dist (dyadicPartition t n k) (dyadicPartition t n (k + 1)) < η := by
      rw [hdist_eq]; exact hn
    have hinc := hη _ hk0 _ hk1 hdist_lt
    simpa [dist_comm] using hinc
  have hw_nonneg := spatialMesh_nonneg t X n ω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hw_nonneg]
  exact hgt

/-- The ceiling of the maximal norm of the path at the dyadic grid points. -/
noncomputable def gridRadius (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  Nat.ceil ((Finset.range (2 ^ n + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun k => ‖X (dyadicPartition t n k) ω‖)

private lemma gridRadius_norm_le (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω)
    {k : ℕ} (hk : k ≤ 2 ^ n) :
    ‖X (dyadicPartition t n k) ω‖ ≤ (gridRadius t X n ω : ℝ) := by
  have hmem : k ∈ Finset.range (2 ^ n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hsup := Finset.le_sup' (s := Finset.range (2 ^ n + 1))
    (f := fun j => ‖X (dyadicPartition t n j) ω‖) hmem
  exact hsup.trans (Nat.le_ceil _)

end SpatialMesh

section SecondDerivModulus

variable {d : ℕ}

/-- Each entry of the Hessian of a `C²` function is continuous. -/
lemma continuous_hessian_entry {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin d) :
    Continuous fun x : Fin d → ℝ => partialDeriv i (partialDeriv j f) x := by
  have h1 : ContDiff ℝ 1 (partialDeriv j f) :=
    contDiff_partialDeriv j hf (by norm_num)
  have h2 : ContDiff ℝ 0 (partialDeriv i (partialDeriv j f)) :=
    contDiff_partialDeriv i h1 (by norm_num)
  exact h2.continuous

/-- A modulus of continuity for the Hessian on the closed ball of radius `m`, evaluated at mesh
`δ`: the supremum of the coordinate differences over pairs in the ball at distance at most `δ`. -/
noncomputable def secondDerivModulus (f : (Fin d → ℝ) → ℝ) (m : ℕ) (δ : ℝ) : ℝ :=
  sSup (insert (0 : ℝ) { r : ℝ | ∃ x z : Fin d → ℝ, ‖x‖ ≤ (m : ℝ) ∧ ‖z‖ ≤ (m : ℝ) ∧
    dist z x ≤ δ ∧ ∃ i j : Fin d,
      r = |partialDeriv i (partialDeriv j f) z - partialDeriv i (partialDeriv j f) x| })

private lemma secondDerivModulus_bddAbove {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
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

private lemma secondDerivModulus_bound {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {m : ℕ} {δ : ℝ} {x z : Fin d → ℝ} {i j : Fin d}
    (hx : ‖x‖ ≤ (m : ℝ)) (hz : ‖z‖ ≤ (m : ℝ)) (hdist : dist z x ≤ δ) :
    |partialDeriv i (partialDeriv j f) z - partialDeriv i (partialDeriv j f) x| ≤
      secondDerivModulus f m δ := by
  refine le_csSup (secondDerivModulus_bddAbove hf m δ) ?_
  exact Or.inr ⟨x, z, hx, hz, hdist, i, j, rfl⟩

private lemma secondDerivModulus_nonneg {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (m : ℕ) (δ : ℝ) : 0 ≤ secondDerivModulus f m δ := by
  refine le_csSup (secondDerivModulus_bddAbove hf m δ) ?_
  exact Set.mem_insert 0 _

private lemma secondDerivModulus_mono {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {m m' : ℕ} (hm : m ≤ m') {δ δ' : ℝ} (hδ : δ ≤ δ') :
    secondDerivModulus f m δ ≤ secondDerivModulus f m' δ' := by
  refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
  intro r hr
  rcases hr with rfl | ⟨x, z, hx, hz, hdist, i, j, rfl⟩
  · exact secondDerivModulus_nonneg hf m' δ'
  · have hx' : ‖x‖ ≤ (m' : ℝ) := hx.trans (by exact_mod_cast hm)
    have hz' : ‖z‖ ≤ (m' : ℝ) := hz.trans (by exact_mod_cast hm)
    have hd' : dist z x ≤ δ' := hdist.trans hδ
    exact le_csSup (secondDerivModulus_bddAbove hf m' δ')
      (Or.inr ⟨x, z, hx', hz', hd', i, j, rfl⟩)

private lemma measurable_secondDerivModulus_section {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (m : ℕ) : Measurable (fun δ : ℝ => secondDerivModulus f m δ) := by
  refine Monotone.measurable ?_
  intro δ1 δ2 hδ
  exact secondDerivModulus_mono hf le_rfl hδ

private lemma measurable_secondDerivModulus {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Measurable (fun p : ℕ × ℝ => secondDerivModulus f p.1 p.2) :=
  measurable_from_prod_countable_right fun m => measurable_secondDerivModulus_section hf m

private lemma tendsto_secondDerivModulus_zero {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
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

end SecondDerivModulus

end PartitionAndModulus

section StepModulus

variable {Ω : Type*} {d : ℕ}

/-- The Taylor remainder modulus on the dyadic partition of `[0, t]`. -/
noncomputable def stepModulus (f : (Fin d → ℝ) → ℝ) (t : ℝ≥0)
    (X : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  secondDerivModulus f (gridRadius t X n ω) (dyadicSpatialMesh t X n ω)

/-- The Taylor remainder modulus along the dyadic partition is nonnegative. -/
lemma stepModulus_nonneg {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ stepModulus f t X n ω :=
  secondDerivModulus_nonneg hf _ _

private lemma stepModulus_segment_bound {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) {k : ℕ} (hk : k < 2 ^ n)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (i j : Fin d) :
    |partialDeriv i (partialDeriv j f)
        (X (dyadicPartition t n k) ω + c • (X (dyadicPartition t n (k + 1)) ω -
          X (dyadicPartition t n k) ω)) -
      partialDeriv i (partialDeriv j f) (X (dyadicPartition t n k) ω)| ≤
      stepModulus f t X n ω := by
  let x : Fin d → ℝ := X (dyadicPartition t n k) ω
  let y : Fin d → ℝ := X (dyadicPartition t n (k + 1)) ω
  let m : ℕ := gridRadius t X n ω
  have hk1 : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt hk
  have hk0 : k ≤ 2 ^ n := Nat.le_of_lt hk
  have hx : ‖x‖ ≤ (m : ℝ) := gridRadius_norm_le t X n ω hk0
  have hy : ‖y‖ ≤ (m : ℝ) := gridRadius_norm_le t X n ω hk1
  have hz_norm : ‖x + c • (y - x)‖ ≤ (m : ℝ) := by
    have hz_eq : x + c • (y - x) = (1 - c) • x + c • y := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    rw [hz_eq]
    have hc0 : 0 ≤ c := hc.1
    have hc1 : c ≤ 1 := hc.2
    have h1c : 0 ≤ 1 - c := by linarith
    calc ‖(1 - c) • x + c • y‖ ≤ ‖(1 - c) • x‖ + ‖c • y‖ := norm_add_le _ _
      _ = (1 - c) * ‖x‖ + c * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1c, abs_of_nonneg hc0]
      _ ≤ (1 - c) * m + c * m := by
          gcongr
      _ = m := by ring
  have hdist : dist (x + c • (y - x)) x ≤ dyadicSpatialMesh t X n ω := by
    have hsub : (x + c • (y - x)) - x = c • (y - x) := by abel
    have hnorm : ‖(x + c • (y - x)) - x‖ = |c| * ‖y - x‖ := by
      rw [hsub, norm_smul, Real.norm_eq_abs]
    have hle_c : |c| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1], hc.2⟩
    have hdist_yx : dist y x ≤ dyadicSpatialMesh t X n ω := spatialMesh_bound t X n ω hk
    calc dist (x + c • (y - x)) x = ‖(x + c • (y - x)) - x‖ := dist_eq_norm _ _
      _ = |c| * ‖y - x‖ := hnorm
      _ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right hle_c (norm_nonneg _)
      _ = dist y x := by rw [one_mul, dist_eq_norm, norm_sub_rev]
      _ ≤ dyadicSpatialMesh t X n ω := hdist_yx
  exact secondDerivModulus_bound hf hx hz_norm hdist

private lemma measurable_spatialMesh [MeasurableSpace Ω] (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ)
    (hX : ∀ s, Measurable (X s)) : Measurable (dyadicSpatialMesh t X n) := by
  have hne : (Finset.range (2 ^ n)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (pow_pos (by norm_num : (0 : ℕ) < 2) n)⟩
  unfold dyadicSpatialMesh
  convert Finset.measurable_sup' hne (f := fun k (ω : Ω) =>
    dist (X (dyadicPartition t n (k + 1)) ω) (X (dyadicPartition t n k) ω))
    (fun k _ => ((hX (dyadicPartition t n (k + 1))).dist (hX (dyadicPartition t n k)))) using 1
  ext ω
  exact (Finset.sup'_apply (C := fun _ : Ω => ℝ) hne
    (fun k (ω : Ω) => dist (X (dyadicPartition t n (k + 1)) ω) (X (dyadicPartition t n k) ω)) ω).symm

private lemma measurable_gridRadius [MeasurableSpace Ω] (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ)
    (hX : ∀ s, Measurable (X s)) : Measurable (gridRadius t X n) := by
  have hne : (Finset.range (2 ^ n + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  unfold gridRadius
  have hsup : Measurable fun ω => (Finset.range (2 ^ n + 1)).sup' hne
      (fun k => ‖X (dyadicPartition t n k) ω‖) := by
    convert Finset.measurable_sup' hne (f := fun k (ω : Ω) => ‖X (dyadicPartition t n k) ω‖)
      (fun k _ => (hX (dyadicPartition t n k)).norm) using 1
    ext ω
    exact (Finset.sup'_apply (C := fun _ : Ω => ℝ) hne
      (fun k (ω : Ω) => ‖X (dyadicPartition t n k) ω‖) ω).symm
  exact Nat.measurable_ceil.comp hsup

/-- If the process `X` is measurable at every time, its Taylor remainder modulus is measurable. -/
lemma measurable_stepModulus [MeasurableSpace Ω] {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ) (hX : ∀ s, Measurable (X s)) :
    Measurable (stepModulus f t X n) := by
  have hpair : Measurable fun ω => (gridRadius t X n ω, dyadicSpatialMesh t X n ω) :=
    (measurable_gridRadius t X n hX).prodMk (measurable_spatialMesh t X n hX)
  unfold stepModulus
  convert (measurable_secondDerivModulus hf).comp hpair using 1
  ext ω
  rfl

/-- Along a continuous path, the Taylor remainder modulus on the dyadic partition tends to `0`. -/
lemma stepModulus_tendsto_zero {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (ω : Ω) (hcont : Continuous fun s => X s ω) :
    Tendsto (fun n : ℕ => stepModulus f t X n ω) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hcont.continuousOn
  let M : ℕ := Nat.ceil C
  have hgridM : ∀ n : ℕ, gridRadius t X n ω ≤ M := by
    intro n
    have hsup : (Finset.range (2 ^ n + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun k => ‖X (dyadicPartition t n k) ω‖) ≤ (M : ℝ) := by
      refine Finset.sup'_le _ _ fun k hk => ?_
      have hk_le : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmem : dyadicPartition t n k ∈ Set.Icc (0 : ℝ≥0) t := ⟨bot_le, dyadicPartition_le_top t n hk_le⟩
      exact (hC _ hmem).trans (Nat.le_ceil C)
    exact Nat.ceil_le.mpr hsup
  have hle : ∀ n : ℕ, stepModulus f t X n ω ≤
      secondDerivModulus f M (dyadicSpatialMesh t X n ω) := by
    intro n
    exact secondDerivModulus_mono hf (hgridM n) le_rfl
  have hsp := spatialMesh_tendsto t X ω hcont
  have hcomp := (tendsto_secondDerivModulus_zero hf M).comp hsp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
    (fun n => stepModulus_nonneg hf t X n ω) hle

end StepModulus

section TaylorAlongPartition

variable {Ω : Type*} {d : ℕ}

/-- The first-order term in the Taylor expansion along the dyadic partition of `[0, t]`. -/
noncomputable def firstOrderIncrementSum (f : (Fin d → ℝ) → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), ∑ i : Fin d,
    partialDeriv i f (X (dyadicPartition t n k) ω) *
      (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i)

/-- The second-order term in the Taylor expansion along the dyadic partition of `[0, t]`. -/
noncomputable def secondOrderIncrementSum (f : (Fin d → ℝ) → ℝ) (X : ℝ≥0 → Ω → Fin d → ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), ∑ i : Fin d, ∑ j : Fin d,
    partialDeriv i (partialDeriv j f) (X (dyadicPartition t n k) ω) *
      (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) *
      (X (dyadicPartition t n (k + 1)) ω j - X (dyadicPartition t n k) ω j)

/-- The sum of squared increments along the dyadic partition of `[0, t]`. -/
noncomputable def squareIncrementSum (X : ℝ≥0 → Ω → Fin d → ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), ∑ i : Fin d,
    (X (dyadicPartition t n (k + 1)) ω i - X (dyadicPartition t n k) ω i) ^ 2

private lemma sum_sum_abs_mul_le_sq (h : Fin d → ℝ) :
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

/-- Taylor remainder bound along the dyadic partition: the remainder after the first- and
second-order increment sums is bounded by half the step modulus times the squared increment sum. -/
lemma abs_taylor_remainder_le {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (t : ℝ≥0) (X : ℝ≥0 → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) :
    |f (X t ω) - f (X 0 ω) - firstOrderIncrementSum f X t n ω - (1 / 2) * secondOrderIncrementSum f X t n ω|
      ≤ (1 / 2) * stepModulus f t X n ω * ((d : ℝ) ^ 2 * squareIncrementSum X t n ω) := by
  let N : ℕ := 2 ^ n
  let x : ℕ → Fin d → ℝ := fun k => X (dyadicPartition t n k) ω
  let rem : ℕ → ℝ := fun k => f (x (k + 1)) - f (x k) -
    ∑ i : Fin d, partialDeriv i f (x k) * (x (k + 1) i - x k i) -
    (1 / 2) * ∑ i : Fin d, ∑ j : Fin d,
      partialDeriv i (partialDeriv j f) (x k) * (x (k + 1) i - x k i) * (x (k + 1) j - x k j)
  have htel_left : f (X t ω) - f (X 0 ω) - firstOrderIncrementSum f X t n ω - (1 / 2) * secondOrderIncrementSum f X t n ω =
      ∑ k ∈ Finset.range N, rem k := by
    have htel : ∑ k ∈ Finset.range N, (f (x (k + 1)) - f (x k)) = f (X t ω) - f (X 0 ω) := by
      have h := Finset.sum_range_sub (f := fun k => f (x k)) N
      have hN : x N = X t ω := by
        dsimp [x, N]
        rw [dyadicPartition_top]
      have h0 : x 0 = X 0 ω := by
        dsimp [x]
        rw [dyadicPartition_zero]
      simpa [hN, h0] using h
    simp only [firstOrderIncrementSum, secondOrderIncrementSum, N, x] at *
    rw [← htel]
    rw [← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
  have hbound_each : ∀ k ∈ Finset.range N,
      |rem k| ≤ (1 / 2) * stepModulus f t X n ω *
        (∑ i : Fin d, ∑ j : Fin d, |(x (k + 1) i - x k i) * (x (k + 1) j - x k j)|) := by
    intro k hk
    have hklt : k < 2 ^ n := Finset.mem_range.mp hk
    have hosc : ∀ c : ℝ, c ∈ Set.Icc (0 : ℝ) 1 → ∀ i j : Fin d,
        |partialDeriv i (partialDeriv j f) (x k + c • (x (k + 1) - x k)) -
          partialDeriv i (partialDeriv j f) (x k)| ≤ stepModulus f t X n ω := by
      intro c hc i j
      exact stepModulus_segment_bound hf t X n ω hklt hc i j
    have h := taylor_second_order_bound hf (x k) (x (k + 1)) hosc
    simpa [rem, x, Pi.sub_apply] using h
  have hw_nonneg : 0 ≤ (1 / 2) * stepModulus f t X n ω :=
    mul_nonneg (by norm_num) (stepModulus_nonneg hf t X n ω)
  calc |f (X t ω) - f (X 0 ω) - firstOrderIncrementSum f X t n ω - (1 / 2) * secondOrderIncrementSum f X t n ω|
      = |∑ k ∈ Finset.range N, rem k| := by rw [htel_left]
    _ ≤ ∑ k ∈ Finset.range N, |rem k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (1 / 2) * stepModulus f t X n ω *
          (∑ i : Fin d, ∑ j : Fin d, |(x (k + 1) i - x k i) * (x (k + 1) j - x k j)|) :=
        Finset.sum_le_sum hbound_each
    _ = (1 / 2) * stepModulus f t X n ω *
          (∑ k ∈ Finset.range N, ∑ i : Fin d, ∑ j : Fin d,
            |(x (k + 1) i - x k i) * (x (k + 1) j - x k j)|) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / 2) * stepModulus f t X n ω *
          (∑ k ∈ Finset.range N, ((d : ℝ) ^ 2 * ∑ i : Fin d, (x (k + 1) i - x k i) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ hw_nonneg
        exact Finset.sum_le_sum fun k _ => sum_sum_abs_mul_le_sq (fun i => x (k + 1) i - x k i)
    _ = (1 / 2) * stepModulus f t X n ω * ((d : ℝ) ^ 2 * squareIncrementSum X t n ω) := by
        congr 1
        rw [← Finset.mul_sum]
        simp [squareIncrementSum, N, x]

end TaylorAlongPartition

end Kallenberg.Internal.StochasticCalculus
