/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.FiniteVariationJumpParts
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.MartingaleOrthogonality
public import Kallenberg.Internal.Semimartingales.FiniteVariationCovariation
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.Semimartingales.OptionalCovariationCauchySchwarz
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.CovariationIncrementSums
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.JumpSums

/-! # Brackets of the continuous and purely discontinuous parts

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.MartingaleParts`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### Finite and infinite-dimensional triangle inequalities -/

/-- The triangle inequality in finite-dimensional Euclidean space, written with square roots of
sums of squares. -/
private lemma sqrt_sum_sq_sub_le_finset {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (x i - y i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2) := by
  have hB : 0 ≤ ∑ i ∈ s, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hC : 0 ≤ ∑ i ∈ s, y i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h1 : ∑ i ∈ s, (x i - y i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2)) ^ 2 := by
    have hcs : ∑ i ∈ s, (-x i) * y i ≤
        Real.sqrt (∑ i ∈ s, (-x i) ^ 2) * Real.sqrt (∑ i ∈ s, y i ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s (fun i ↦ -x i) y
    have hneg : ∑ i ∈ s, (-x i) ^ 2 = ∑ i ∈ s, x i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hneg] at hcs
    have hsq : (Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2)) ^ 2 =
        ∑ i ∈ s, x i ^ 2 + ∑ i ∈ s, y i ^ 2 +
          2 * (Real.sqrt (∑ i ∈ s, x i ^ 2) * Real.sqrt (∑ i ∈ s, y i ^ 2)) := by
      rw [add_sq, Real.sq_sqrt hB, Real.sq_sqrt hC]
      ring
    calc ∑ i ∈ s, (x i - y i) ^ 2
        = ∑ i ∈ s, ((x i ^ 2 + y i ^ 2) + 2 * ((-x i) * y i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ s, x i ^ 2 + ∑ i ∈ s, y i ^ 2 + 2 * ∑ i ∈ s, (-x i) * y i := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ∑ i ∈ s, x i ^ 2 + ∑ i ∈ s, y i ^ 2 +
            2 * (Real.sqrt (∑ i ∈ s, x i ^ 2) * Real.sqrt (∑ i ∈ s, y i ^ 2)) := by
          linarith
      _ = (Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2)) ^ 2 := hsq.symm
  have h2 : Real.sqrt (∑ i ∈ s, (x i - y i) ^ 2) ≤
      Real.sqrt ((Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2)) ^ 2) :=
    Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h2

/-- The triangle inequality for sums of squares over a possibly infinite index set. -/
private lemma sqrt_tsum_sq_sub_le {ι : Type*} {x y z : ι → ℝ}
    (hxyz : ∀ i, z i = x i - y i)
    (hx : Summable fun i ↦ x i ^ 2) (hy : Summable fun i ↦ y i ^ 2) :
    Real.sqrt (∑' i, z i ^ 2) ≤
      Real.sqrt (∑' i, x i ^ 2) + Real.sqrt (∑' i, y i ^ 2) := by
  have hsum_le : ∑' i, z i ^ 2 ≤
      (Real.sqrt (∑' i, x i ^ 2) + Real.sqrt (∑' i, y i ^ 2)) ^ 2 := by
    refine Real.tsum_le_of_sum_le (fun i => sq_nonneg (z i)) fun F => ?_
    have hfin := sqrt_sum_sq_sub_le_finset F x y
    have hfin' : ∑ i ∈ F, (x i - y i) ^ 2 ≤
        (Real.sqrt (∑ i ∈ F, x i ^ 2) + Real.sqrt (∑ i ∈ F, y i ^ 2)) ^ 2 := by
      have hA : 0 ≤ ∑ i ∈ F, (x i - y i) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin 2
      rwa [Real.sq_sqrt hA] at hsq
    have hxle : ∑ i ∈ F, x i ^ 2 ≤ ∑' i, x i ^ 2 :=
      hx.sum_le_tsum F (fun i _ => sq_nonneg (x i))
    have hyle : ∑ i ∈ F, y i ^ 2 ≤ ∑' i, y i ^ 2 :=
      hy.sum_le_tsum F (fun i _ => sq_nonneg (y i))
    have hF : ∑ i ∈ F, z i ^ 2 = ∑ i ∈ F, (x i - y i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hxyz i]
    rw [hF]
    calc ∑ i ∈ F, (x i - y i) ^ 2
        ≤ (Real.sqrt (∑ i ∈ F, x i ^ 2) + Real.sqrt (∑ i ∈ F, y i ^ 2)) ^ 2 := hfin'
      _ ≤ (Real.sqrt (∑' i, x i ^ 2) + Real.sqrt (∑' i, y i ^ 2)) ^ 2 := by
          gcongr
  have h2 := Real.sqrt_le_sqrt hsum_le
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h2

/-! ### Converting the `ENNReal` Cauchy--Schwarz bound on a covariation -/

/-- From the `ENNReal` Cauchy--Schwarz bound for `k = [F, H]_t` in terms of the two brackets
`c = [F]_t ≥ 0` and `g = [H]_t ≥ 0`, one gets `|k| ≤ √(c g)`. -/
private lemma abs_le_sqrt_mul_of_enorm_le {k c g : ℝ} (hc : 0 ≤ c) (hg : 0 ≤ g)
    (h : ‖k‖ₑ ≤ (ENNReal.ofReal c * ENNReal.ofReal g) ^ (1 / 2 : ℝ)) :
    |k| ≤ Real.sqrt (c * g) := by
  rw [Real.enorm_eq_ofReal_abs] at h
  have hcg : 0 ≤ c * g := mul_nonneg hc hg
  have hrhs : (ENNReal.ofReal c * ENNReal.ofReal g) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (c * g)) := by
    rw [← ENNReal.ofReal_mul hc, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg hcg (by norm_num)]
  rw [hrhs] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 h

/-! ### The bracket of a purely discontinuous semi-martingale -/

/-- For a purely discontinuous semi-martingale `D` and a version `R` of `[D]`, almost surely at each
fixed positive time `t`, `R_t = ∑_{s ≤ t} (ΔD_s)²`. -/
private theorem ae_eq_tsum_sq_pathJump_of_isPurelyDiscontinuous_at
    (h𝓕 : 𝓕.IsCompleteFor P) {D R : ℝ≥0 → Ω → ℝ}
    (hD : IsPurelyDiscontinuousSemimartingale 𝓕 P D) (hR : IsOptionalCovariation 𝓕 P D D R)
    {t : ℝ≥0} (ht : 0 < t) :
    R t =ᵐ[P] fun ω => ∑' s : Set.Iic t, pathJump (fun r ↦ D r ω) (s : ℝ≥0) ^ 2 := by
  have hDsem : IsSemimartingale 𝓕 P D :=
    IsPurelyDiscontinuousSemimartingale.isSemimartingale hD
  obtain ⟨M, A, hdec, N, hN, hlim⟩ := hD
  let F : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω => N n t ω + A t ω
  let H : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω => M t ω - N n t ω
  have hF_ad (n : ℕ) : Adapted 𝓕 (F n) :=
    (hN n).1.stronglyAdapted.adapted.add hdec.adapted_variation
  have hF_cad (n : ℕ) : ∀ᵐ ω ∂P, IsCadlag fun s => F n s ω := by
    filter_upwards [(hN n).2.1, hdec.isCadlag_variation] with ω h1 h2 using h1.fun_add h2
  have hF_fv (n : ℕ) : HasLocallyFiniteVariation P (F n) :=
    hasLocallyFiniteVariation_add (hN n).2.2 hdec.hasLocallyFiniteVariation
  have hF_sem (n : ℕ) : IsSemimartingale 𝓕 P (F n) :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 (F n) (hF_ad n) (hF_cad n) (hF_fv n)
  have hH_lm (n : ℕ) : IsLocalMartingale 𝓕 P (H n) :=
    IsLocalMartingale.sub h𝓕 hdec.isLocalMartingale (hN n).1
      (hdec.isCadlag_martingale.mono fun ω h => h.isRightContinuous)
      ((hN n).2.1.mono fun ω h => h.isRightContinuous)
  have hH_cad (n : ℕ) : ∀ᵐ ω ∂P, IsCadlag fun s => H n s ω := by
    filter_upwards [hdec.isCadlag_martingale, (hN n).2.1] with ω h1 h2 using h1.fun_sub h2
  have hH_sem (n : ℕ) : IsSemimartingale 𝓕 P (H n) :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 (H n) (hH_lm n) (hH_cad n)
  have hC_exists (n : ℕ) : ∃ C : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P (F n) (F n) C :=
    (exists_isOptionalCovariation_and_unique h𝓕 (hF_sem n) (hF_sem n)).1
  choose C hC using hC_exists
  have hK_exists (n : ℕ) : ∃ K : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P (F n) (H n) K :=
    (exists_isOptionalCovariation_and_unique h𝓕 (hF_sem n) (hH_sem n)).1
  choose K hK using hK_exists
  have hG_exists (n : ℕ) : ∃ G : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P (H n) (H n) G :=
    (exists_isOptionalCovariation_and_unique h𝓕 (hH_sem n) (hH_sem n)).1
  choose G hG using hG_exists
  -- `R` is indistinguishable from `C + 2 K + G`
  have hR_eq (n : ℕ) : Indistinguishable P R (fun t ω => C n t ω + 2 * K n t ω + G n t ω) := by
    have hHF : IsOptionalCovariation 𝓕 P (H n) (F n) (K n) := isOptionalCovariation_comm.1 (hK n)
    have h1 : IsOptionalCovariation 𝓕 P (fun t ω => F n t ω + H n t ω) (F n)
        (fun t ω => C n t ω + K n t ω) := by
      have h := isOptionalCovariation_linear h𝓕 (hC n) hHF 1 1
      refine IsOptionalCovariation.congr h𝓕 h ?_ (.refl P (F n)) ?_
      · exact .of_forall fun t ω => by ring
      · exact .of_forall fun t ω => by ring
    have h2 : IsOptionalCovariation 𝓕 P (fun t ω => F n t ω + H n t ω) (H n)
        (fun t ω => K n t ω + G n t ω) := by
      have h := isOptionalCovariation_linear h𝓕 (hK n) (hG n) 1 1
      refine IsOptionalCovariation.congr h𝓕 h ?_ (.refl P (H n)) ?_
      · exact .of_forall fun t ω => by ring
      · exact .of_forall fun t ω => by ring
    have h1' : IsOptionalCovariation 𝓕 P (F n) (fun t ω => F n t ω + H n t ω)
        (fun t ω => C n t ω + K n t ω) := isOptionalCovariation_comm.1 h1
    have h2' : IsOptionalCovariation 𝓕 P (H n) (fun t ω => F n t ω + H n t ω)
        (fun t ω => K n t ω + G n t ω) := isOptionalCovariation_comm.1 h2
    have h3 := isOptionalCovariation_linear h𝓕 h1' h2' 1 1
    have hR'_version : IsOptionalCovariation 𝓕 P (fun t ω => F n t ω + H n t ω)
        (fun t ω => F n t ω + H n t ω) (fun t ω => C n t ω + 2 * K n t ω + G n t ω) := by
      refine IsOptionalCovariation.congr h𝓕 h3 (.of_forall fun t ω => by ring) (.refl P _) ?_
      exact .of_forall fun t ω => by ring
    have hD_eq : Indistinguishable P D (fun t ω => F n t ω + H n t ω) := by
      filter_upwards [hdec.indistinguishable] with ω hω t
      dsimp [F, H]
      rw [hω t]
      ring
    have hFH_sem : IsSemimartingale 𝓕 P (fun t ω => F n t ω + H n t ω) :=
      IsSemimartingale.congr h𝓕 hDsem hD_eq
    have hR_on_FH : IsOptionalCovariation 𝓕 P (fun t ω => F n t ω + H n t ω)
        (fun t ω => F n t ω + H n t ω) R :=
      IsOptionalCovariation.congr h𝓕 hR hD_eq hD_eq (.refl P R)
    exact (exists_isOptionalCovariation_and_unique h𝓕 hFH_sem hFH_sem).2.1 R _ hR_on_FH hR'_version
  have hC_nonneg (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ C n t ω := by
    have h0 := ((exists_isOptionalCovariation_and_unique h𝓕 (hF_sem n) (hF_sem n)).2.2 (C n) (hC n)).2.2.1
    have hm := ae_monotone_of_isOptionalCovariation_self h𝓕 (hC n)
    filter_upwards [h0, hm] with ω h0ω hmω t
    rw [← h0ω]
    exact hmω (zero_le : (0 : ℝ≥0) ≤ t)
  have hG_nonneg (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ G n t ω := by
    have h0 := ((exists_isOptionalCovariation_and_unique h𝓕 (hH_sem n) (hH_sem n)).2.2 (G n) (hG n)).2.2.1
    have hm := ae_monotone_of_isOptionalCovariation_self h𝓕 (hG n)
    filter_upwards [h0, hm] with ω h0ω hmω t
    rw [← h0ω]
    exact hmω (zero_le : (0 : ℝ≥0) ≤ t)
  have hKabs (n : ℕ) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      |K n s ω| ≤ Real.sqrt (C n s ω * G n s ω) := by
    filter_upwards [ae_enorm_optionalCovariation_le h𝓕 (hK n) (hC n) (hG n),
      hC_nonneg n, hG_nonneg n] with ω hKω hCω hGω s
    exact abs_le_sqrt_mul_of_enorm_le (hCω s) (hGω s) ((hKω s).1.trans (hKω s).2)
  have hR_sq (n : ℕ) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      R s ω ≤ (Real.sqrt (C n s ω) + Real.sqrt (G n s ω)) ^ 2 := by
    filter_upwards [hR_eq n, hKabs n, hC_nonneg n, hG_nonneg n] with ω hReq hKω hCω hGω s
    have hsq : (Real.sqrt (C n s ω) + Real.sqrt (G n s ω)) ^ 2 =
        C n s ω + 2 * Real.sqrt (C n s ω * G n s ω) + G n s ω := by
      rw [add_sq, Real.sq_sqrt (hCω s), Real.sq_sqrt (hGω s),
        Real.sqrt_mul (hCω s) (G n s ω)]
      ring
    rw [hReq s, hsq]
    have hK1 : K n s ω ≤ |K n s ω| := le_abs_self _
    have hK2 : |K n s ω| ≤ Real.sqrt (C n s ω * G n s ω) := hKω s
    linarith
  have hC_tsum (n : ℕ) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      C n s ω = ∑' u : Set.Iic s, pathJump (fun r ↦ F n r ω) (u : ℝ≥0) ^ 2 := by
    filter_upwards [ae_optionalCovariation_eq_tsum h𝓕 (hF_fv n) (hC n)] with ω hω s
    rw [(hω s).2]
    exact tsum_congr fun u => by ring
  have hH_tsum (n : ℕ) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      (Summable fun u : Set.Iic s => pathJump (fun r ↦ H n r ω) (u : ℝ≥0) ^ 2) ∧
        ∑' u : Set.Iic s, pathJump (fun r ↦ H n r ω) (u : ℝ≥0) ^ 2 ≤ G n s ω :=
    ae_tsum_sq_pathJump_le h𝓕 (hG n)
  have hD_tsum : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      (Summable fun u : Set.Iic s => pathJump (fun r ↦ D r ω) (u : ℝ≥0) ^ 2) ∧
        ∑' u : Set.Iic s, pathJump (fun r ↦ D r ω) (u : ℝ≥0) ^ 2 ≤ R s ω :=
    ae_tsum_sq_pathJump_le h𝓕 hR
  have hpath (n : ℕ) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      pathJump (fun r ↦ D r ω) s = pathJump (fun r ↦ F n r ω) s +
        pathJump (fun r ↦ H n r ω) s := by
    filter_upwards [hdec.indistinguishable, (hN n).2.1, hdec.isCadlag_variation,
      hdec.isCadlag_martingale] with ω hDω hNcad hAcad hMcad s
    have hFcad : IsCadlag fun r => F n r ω := hNcad.fun_add hAcad
    have hHcad : IsCadlag fun r => H n r ω := hMcad.fun_sub hNcad
    have hfun : (fun r => D r ω) = fun r => F n r ω + H n r ω := funext fun r => by
      rw [hDω r]
      dsimp [F, H]
      ring
    rw [hfun, pathJump_add_of_isCadlag hFcad hHcad]
  have hR_le_S (n : ℕ) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      R s ω ≤ (Real.sqrt (∑' u : Set.Iic s, pathJump (fun r ↦ D r ω) (u : ℝ≥0) ^ 2) +
        2 * Real.sqrt (G n s ω)) ^ 2 := by
    filter_upwards [hR_sq n, hC_tsum n, hH_tsum n, hD_tsum, hpath n, hG_nonneg n] with
      ω hRsqω hCtsumω hHtsumω hDtsumω hpathω hGω s
    let x : Set.Iic s → ℝ := fun u => pathJump (fun r => D r ω) (u : ℝ≥0)
    let y : Set.Iic s → ℝ := fun u => pathJump (fun r => H n r ω) (u : ℝ≥0)
    let z : Set.Iic s → ℝ := fun u => pathJump (fun r => F n r ω) (u : ℝ≥0)
    have hxyz : ∀ u, z u = x u - y u := fun u => by
      have h := hpathω (u : ℝ≥0)
      dsimp [x, y, z]
      linarith
    have hxsum : Summable fun u : Set.Iic s => x u ^ 2 := (hDtsumω s).1
    have hysum : Summable fun u : Set.Iic s => y u ^ 2 := (hHtsumω s).1
    have hmink : Real.sqrt (∑' u : Set.Iic s, z u ^ 2) ≤
        Real.sqrt (∑' u : Set.Iic s, x u ^ 2) + Real.sqrt (∑' u : Set.Iic s, y u ^ 2) :=
      sqrt_tsum_sq_sub_le hxyz hxsum hysum
    have hCeq : C n s ω = ∑' u : Set.Iic s, z u ^ 2 := hCtsumω s
    have hHy : ∑' u : Set.Iic s, y u ^ 2 ≤ G n s ω := (hHtsumω s).2
    have hsqrtC : Real.sqrt (C n s ω) ≤
        Real.sqrt (∑' u : Set.Iic s, x u ^ 2) + Real.sqrt (G n s ω) := by
      rw [hCeq]
      exact hmink.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hHy))
    have hle' : Real.sqrt (C n s ω) + Real.sqrt (G n s ω) ≤
        Real.sqrt (∑' u : Set.Iic s, x u ^ 2) + 2 * Real.sqrt (G n s ω) := by
      linarith
    have hRnn : 0 ≤ Real.sqrt (C n s ω) + Real.sqrt (G n s ω) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact (hRsqω s).trans (pow_le_pow_left₀ hRnn hle' 2)
  -- `G n t → 0` in `L¹`, hence along a subsequence almost surely
  have hG_lim_le (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (G n t ω) ∂P ≤
      4 * ∫⁻ ω, runningSup (H n) t ω ^ 2 ∂P :=
    lintegral_optionalCovariation_self_le_four_mul_lintegral_runningSup_sq h𝓕
      (hH_lm n) (hH_cad n) (hG n) t
  have hlim4 : Tendsto (fun n => 4 * ∫⁻ ω, runningSup (H n) t ω ^ 2 ∂P) atTop (𝓝 0) := by
    have h := hlim t ht
    simpa [H] using ENNReal.Tendsto.const_mul (a := (4 : ℝ≥0∞)) h (Or.inr (by norm_num))
  have hGlim : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (G n t ω) ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim4 (fun _ => zero_le) hG_lim_le
  have hGmeas (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (G n t ω)) P := by
    have hGad : Adapted 𝓕 (G n) :=
      ((exists_isOptionalCovariation_and_unique h𝓕 (hH_sem n) (hH_sem n)).2.2 (G n) (hG n)).1
    have hmeas : Measurable (fun ω => G n t ω) :=
      ((hGad t).stronglyMeasurable.mono (𝓕.le t)).measurable
    exact (Measurable.ennreal_ofReal hmeas).aemeasurable
  have hTI_enn : TendstoInMeasure P (fun n ω => ENNReal.ofReal (G n t ω)) atTop (fun _ => 0) :=
    tendstoInMeasure_zero_of_lintegral hGmeas hGlim
  have hGnonneg_t (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ G n t ω := (hG_nonneg n).mono fun ω h => h t
  have hTI_real : TendstoInMeasure P (fun n ω => G n t ω) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_ne_top fun ε hε _hε_top => ?_
    have hA : Tendsto (fun n => P {ω | ε ≤ ENNReal.ofReal (G n t ω)}) atTop (𝓝 0) := by
      have h := hTI_enn ε hε
      simpa only [ENNReal.edist_zero_right] using h
    refine hA.congr' (Eventually.of_forall fun n => ?_)
    have hset : {ω | ε ≤ edist (G n t ω) 0} =ᵐ[P] {ω | ε ≤ ENNReal.ofReal (G n t ω)} := by
      filter_upwards [hGnonneg_t n] with ω hω
      simp only [edist_zero_right, Real.enorm_eq_ofReal_abs, abs_of_nonneg hω]
    exact (measure_congr hset).symm
  obtain ⟨φ, -, hφae⟩ := hTI_real.exists_seq_tendsto_ae
  have hbound_all : ∀ᵐ ω ∂P, ∀ k : ℕ, R t ω ≤
      (Real.sqrt (∑' u : Set.Iic t, pathJump (fun r => D r ω) (u : ℝ≥0) ^ 2) +
        2 * Real.sqrt (G (φ k) t ω)) ^ 2 :=
    ae_all_iff.2 fun k => (hR_le_S (φ k)).mono fun ω h => h t
  filter_upwards [hφae, hbound_all, hD_tsum] with ω hφω hboundω hDω
  let S : ℝ := ∑' u : Set.Iic t, pathJump (fun r => D r ω) (u : ℝ≥0) ^ 2
  have hSnn : 0 ≤ S := tsum_nonneg fun u => sq_nonneg _
  have hlim1 : Tendsto (fun k => 2 * Real.sqrt (G (φ k) t ω)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul hφω.sqrt
    simpa using h
  have hlimsum : Tendsto (fun k => Real.sqrt S + 2 * Real.sqrt (G (φ k) t ω))
      atTop (𝓝 (Real.sqrt S)) := by
    have h := (tendsto_const_nhds (x := Real.sqrt S)).add hlim1
    simpa using h
  have hRHS_lim : Tendsto (fun k => (Real.sqrt S + 2 * Real.sqrt (G (φ k) t ω)) ^ 2)
      atTop (𝓝 S) := by
    have h := hlimsum.pow 2
    simpa [Real.sq_sqrt hSnn] using h
  have hle : R t ω ≤ S :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hRHS_lim (Eventually.of_forall fun k => hboundω k)
  exact le_antisymm hle (hDω t).2

/-- Step for [kallenberg2021], Theorem 20.14: for a purely discontinuous semi-martingale `D` and a
version `R` of `[D]`, almost surely for all `t`, `R_t = ∑_{s ≤ t} (ΔD_s)²`. -/
theorem ae_optionalCovariation_self_eq_tsum_sq_pathJump_of_isPurelyDiscontinuousSemimartingale
    (h𝓕 : 𝓕.IsCompleteFor P) {D R : ℝ≥0 → Ω → ℝ}
    (hD : IsPurelyDiscontinuousSemimartingale 𝓕 P D) (hR : IsOptionalCovariation 𝓕 P D D R) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      R t ω = ∑' s : Set.Iic t, pathJump (fun r ↦ D r ω) (s : ℝ≥0) ^ 2 := by
  have hDsem : IsSemimartingale 𝓕 P D :=
    IsPurelyDiscontinuousSemimartingale.isSemimartingale hD
  have hRprop := (exists_isOptionalCovariation_and_unique h𝓕 hDsem hDsem).2.2 R hR
  have hRcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ R t ω := hRprop.2.1
  have hR0 : ∀ᵐ ω ∂P, R 0 ω = 0 := hRprop.2.2.1
  have hRvar : HasLocallyFiniteVariation P R := hRprop.2.2.2
  have hΔR := ae_pathJump_optionalCovariation h𝓕 hR
  have hRat (q : ℚ≥0) : R (q : ℝ≥0) =ᵐ[P] fun ω =>
      ∑' s : Set.Iic (q : ℝ≥0), pathJump (fun r ↦ D r ω) (s : ℝ≥0) ^ 2 := by
    by_cases hq : (0 : ℝ≥0) < (q : ℝ≥0)
    · exact ae_eq_tsum_sq_pathJump_of_isPurelyDiscontinuous_at h𝓕 hD hR hq
    · have hq0 : (q : ℝ≥0) = 0 := le_antisymm (le_of_not_gt hq) zero_le
      filter_upwards [hR0] with ω hω
      rw [hq0, hω]
      exact (tsum_Iic_zero (f := fun s ↦ pathJump (fun r => D r ω) s ^ 2) (by simp [Kallenberg.Internal.Compensator.pathJump_zero])).symm
  have hRat_all : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, R (q : ℝ≥0) ω =
      ∑' s : Set.Iic (q : ℝ≥0), pathJump (fun r ↦ D r ω) (s : ℝ≥0) ^ 2 :=
    ae_all_iff.2 hRat
  have hSrc : ∀ᵐ ω ∂P, IsRightContinuous fun t : ℝ≥0 =>
      ∑' s : Set.Iic t, pathJump (fun r ↦ D r ω) (s : ℝ≥0) ^ 2 := by
    filter_upwards [hRvar, hRcad, hΔR] with ω hvar hcad hΔ
    have hrc : IsRightContinuous (fun t => R t ω) := hcad.isRightContinuous
    have hjd := isCadlag_finiteVariationJumpPart_and_pathJump_eq (A := R) (ω := ω) hvar hrc
    have hEq : (fun t => finiteVariationJumpPart R t ω) =
        fun t : ℝ≥0 => ∑' s : Set.Iic t, pathJump (fun r ↦ D r ω) (s : ℝ≥0) ^ 2 := by
      funext t
      simp only [finiteVariationJumpPart]
      exact tsum_congr fun s => by rw [hΔ (s : ℝ≥0), sq]
    rw [hEq] at hjd
    exact hjd.2.1.isRightContinuous
  have hRrc : ∀ᵐ ω ∂P, IsRightContinuous fun t : ℝ≥0 => R t ω :=
    hRcad.mono fun ω h => h.isRightContinuous
  filter_upwards [hRat_all, hRrc, hSrc] with ω hrat hrcR hrcS
  intro t
  exact Kallenberg.Internal.Feller.eq_of_forall_rat_lt hrcR hrcS (n := t + 1)
    (fun q _ => hrat q) (lt_add_one t)

/-- Step for [kallenberg2021], Theorem 20.14: for a purely discontinuous semi-martingale `D` and a
version `R` of `[D]`, `R` is indistinguishable from its jump part `finiteVariationJumpPart R`. -/
theorem indistinguishable_finiteVariationJumpPart_of_isPurelyDiscontinuousSemimartingale
    (h𝓕 : 𝓕.IsCompleteFor P) {D R : ℝ≥0 → Ω → ℝ}
    (hD : IsPurelyDiscontinuousSemimartingale 𝓕 P D) (hR : IsOptionalCovariation 𝓕 P D D R) :
    Indistinguishable P R (finiteVariationJumpPart R) := by
  have h := ae_optionalCovariation_self_eq_tsum_sq_pathJump_of_isPurelyDiscontinuousSemimartingale
    h𝓕 hD hR
  have hΔ := ae_pathJump_optionalCovariation h𝓕 hR
  filter_upwards [h, hΔ] with ω hω hΔω t
  rw [hω t]
  simp only [finiteVariationJumpPart]
  exact tsum_congr fun s => by rw [hΔω (s : ℝ≥0), sq]

/-! ### The brackets of the continuous and purely discontinuous parts -/

/-- [kallenberg2021], Theorem 20.14 (ii): `[X^c] = [X]^c` and `[X^d] = [X]^d`. Here `Y = X^c`,
`X^d = X - X_0 - Y`, and `Q = [X]`; the right-hand sides are the continuous part and the jump part
of the increasing process `Q`. -/
theorem isOptionalCovariation_finiteVariationContinuousPart_and_jumpPart
    (h𝓕 : 𝓕.IsCompleteFor P) {X Y Q : ℝ≥0 → Ω → ℝ}
    (hY : IsContinuousMartingalePart 𝓕 P X Y) (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    IsOptionalCovariation 𝓕 P Y Y (finiteVariationContinuousPart Q) ∧
      IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - X 0 ω - Y t ω)
        (fun t ω ↦ X t ω - X 0 ω - Y t ω) (finiteVariationJumpPart Q) := by
  let D : ℝ≥0 → Ω → ℝ := fun t ω => X t ω - X 0 ω - Y t ω
  have hD_pd : IsPurelyDiscontinuousSemimartingale 𝓕 P D := hY.isPurelyDiscontinuous
  have hXsem : IsSemimartingale 𝓕 P X := hY.isSemimartingale
  have hYsem : IsSemimartingale 𝓕 P Y :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 Y
      hY.isContinuousLocalMartingale.toIsLocalMartingale
      (hY.isContinuousLocalMartingale.continuous.mono fun ω h => h.isCadlag)
  have hDsem : IsSemimartingale 𝓕 P D :=
    IsPurelyDiscontinuousSemimartingale.isSemimartingale hD_pd
  -- `Q` is a version of `[Y + D]`
  have hQsub1 : IsOptionalCovariation 𝓕 P (fun t ω => X t ω - X 0 ω) X Q :=
    (isOptionalCovariation_sub_initial_iff h𝓕 hXsem hXsem Q).1 hQ
  have hQcomm : IsOptionalCovariation 𝓕 P X (fun t ω => X t ω - X 0 ω) Q :=
    isOptionalCovariation_comm.1 hQsub1
  have hXsub_sem : IsSemimartingale 𝓕 P (fun t ω => X t ω - X 0 ω) :=
    (isSemimartingale_of_isOptionalCovariation hQsub1).1
  have hQsub2 : IsOptionalCovariation 𝓕 P (fun t ω => X t ω - X 0 ω)
      (fun t ω => X t ω - X 0 ω) Q :=
    (isOptionalCovariation_sub_initial_iff h𝓕 hXsem hXsub_sem Q).1 hQcomm
  have hYD_eq : Indistinguishable P (fun t ω => Y t ω + D t ω)
      (fun t ω => X t ω - X 0 ω) :=
    .of_forall fun t ω => by dsimp [D]; ring
  have hQ_YD : IsOptionalCovariation 𝓕 P (fun t ω => Y t ω + D t ω)
      (fun t ω => Y t ω + D t ω) Q :=
    IsOptionalCovariation.congr h𝓕 hQsub2 hYD_eq.symm hYD_eq.symm (.refl P Q)
  -- `[Y, D] = 0`
  have hYD0 : IsOptionalCovariation 𝓕 P Y D fun _ _ => 0 :=
    isOptionalCovariation_zero_of_isPurelyDiscontinuousSemimartingale h𝓕
      hY.isContinuousLocalMartingale hD_pd
  -- versions `CY = [Y]` and `CD = [D]`
  obtain ⟨CY, hCY⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hYsem hYsem).1
  obtain ⟨CD, hCD⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hDsem hDsem).1
  have hQ_eq : Indistinguishable P Q (fun t ω => CY t ω + CD t ω) := by
    have hDY0 : IsOptionalCovariation 𝓕 P D Y fun _ _ => 0 := isOptionalCovariation_comm.1 hYD0
    have h1 : IsOptionalCovariation 𝓕 P (fun t ω => Y t ω + D t ω) Y
        (fun t ω => CY t ω + 0) := by
      refine IsOptionalCovariation.congr h𝓕 (isOptionalCovariation_linear h𝓕 hCY hDY0 1 1)
        (.of_forall fun t ω => by ring) (.refl P Y) (.of_forall fun t ω => by ring)
    have h2 : IsOptionalCovariation 𝓕 P (fun t ω => Y t ω + D t ω) D
        (fun t ω => 0 + CD t ω) := by
      refine IsOptionalCovariation.congr h𝓕 (isOptionalCovariation_linear h𝓕 hYD0 hCD 1 1)
        (.of_forall fun t ω => by ring) (.refl P D) (.of_forall fun t ω => by ring)
    have h1' : IsOptionalCovariation 𝓕 P Y (fun t ω => Y t ω + D t ω)
        (fun t ω => CY t ω + 0) := isOptionalCovariation_comm.1 h1
    have h2' : IsOptionalCovariation 𝓕 P D (fun t ω => Y t ω + D t ω)
        (fun t ω => 0 + CD t ω) := isOptionalCovariation_comm.1 h2
    have h3 := isOptionalCovariation_linear h𝓕 h1' h2' 1 1
    have h3' : IsOptionalCovariation 𝓕 P (fun t ω => Y t ω + D t ω)
        (fun t ω => Y t ω + D t ω) (fun t ω => CY t ω + CD t ω) := by
      refine IsOptionalCovariation.congr h𝓕 h3 (.of_forall fun t ω => by ring) (.refl P _) ?_
      exact .of_forall fun t ω => by ring
    have hYD_sem : IsSemimartingale 𝓕 P (fun t ω => Y t ω + D t ω) :=
      (isSemimartingale_of_isOptionalCovariation hQ_YD).1
    exact (exists_isOptionalCovariation_and_unique h𝓕 hYD_sem hYD_sem).2.1 Q _ hQ_YD h3'
  -- `CY` is continuous
  have hCY_cont : ∀ᵐ ω ∂P, Continuous fun t => CY t ω := by
    have hCYcad := ((exists_isOptionalCovariation_and_unique h𝓕 hYsem hYsem).2.2 CY hCY).2.1
    have hCYjump := ae_pathJump_optionalCovariation h𝓕 hCY
    have hYcont := hY.isContinuousLocalMartingale.continuous
    filter_upwards [hCYcad, hCYjump, hYcont] with ω hcad hjump hcont
    refine continuous_of_isCadlag_of_pathJump_eq_zero hcad ?_
    intro s
    rw [hjump s]
    have hYj : pathJump (fun r => Y r ω) s = 0 :=
      Kallenberg.Internal.Feller.pathJump_eq_zero_of_continuousAt hcont.continuousAt
    rw [hYj, mul_zero]
  -- `CD` is indistinguishable from its jump part
  have hCD_indis : Indistinguishable P CD (finiteVariationJumpPart CD) :=
    indistinguishable_finiteVariationJumpPart_of_isPurelyDiscontinuousSemimartingale h𝓕 hD_pd hCD
  have hCD_cad : ∀ᵐ ω ∂P, IsCadlag fun t => CD t ω :=
    ((exists_isOptionalCovariation_and_unique h𝓕 hDsem hDsem).2.2 CD hCD).2.1
  -- `Q` and `CD` have the same jumps
  have hQ_pathJump : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      pathJump (fun r => Q r ω) s = pathJump (fun r => CD r ω) s := by
    filter_upwards [hQ_eq, hCY_cont, hCD_cad] with ω hQω hCYω hCDcad
    have hQfun : (fun r => Q r ω) = fun r => CY r ω + CD r ω := funext hQω
    have hCYcad : IsCadlag fun r => CY r ω := hCYω.isCadlag
    intro s
    rw [hQfun, pathJump_add_of_isCadlag hCYcad hCDcad]
    have hCYjump : pathJump (fun r => CY r ω) s = 0 :=
      Kallenberg.Internal.Feller.pathJump_eq_zero_of_continuousAt hCYω.continuousAt
    rw [hCYjump, zero_add]
  have hQjump_indis : Indistinguishable P (finiteVariationJumpPart Q) CD := by
    filter_upwards [hQ_pathJump, hCD_indis] with ω hpath hCDω
    intro t
    rw [hCDω t]
    simp only [finiteVariationJumpPart]
    exact tsum_congr fun s => by rw [hpath (s : ℝ≥0)]
  have hQcont_indis : Indistinguishable P (finiteVariationContinuousPart Q) CY := by
    filter_upwards [hQ_eq, hQ_pathJump, hCD_indis] with ω hQω hpath hCDω
    intro t
    simp only [finiteVariationContinuousPart]
    rw [hQω t]
    have hts : (∑' s : Set.Iic t, pathJump (fun r => Q r ω) (s : ℝ≥0)) =
        ∑' s : Set.Iic t, pathJump (fun r => CD r ω) (s : ℝ≥0) :=
      tsum_congr fun s => hpath (s : ℝ≥0)
    rw [hts]
    have hCDt := hCDω t
    simp only [finiteVariationJumpPart] at hCDt
    rw [hCDt]
    ring
  constructor
  · exact IsOptionalCovariation.congr h𝓕 hCY (.refl P Y) (.refl P Y) hQcont_indis.symm
  · exact IsOptionalCovariation.congr h𝓕 hCD (.refl P D) (.refl P D) hQjump_indis.symm

end Kallenberg.Internal.Semimartingales
