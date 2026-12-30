/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Kallenberg.StochasticGeometry.ConnectionCalculus
import Mathlib.Algebra.Order.Chebyshev
import Kallenberg.Internal.StochasticGeometry.AtlasSeries
public import Kallenberg.Internal.StochasticGeometry.PrimitiveTests

/-! # Auxiliary results: Positivity against all nonnegative forms

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section MatrixPerturbation

/-- If a matrix has nonnegative quadratic form, then a real matrix obtained by perturbing its
diagonal upwards and then moving each entry by at most `δ`, with `n δ ≤ ε`, still has nonnegative
quadratic form. -/
private lemma psd_of_approx_add_smul_one {n : ℕ} {A Q : Fin n → Fin n → ℝ} {ε δ : ℝ}
    (hA : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, A i j * (v i * v j))
    (hδ : 0 ≤ δ)
    (hclose : ∀ i j, |Q i j - (A i j + ε * (if i = j then (1 : ℝ) else 0))| ≤ δ)
    (hδbound : (n : ℝ) * δ ≤ ε) :
    ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, Q i j * (v i * v j) := by
  intro v
  let R : Fin n → Fin n → ℝ := fun i j ↦ Q i j - (A i j + ε * (if i = j then (1 : ℝ) else 0))
  let s2 : ℝ := ∑ i, v i * v i
  have hs2 : 0 ≤ s2 := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hsumR : -(δ * (n : ℝ) * s2) ≤ ∑ i, ∑ j, R i j * (v i * v j) := by
    have h1 : -(∑ i, ∑ j, |R i j * (v i * v j)|) ≤ ∑ i, ∑ j, R i j * (v i * v j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ ↦ neg_abs_le _
    have h2 : (∑ i, ∑ j, |R i j * (v i * v j)|) ≤
        δ * (∑ i, ∑ j, |v i| * |v j|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hR : |R i j| ≤ δ := hclose i j
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hR (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h3 : (∑ i, ∑ j, |v i| * |v j|) = (∑ i, |v i|) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    have h4 : (∑ i, |v i|) ^ 2 ≤ (n : ℝ) * s2 := by
      calc (∑ i, |v i|) ^ 2 = (∑ i ∈ Finset.univ, |v i|) ^ 2 := by simp
        _ ≤ (Finset.univ.card : ℝ) * ∑ i ∈ Finset.univ, |v i| ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ = (n : ℝ) * s2 := by simp [s2, sq]
    have h5 : δ * (∑ i, ∑ j, |v i| * |v j|) ≤ δ * ((n : ℝ) * s2) := by
      rw [h3]
      exact mul_le_mul_of_nonneg_left h4 hδ
    calc -(δ * (n : ℝ) * s2) = -(δ * ((n : ℝ) * s2)) := by ring
      _ ≤ -(∑ i, ∑ j, |R i j * (v i * v j)|) := neg_le_neg (h2.trans h5)
      _ ≤ ∑ i, ∑ j, R i j * (v i * v j) := h1
  have hdiag : (∑ i, ∑ j, ε * (if i = j then (1 : ℝ) else 0) * (v i * v j)) = ε * s2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ j, ε * (if i = j then (1 : ℝ) else 0) * (v i * v j) =
        if i = j then ε * (v i * v i) else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq]
  have hdecomp : (∑ i, ∑ j, Q i j * (v i * v j)) =
      (∑ i, ∑ j, A i j * (v i * v j)) + ε * s2 +
        ∑ i, ∑ j, R i j * (v i * v j) := by
    have hQeq : ∀ i j, Q i j = A i j + ε * (if i = j then (1 : ℝ) else 0) + R i j := by
      intro i j
      dsimp only [R]
      ring
    simp_rw [hQeq]
    have hsplit : ∀ i j,
        (A i j + ε * (if i = j then (1 : ℝ) else 0) + R i j) * (v i * v j) =
          A i j * (v i * v j) + ε * (if i = j then (1 : ℝ) else 0) * (v i * v j) +
            R i j * (v i * v j) := by
      intro i j
      ring
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib]
    rw [hdiag]
  rw [hdecomp]
  have hA0 : 0 ≤ ∑ i, ∑ j, A i j * (v i * v j) := hA v
  have hrest : 0 ≤ ε * s2 - δ * (n : ℝ) * s2 := by
    calc (0 : ℝ) = (ε - (n : ℝ) * δ) * 0 := by ring
      _ ≤ (ε - (n : ℝ) * δ) * s2 :=
          mul_le_mul_of_nonneg_left hs2 (sub_nonneg.mpr hδbound)
      _ = ε * s2 - δ * (n : ℝ) * s2 := by ring
  linarith

/-- A real matrix with nonnegative quadratic form is a limit of rational matrices with nonnegative
quadratic form. -/
private lemma exists_rat_psd_approx {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, A i j * (v i * v j)) :
    ∃ Q : ℕ → Fin n → Fin n → ℚ,
      (∀ m (v : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, (Q m i j : ℝ) * (v i * v j)) ∧
      Tendsto (fun m => (fun i j => (Q m i j : ℝ))) atTop (𝓝 A) := by
  let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hεpos (m : ℕ) : 0 < ε m := by positivity
  have hQexists (m : ℕ) (i j : Fin n) :
      ∃ q : ℚ, |(q : ℝ) - (A i j + ε m * (if i = j then (1 : ℝ) else 0))| <
        ε m / ((n : ℝ) + 1) := by
    have hδpos : 0 < ε m / ((n : ℝ) + 1) := div_pos (hεpos m) (by positivity)
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt
      (A i j + ε m * (if i = j then (1 : ℝ) else 0)) hδpos
    refine ⟨q, ?_⟩
    simpa [Real.dist_eq, abs_sub_comm] using hq
  let Q : ℕ → Fin n → Fin n → ℚ := fun m i j ↦ Classical.choose (hQexists m i j)
  have hQclose (m : ℕ) (i j : Fin n) :
      |(Q m i j : ℝ) - (A i j + ε m * (if i = j then (1 : ℝ) else 0))| <
        ε m / ((n : ℝ) + 1) :=
    Classical.choose_spec (hQexists m i j)
  refine ⟨Q, ?_, ?_⟩
  · intro m v
    refine psd_of_approx_add_smul_one (A := A) (Q := fun i j ↦ (Q m i j : ℝ))
      (ε := ε m) (δ := ε m / ((n : ℝ) + 1)) hA ?_ ?_ ?_ v
    · positivity
    · intro i j
      exact (hQclose m i j).le
    · have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hfrac : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hden]
        linarith
      calc (n : ℝ) * (ε m / ((n : ℝ) + 1)) = ((n : ℝ) / ((n : ℝ) + 1)) * ε m := by ring
        _ ≤ 1 * ε m := mul_le_mul_of_nonneg_right hfrac (le_of_lt (hεpos m))
        _ = ε m := one_mul _
  · rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    have hbound (m : ℕ) : |(Q m i j : ℝ) - A i j| ≤ 2 * ε m := by
      have h1 := (hQclose m i j).le
      have h2 : |ε m * (if i = j then (1 : ℝ) else 0)| ≤ ε m := by
        rw [abs_mul, abs_of_pos (hεpos m)]
        have hdiag : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        nlinarith [hεpos m]
      have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h3 : ε m / ((n : ℝ) + 1) ≤ ε m := by
        rw [div_le_iff₀ hden]
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [hεpos m, hn]
      calc |(Q m i j : ℝ) - A i j|
          = |((Q m i j : ℝ) - (A i j + ε m * (if i = j then (1 : ℝ) else 0))) +
              ε m * (if i = j then (1 : ℝ) else 0)| := by ring_nf
        _ ≤ |(Q m i j : ℝ) - (A i j + ε m * (if i = j then (1 : ℝ) else 0))| +
              |ε m * (if i = j then (1 : ℝ) else 0)| := abs_add_le _ _
        _ ≤ ε m / ((n : ℝ) + 1) + ε m := add_le_add h1 h2
        _ ≤ ε m + ε m := by linarith
        _ = 2 * ε m := by ring
    have hεlim : Tendsto ε atTop (𝓝 0) := by
      simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim2 : Tendsto (fun m ↦ 2 * ε m) atTop (𝓝 0) := by
      simpa only [mul_zero] using hεlim.const_mul (2 : ℝ)
    have hlimabs : Tendsto (fun m ↦ |(Q m i j : ℝ) - A i j|) atTop (𝓝 0) :=
      squeeze_zero (fun m ↦ abs_nonneg _) hbound hlim2
    exact tendsto_iff_norm_sub_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using hlimabs)

end MatrixPerturbation

section PositiveRates

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- A smooth bilinear form that is nonnegative definite everywhere has a nonnegative local diffusion
density. -/
private lemma ae_nonneg_of_globally_nonneg (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRate I 𝓕 P X C) {b : SmoothBilinearForm I S} (hb : ∀ x (u : TangentSpace I x), 0 ≤ b x u u) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, 0 ≤ C t ω (b (X t ω)) := by
  let f : ℝ≥0 → Ω → ℝ := fun s ω ↦ C s ω (b (X s ω))
  have hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ ∫ s in Set.Ioc 0 t, f s ω ∂lebesgueNNReal := by
    simpa only [f] using Kallenberg.Internal.StochasticGeometry.IsManifoldCovariation_ae_monotone h𝓕
      (hC.isManifoldCovariation b) hb
  have hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 ↦ f s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hC.lintegral_lt_top b] with ω hω
    intro t
    refine ⟨?_, ?_⟩
    · have hmeas : Measurable fun s : ℝ≥0 ↦ f s ω :=
        ((_root_.ProbabilityTheory.IsStronglyProgressive.measurable_uncurry (hC.isStronglyProgressive b))).comp
          (measurable_id.prodMk measurable_const)
      exact hmeas.aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_enorm]
      simpa only [f] using hω t
  have hne0 : ∀ᵐ t ∂lebesgueNNReal, t ≠ 0 := by
    rw [ae_iff]
    simpa using _root_.Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
  filter_upwards [hmono, hint] with ω hmonoω hintω
  filter_upwards [PrimitiveTests.recover hintω, hne0] with t hrec_t ht0
  have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
  apply ge_of_tendsto hrec_t
  refine Eventually.of_forall fun n ↦ ?_
  unfold PrimitiveTests.back
  dsimp only
  have hlt : t - ((n : ℝ≥0) + 1)⁻¹ < t := tsub_lt_self htpos (by positivity)
  have hden : (0 : ℝ) < (t : ℝ) - ((t - ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
  exact div_nonneg (sub_nonneg.mpr (hmonoω hlt.le)) hden.le

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- Evaluation at a point commutes with a finite sum of smooth bilinear forms. -/
private lemma smoothForm_sum_apply {ι : Type*} (s : Finset ι) (F : ι → SmoothBilinearForm I S) (x : S) :
    (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
  have h := map_sum (ContMDiffSection.coeAddHom (I := I)
    (F := E →L[ℝ] E →L[ℝ] ℝ) (n := ∞)
    (V := fun y : S ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) F s
  simpa only [ContMDiffSection.coeAddHom_apply, Finset.sum_apply] using congrFun h x

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- In local coordinates, the matrix of a bilinear form has nonnegative quadratic form if the form
is nonnegative definite. -/
private lemma chart_matrix_quadratic_nonneg {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (hb : ∀ u : TangentSpace I x, 0 ≤ b u u) :
    ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, b (z.coordVector i x) (z.coordVector j x) * (v i * v j) := by
  intro v
  let u : TangentSpace I x := ∑ k, v k • z.coordVector k x
  have hdz (i : Fin n) : mvfderiv I (fun y ↦ z y i) x u = v i := by
    dsimp only [u]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    have hcoord (k : Fin n) :
        mvfderiv I (fun y ↦ z y i) x (z.coordVector k x) = if k = i then (1 : ℝ) else 0 :=
      (mvfderiv_coordVector z hx k).1 i
    simp_rw [hcoord]
    simp
  have hbu : b u u = ∑ i, ∑ j, b (z.coordVector i x) (z.coordVector j x) * (v i * v j) := by
    rw [eq_sum_apply_coordVector z hx b u u]
    simp_rw [hdz]
  rw [← hbu]
  exact hb u

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- In one chart, a bilinear form is the sum of its coordinate matrix contracted with the tensor
products of the derivatives of the chart-defined smooth functions. -/
private lemma chart_form_eq_sum {n : ℕ} {z : LocalCoordinates I S n} {x : S} (hx : x ∈ z.source)
    {F : Fin n → C^∞⟮I, S; ℝ⟯}
    (hFx : ∀ i, mvfderiv I (F i) x = mvfderiv I (fun y ↦ z y i) x)
    (E : Fin n → Fin n → SmoothBilinearForm I S)
    (hE : ∀ i j (u v : TangentSpace I x),
      E i j x u v = mvfderiv I (F i) x u * mvfderiv I (F j) x v)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    b = ∑ i, ∑ j, b (z.coordVector i x) (z.coordVector j x) • E i j x := by
  ext u v
  rw [eq_sum_apply_coordVector z hx b u v]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hE i j u v, hFx i, hFx j]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- Pairing a smooth bilinear form built from a matrix with a continuous linear functional commutes
with the finite sums and scalar multiplications. -/
private lemma clm_matrixForm_eval {n : ℕ} (E : Fin n → Fin n → SmoothBilinearForm I S)
    (M : Fin n → Fin n → ℝ) (x : S)
    (L : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) :
    L ((∑ i, ∑ j, M i j • E i j) x) = ∑ i, ∑ j, M i j * L (E i j x) := by
  rw [smoothForm_sum_apply]
  simp_rw [smoothForm_sum_apply]
  rw [map_sum]
  simp_rw [map_sum]
  simp_rw [ContMDiffSection.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- Evaluating a matrix-built smooth bilinear form at two tangent vectors distributes the matrix
multiplication. -/
private lemma matrixForm_apply_apply {n : ℕ} (E : Fin n → Fin n → SmoothBilinearForm I S)
    (M : Fin n → Fin n → ℝ) (x : S) (u v : TangentSpace I x) :
    (∑ i, ∑ j, M i j • E i j) x u v = ∑ i, ∑ j, M i j * E i j x u v := by
  rw [smoothForm_sum_apply]
  simp_rw [smoothForm_sum_apply]
  simp_rw [ContMDiffSection.coe_smul, Pi.smul_apply]
  simp only [sum_apply, smul_apply, smul_eq_mul]

/-- Check of `IsLocalDiffusionRate`: the local diffusion rate of a semimartingale is nonnegative for
almost every time and almost every sample point. -/
theorem IsLocalDiffusionRate_ae_nonneg (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    {C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hC : IsLocalDiffusionRate I 𝓕 P X C) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, ∀ b : TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ,
      (∀ u, 0 ≤ b u u) → 0 ≤ C t ω b := by
  classical
  let positiveRatesNonemptyS : Nonempty S :=
    ⟨X 0 (Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure P))⟩
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨p, z, F, hp_nonneg, hp_supp, hF_agree, hpart⟩ :=
    AtlasSeries.atlas (I := I) (S := S) (E := E) (H := H)
  have hα : ∀ (r : ℕ) (i : Fin n), ∃ α : SmoothOneForm I S, ∀ x, α x = mvfderiv I (F r i) x :=
    fun r i ↦ Kallenberg.Internal.StochasticGeometry.exists_smoothOneForm_eq_mvfderiv (F r i)
  choose α hα using hα
  have hEx : ∀ (r : ℕ) (i j : Fin n), ∃ E : SmoothBilinearForm I S,
      ∀ (x : S) (u v : TangentSpace I x),
        E x u v = mvfderiv I (F r i) x u * mvfderiv I (F r j) x v := by
    intro r i j
    obtain ⟨b, hb⟩ := Kallenberg.Internal.StochasticGeometry.exists_smoothBilinearForm_eq_tensorForm (α r i) (α r j)
    refine ⟨b, fun x u v ↦ ?_⟩
    rw [(hb x).2 u v, hα r i x, hα r j x]
  choose E hE using hEx
  let PSD : (Fin n → Fin n → ℚ) → Prop := fun Q ↦
    ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, (Q i j : ℝ) * (v i * v j)
  have hbQ_nonneg : ∀ (r : ℕ) (Q : Fin n → Fin n → ℚ), PSD Q →
      ∀ (x : S) (u : TangentSpace I x),
        0 ≤ (∑ i, ∑ j, (Q i j : ℝ) • E r i j) x u u := by
    intro r Q hQ x u
    have hval : (∑ i, ∑ j, (Q i j : ℝ) • E r i j) x u u =
        ∑ i, ∑ j, (Q i j : ℝ) * (mvfderiv I (F r i) x u * mvfderiv I (F r j) x u) := by
      rw [matrixForm_apply_apply]
      simp_rw [hE r]
    rw [hval]
    exact hQ (fun i ↦ mvfderiv I (F r i) x u)
  have htests : ∀ (r : ℕ) (Q : {Q : Fin n → Fin n → ℚ // PSD Q}),
      ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal,
        0 ≤ C t ω ((∑ i, ∑ j, (Q.1 i j : ℝ) • E r i j) (X t ω)) := by
    intro r Q
    exact ae_nonneg_of_globally_nonneg h𝓕 hC (hbQ_nonneg r Q.1 Q.2)
  have hallω : ∀ᵐ ω ∂P, ∀ p : ℕ × {Q : Fin n → Fin n → ℚ // PSD Q},
      ∀ᵐ t ∂lebesgueNNReal,
        0 ≤ C t ω ((∑ i, ∑ j, (p.2.1 i j : ℝ) • E p.1 i j) (X t ω)) :=
    ae_all_iff.2 fun p ↦ htests p.1 p.2
  have hall : ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal,
      ∀ p : ℕ × {Q : Fin n → Fin n → ℚ // PSD Q},
        0 ≤ C t ω ((∑ i, ∑ j, (p.2.1 i j : ℝ) • E p.1 i j) (X t ω)) := by
    filter_upwards [hallω] with ω hω
    exact ae_all_iff.2 hω
  filter_upwards [hall] with ω hω
  filter_upwards [hω] with t ht
  intro b hb
  let x : S := X t ω
  have hchart_exists : ∃ r : ℕ, 0 < p r x := by
    obtain ⟨N, hN⟩ := hpart ({x} : Set S) isCompact_singleton
    have hsum : (∑ r ∈ Finset.range N, p r x) = 1 := hN N le_rfl x (Set.mem_singleton x)
    by_contra hno
    have hno' : ∀ r, p r x ≤ 0 := fun r ↦ not_lt.mp (not_exists.mp hno r)
    have hzero : (∑ r ∈ Finset.range N, p r x) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      exact le_antisymm (hno' r) (hp_nonneg r x)
    linarith
  obtain ⟨r, hr_pos⟩ := hchart_exists
  have hx_ts : x ∈ tsupport (p r) := by
    apply subset_tsupport
    exact ne_of_gt hr_pos
  have hx_z : x ∈ (z r).source := (hp_supp r).2 hx_ts
  have hFx (i : Fin n) : mvfderiv I (F r i) x = mvfderiv I (fun y ↦ z r y i) x := by
    have h : (F r i : S → ℝ) =ᶠ[𝓝 x] (fun y ↦ z r y i) :=
      (hF_agree r i).filter_mono (nhds_le_nhdsSet hx_ts)
    rw [mvfderiv, mvfderiv, h.mfderiv_eq]
    ext v
    rfl
  let A : Fin n → Fin n → ℝ := fun i j ↦ b ((z r).coordVector i x) ((z r).coordVector j x)
  have hA_psd : ∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, A i j * (v i * v j) :=
    chart_matrix_quadratic_nonneg (z r) hx_z b hb
  let D : Fin n → Fin n → ℝ := fun i j ↦ C t ω (E r i j x)
  have hb_eq_sum : b = ∑ i, ∑ j, A i j • E r i j x :=
    chart_form_eq_sum hx_z hFx (E r) (fun i j u v ↦ hE r i j x u v) b
  have hb_eq : b = (∑ i, ∑ j, A i j • E r i j) x := by
    rw [hb_eq_sum]
    rw [smoothForm_sum_apply]
    simp_rw [smoothForm_sum_apply, ContMDiffSection.coe_smul, Pi.smul_apply]
  have hCb : C t ω b = ∑ i, ∑ j, A i j * D i j := by
    rw [hb_eq]
    simpa only [D] using clm_matrixForm_eval (E r) A x (C t ω)
  have hD_psd : ∀ (Q : Fin n → Fin n → ℚ), PSD Q → 0 ≤ ∑ i, ∑ j, (Q i j : ℝ) * D i j := by
    intro Q hQ
    have hnonneg := ht (r, ⟨Q, hQ⟩)
    have hrewrite : C t ω ((∑ i, ∑ j, (Q i j : ℝ) • E r i j) x) =
        ∑ i, ∑ j, (Q i j : ℝ) * D i j := by
      simpa only [D] using clm_matrixForm_eval (E r) (fun i j ↦ (Q i j : ℝ)) x (C t ω)
    rwa [hrewrite] at hnonneg
  obtain ⟨Qseq, hQseq_psd, hQseq_tendsto⟩ := exists_rat_psd_approx A hA_psd
  have hQseq_nonneg (m : ℕ) : 0 ≤ ∑ i, ∑ j, (Qseq m i j : ℝ) * D i j :=
    hD_psd (Qseq m) (hQseq_psd m)
  let Fcont : (Fin n → Fin n → ℝ) → ℝ := fun M ↦ ∑ i, ∑ j, M i j * D i j
  have hFcont : Continuous Fcont := by
    dsimp only [Fcont]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    fun_prop
  have hF_tendsto : Tendsto (fun m ↦ Fcont (fun i j ↦ (Qseq m i j : ℝ))) atTop (𝓝 (Fcont A)) :=
    (hFcont.tendsto A).comp hQseq_tendsto
  have hfinal : 0 ≤ Fcont A :=
    ge_of_tendsto hF_tendsto (Eventually.of_forall hQseq_nonneg)
  rw [hCb]
  exact hfinal

end PositiveRates

end Kallenberg.Internal.StochasticGeometry
