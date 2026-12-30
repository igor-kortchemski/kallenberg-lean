/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GeneratorDuality
public import Kallenberg.Internal.MalliavinCalculus.AdjointTests
public import Kallenberg.Internal.MalliavinCalculus.ExponentTransfer
import all Kallenberg.Internal.MalliavinCalculus.ExponentTransfer -- private monotonicity of the derivative graph in the exponent
public import Kallenberg.Internal.MalliavinCalculus.HilbertCompletion
import all Kallenberg.Internal.MalliavinCalculus.HilbertCompletion -- private transport of smooth cylinders to the completion
public import Kallenberg.Internal.MalliavinCalculus.NumberOperator
public import Kallenberg.Internal.MalliavinCalculus.RankCovariance
import all Kallenberg.Internal.MalliavinCalculus.RankCovariance -- private integrability of elementary divergences
public import Kallenberg.Internal.MalliavinCalculus.SmoothDivergence
import Kallenberg.Internal.WienerChaos.ProcessVersions
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Auxiliary results: Divergence bound for the recursive graph

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GeneratorCalculus`.

The covariance of the divergences of two finite sums of smooth cylinders times fixed vectors is the
sum of the covariance of the two sums and of a trace term. Hence the `L²` norm of such a divergence
is at most the sum of the `L²` norms of the variable and of its derivative. So the divergence
extends to the closure of the smooth graph, which contains the derivative of every variable with two
Malliavin derivatives. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

namespace SecondDomain

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Covariances of divergences of finite sums -/

/-- The covariance of the divergences of two finite sums of smooth scalar cylinders times fixed
vectors: the trace term is the inner product of the first derivative with the flipped second one. -/
theorem covariance [IsProbabilityMeasure P] [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → Ω → ℝ} {U : ι → Ω → H}
    {g : κ → Ω → ℝ} {V : κ → Ω → H} (hf : ∀ i, IsSmoothCylinderDerivative ζ (f i) (U i))
    (hg : ∀ j, IsSmoothCylinderDerivative ζ (g j) (V j)) (h : ι → H) (k : κ → H) :
    ∫ ω, (∑ i, (f i ω * ζ (h i) ω - inner ℝ (U i ω) (h i))) *
        (∑ j, (g j ω * ζ (k j) ω - inner ℝ (V j ω) (k j))) ∂P =
      (∫ ω, inner ℝ (∑ i, f i ω • h i) (∑ j, g j ω • k j) ∂P) +
        ∫ ω, inner ℝ (∑ i, U i ω ⊗ₜ[ℝ] h i) (TensorProduct.comm ℝ H H (∑ j, V j ω ⊗ₜ[ℝ] k j)) ∂P := by
  have hi1 (i : ι) (j : κ) : Integrable (fun ω ↦ (f i ω * ζ (h i) ω - inner ℝ (U i ω) (h i)) *
      (g j ω * ζ (k j) ω - inner ℝ (V j ω) (k j))) P :=
    (RankCovariance.memLp_divergence hζ (hf i) (h i)).integrable_mul (RankCovariance.memLp_divergence hζ (hg j) (k j))
  have hi2 (i : ι) (j : κ) : Integrable (fun ω ↦ inner ℝ (h i) (k j) * (f i ω * g j ω)) P :=
    ((RankCovariance.memLp_smooth hζ (hf i) (p := 2) (by norm_num)).integrable_mul
      (RankCovariance.memLp_smooth hζ (hg j) (p := 2) (by norm_num))).const_mul _
  have hi3 (i : ι) (j : κ) : Integrable (fun ω ↦ inner ℝ (U i ω) (k j) * inner ℝ (V j ω) (h i)) P :=
    (RankCovariance.memLp_inner hζ (hf i) (k j)).integrable_mul (RankCovariance.memLp_inner hζ (hg j) (h i))
  have e2 (ω : Ω) : inner ℝ (∑ i, f i ω • h i) (∑ j, g j ω • k j) =
      ∑ i, ∑ j, inner ℝ (h i) (k j) * (f i ω * g j ω) := by
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have e3 (ω : Ω) : inner ℝ (∑ i, U i ω ⊗ₜ[ℝ] h i) (TensorProduct.comm ℝ H H (∑ j, V j ω ⊗ₜ[ℝ] k j)) =
      ∑ i, ∑ j, inner ℝ (U i ω) (k j) * inner ℝ (V j ω) (h i) := by
    simp only [map_sum, TensorProduct.comm_tmul, sum_inner, inner_sum, TensorProduct.inner_tmul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (h i) (V j ω)]
  simp only [e2, e3, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi1 i j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi2 i j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi3 i j, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hi1 i j, integral_finsetSum _ fun j _ ↦ hi2 i j,
    integral_finsetSum _ fun j _ ↦ hi3 i j, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RankCovariance.mixed hζ hζm (hf i) (hg j) (h i) (k j), integral_const_mul]

private lemma norm_toLp_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Ω → E} (hX : MemLp X 2 P) :
    ‖hX.toLp X‖ ^ 2 = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX.coeFn_toLp] with ω hω
  rw [hω, real_inner_self_eq_norm_sq]

private lemma memLp_sum [IsProbabilityMeasure P] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {ι : Type*} [Fintype ι]
    {f : ι → Ω → ℝ} {U : ι → Ω → H} (hf : ∀ i, IsSmoothCylinderDerivative ζ (f i) (U i)) (h : ι → H) :
    MemLp (fun ω ↦ ∑ i, f i ω • h i) 2 P :=
  memLp_finsetSum _ fun i _ ↦ (ContinuousLinearMap.toSpanSingleton ℝ (h i)).comp_memLp'
    (RankCovariance.memLp_smooth hζ (hf i) (p := 2) (by norm_num))

private lemma memLp_tensor [IsProbabilityMeasure P] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) {ι : Type*} [Fintype ι]
    {f : ι → Ω → ℝ} {U : ι → Ω → H} (hf : ∀ i, IsSmoothCylinderDerivative ζ (f i) (U i)) (h : ι → H) :
    MemLp (fun ω ↦ ∑ i, U i ω ⊗ₜ[ℝ] h i) 2 P := by
  refine memLp_finsetSum _ fun i _ ↦ ?_
  let A : H →L[ℝ] H ⊗[ℝ] H := ((TensorProduct.mk ℝ H H).flip (h i)).mkContinuous ‖h i‖ fun x ↦ by
    change ‖x ⊗ₜ[ℝ] h i‖ ≤ _
    rw [TensorProduct.norm_tmul, mul_comm]
  exact A.comp_memLp' (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ
    (p := 2) (by norm_num) (hf i)).2.1.1

/-- The `L²` norm of the divergence of a finite sum of smooth scalar cylinders times fixed vectors
is at most the sum of the `L²` norms of the sum and of its derivative. -/
theorem eLpNorm_divergence_le [IsProbabilityMeasure P] [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ} {U : ι → Ω → H}
    (hf : ∀ i, IsSmoothCylinderDerivative ζ (f i) (U i)) (h : ι → H) :
    eLpNorm (fun ω ↦ ∑ i, (f i ω * ζ (h i) ω - inner ℝ (U i ω) (h i))) 2 P ≤
      eLpNorm (fun ω ↦ ∑ i, f i ω • h i) 2 P + eLpNorm (fun ω ↦ ∑ i, U i ω ⊗ₜ[ℝ] h i) 2 P := by
  have hD : MemLp (fun ω ↦ ∑ i, (f i ω * ζ (h i) ω - inner ℝ (U i ω) (h i))) 2 P :=
    memLp_finsetSum _ fun i _ ↦ RankCovariance.memLp_divergence hζ (hf i) (h i)
  have hY : MemLp (fun ω ↦ ∑ i, f i ω • h i) 2 P := memLp_sum hζ hf h
  have hT : MemLp (fun ω ↦ ∑ i, U i ω ⊗ₜ[ℝ] h i) 2 P := memLp_tensor hζ hf h
  have hcov := covariance hζ hζm hf hf h h
  have hle : ∫ ω, inner ℝ (∑ i, U i ω ⊗ₜ[ℝ] h i) (TensorProduct.comm ℝ H H (∑ i, U i ω ⊗ₜ[ℝ] h i)) ∂P ≤
      ∫ ω, ‖∑ i, U i ω ⊗ₜ[ℝ] h i‖ ^ 2 ∂P := by
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le
      ((memLp_two_iff_integrable_sq_norm hT.aestronglyMeasurable).1 hT) (.of_forall fun ω ↦ ?_))
    refine (norm_inner_le_norm _ _).trans_eq ?_
    rw [TensorProduct.norm_comm, sq]
  have hsq : ‖hD.toLp _‖ ^ 2 ≤ ‖hY.toLp _‖ ^ 2 + ‖hT.toLp _‖ ^ 2 := by
    rw [norm_toLp_sq, norm_toLp_sq, norm_toLp_sq]
    simp only [real_inner_self_eq_norm_sq, ← sq] at hcov
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hcov]
    gcongr
  have hreal : ‖hD.toLp _‖ ≤ ‖hY.toLp _‖ + ‖hT.toLp _‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [norm_nonneg (hY.toLp _), norm_nonneg (hT.toLp _)]
  rw [← Lp.enorm_toLp hD, ← Lp.enorm_toLp hY, ← Lp.enorm_toLp hT, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma neg {ζ : H → Ω → ℝ} {x : Ω → ℝ} {U : Ω → H} (h : IsSmoothCylinderDerivative ζ x U) :
    IsSmoothCylinderDerivative ζ (fun ω ↦ -x ω) (fun ω ↦ -U ω) := by
  obtain ⟨n, a, f, hf, ⟨C, hC⟩, rfl, rfl⟩ := h
  have hp (i : Fin n) (y : Fin n → ℝ) : partialDeriv i (fun y ↦ -f y) y = -partialDeriv i f y := by
    simp only [partialDeriv, fderiv_fun_neg, _root_.neg_apply]
  refine ⟨n, a, fun y ↦ -f y, hf.neg, ⟨C, fun i y ↦ by rw [hp, norm_neg]; exact hC i y⟩, rfl, ?_⟩
  simp only [hp, neg_smul, Finset.sum_neg_distrib]

/-- The `L²` distance of the divergences of two finite sums of smooth scalar cylinders times fixed
vectors is at most the sum of the `L²` distances of the sums and of their derivatives. -/
theorem eLpNorm_divergence_sub_le [IsProbabilityMeasure P] [CompleteSpace H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ι → Ω → ℝ} {U : ι → Ω → H}
    {g : κ → Ω → ℝ} {V : κ → Ω → H} (hf : ∀ i, IsSmoothCylinderDerivative ζ (f i) (U i))
    (hg : ∀ j, IsSmoothCylinderDerivative ζ (g j) (V j)) (h : ι → H) (k : κ → H) :
    eLpNorm (fun ω ↦ (∑ i, (f i ω * ζ (h i) ω - inner ℝ (U i ω) (h i))) -
        ∑ j, (g j ω * ζ (k j) ω - inner ℝ (V j ω) (k j))) 2 P ≤
      eLpNorm (fun ω ↦ (∑ i, f i ω • h i) - ∑ j, g j ω • k j) 2 P +
        eLpNorm (fun ω ↦ (∑ i, U i ω ⊗ₜ[ℝ] h i) - ∑ j, V j ω ⊗ₜ[ℝ] k j) 2 P := by
  have hs : ∀ s : ι ⊕ κ, IsSmoothCylinderDerivative ζ (Sum.elim f (fun j ω ↦ -g j ω) s)
      (Sum.elim U (fun j ω ↦ -V j ω) s) := by
    rintro (i | j)
    · exact hf i
    · exact neg (hg j)
  have hmain := eLpNorm_divergence_le hζ hζm hs (Sum.elim h k)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_smul, TensorProduct.neg_tmul, Finset.sum_neg_distrib,
    neg_mul, inner_neg_left, ← sub_eq_add_neg] at hmain
  convert hmain using 3 with ω
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Limits of divergences -/

/-- The divergence is closed: if the elements `Y n` converge in `L²` and their divergences form a
Cauchy sequence in `L²`, then the limit has a divergence. -/
theorem exists_hasDivergence_of_tendsto {ζ : H → Ω → ℝ} {Y : ℕ → Ω → H} {δ : ℕ → Ω → ℝ} {X : Ω → H}
    (hδ : ∀ n, HasDivergence ζ P (Y n) (δ n)) (hX : MemGaussianLp ζ X 2 P)
    (hY : Tendsto (fun n ↦ eLpNorm (Y n - X) 2 P) atTop (𝓝 0)) {b : ℕ → ℝ≥0∞} (hb : Tendsto b atTop (𝓝 0))
    (hc : ∀ n l, eLpNorm (δ n - δ l) 2 P ≤ b n + b l) : ∃ γ : Ω → ℝ, HasDivergence ζ P X γ := by
  let D : ℕ → Lp ℝ 2 P := fun n ↦ (hδ n).2.1.1.toLp (δ n)
  have hD : CauchySeq D := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    have h0 : Tendsto (fun q : ℕ × ℕ ↦ b q.1 + b q.2) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using (hb.comp tendsto_fst).add (hb.comp tendsto_snd)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le) fun q ↦ ?_
    exact (eLpNorm_congr_ae ((hδ q.1).2.1.1.coeFn_toLp.sub (hδ q.2).2.1.1.coeFn_toLp)).trans_le (hc q.1 q.2)
  obtain ⟨γ, hγ⟩ := cauchySeq_tendsto_of_complete hD
  have hγm : γ ∈ GaussianLp ζ ℝ 2 P :=
    (Kallenberg.Internal.WienerChaos.ProcessVersions.closed (processMeasurableSpace ζ) P).mem_of_tendsto hγ
      (.of_forall fun n ↦ (Kallenberg.Internal.WienerChaos.memGaussianLp_iff_toLp_mem (hδ n).2.1.1).1 (hδ n).2.1)
  have hγ' : Tendsto (fun n ↦ eLpNorm (δ n - (γ : Ω → ℝ)) 2 P) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' D γ).1 hγ).congr fun n ↦ eLpNorm_congr_ae ?_
    exact (hδ n).2.1.1.coeFn_toLp.sub (ae_eq_refl _)
  refine ⟨γ, hX, ⟨Lp.memLp γ, mem_lpMeas_iff_aestronglyMeasurable.1 hγm⟩, fun η V hV ↦ ?_⟩
  have h1 := AdjointTests.pairLimit (fun n ↦ (hδ n).1.1) hX.1 hV.2.1.1 hY
  have h2 := AdjointTests.pairLimit (fun n ↦ (hδ n).2.1.1) (Lp.memLp γ) hV.1.1 hγ'
  have h3 (n : ℕ) : ∫ ω, inner ℝ (Y n ω) (V ω) ∂P = ∫ ω, inner ℝ (δ n ω) (η ω) ∂P := by
    simp only [real_inner_comm (V _), Real.inner_apply]
    simpa only [mul_comm] using (hδ n).2.2 η V hV
  have h4 := tendsto_nhds_unique (h1.congr h3) h2
  simp only [real_inner_comm (V _), Real.inner_apply] at h4
  simpa only [mul_comm] using h4

/-! ### The domain of the generator -/

/-- For `p ≥ 2`, a variable with two Malliavin derivatives in `L^p` is in the domain of the
Ornstein--Uhlenbeck generator. -/
theorem exists_generator {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {p : ℝ≥0∞} (hp : 2 ≤ p) {ξ : Ω → ℝ} {U : Ω → H} {W : Ω → UniformSpace.Completion (H ⊗[ℝ] H)}
    (hξ : HasSecondMalliavinDerivative ζ P p ξ U W) :
    ∃ η : Ω → ℝ, HasOrnsteinUhlenbeckGenerator hζ ξ η := by
  have hP : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, hz, hZm, hZ, hgen, hder⟩ := HilbertCompletion.extend hζ
  obtain ⟨h1, -, -, Ys, Ws, hs, hYs, hWs⟩ := hξ
  have hU := hder 2 _ _ (hasMalliavinDerivative_mono hp h1)
  have hYs2 : Tendsto (fun n ↦ eLpNorm (Ys n - U) 2 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hYs (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hp
  have hWs2 : Tendsto (fun n ↦ eLpNorm (Ws n - W) 2 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWs (fun _ ↦ zero_le)
      fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hp
  choose N f V k hf hY hW using hs
  choose f' V' hf' hff hVV using fun n i ↦ exists_smoothCylinderDerivative_extension (P := P) hZ (hf n i)
  -- the embedded representations
  let ι : H →ₗᵢ[ℝ] UniformSpace.Completion H := UniformSpace.Completion.toComplₗᵢ
  have hYe (n : ℕ) : ∀ᵐ ω ∂P, ∑ i, f' n i ω • ι (k n i) = ι (Ys n ω) := by
    filter_upwards [ae_all_iff.2 (hff n)] with ω hω
    simp only [hω, hY n, map_sum, map_smul]
  have hWe (n : ℕ) : ∀ᵐ ω ∂P, ∑ i, V' n i ω ⊗ₜ[ℝ] ι (k n i) =
      TensorProduct.mapIsometry ι ι (∑ i, V n i ω ⊗ₜ[ℝ] k n i) := by
    filter_upwards [ae_all_iff.2 (hVV n)] with ω hω
    simp only [hω, map_sum]
    rfl
  have hWc (n : ℕ) (ω : Ω) : Ws n ω = UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (∑ i, V n i ω ⊗ₜ[ℝ] k n i) := by
    rw [hW n, map_sum]
    rfl
  -- the divergences form a Cauchy sequence
  have hb : Tendsto (fun n ↦ eLpNorm (Ys n - U) 2 P + eLpNorm (Ws n - W) 2 P) atTop (𝓝 0) := by
    simpa using hYs2.add hWs2
  have htri {E : Type v} [NormedAddCommGroup E] (A B C : Ω → E) :
      eLpNorm (fun ω ↦ A ω - B ω) 2 P ≤ eLpNorm (A - C) 2 P + eLpNorm (B - C) 2 P := by
    have h := eLpNorm_sub_le (f := A - C) (g := B - C) (μ := P) (p := 2) one_le_two
    rwa [sub_sub_sub_cancel_right] at h
  obtain ⟨γ, hγ⟩ := exists_hasDivergence_of_tendsto (P := P)
    (fun n ↦ SmoothDivergence.sum hz hZm (fun i ↦ ι (k n i)) (hf' n)) hU.2.1 (by
      refine hYs2.congr fun n ↦ (eLpNorm_coe_completion 2 _).symm.trans (eLpNorm_congr_ae ?_)
      filter_upwards [hYe n] with ω hω
      rw [Pi.sub_apply, Pi.sub_apply, hω, UniformSpace.Completion.coe_sub]
      rfl) hb (fun n l ↦ by
      refine (eLpNorm_divergence_sub_le hz hZm (hf' n) (hf' l) (fun i ↦ ι (k n i)) fun i ↦ ι (k l i)).trans ?_
      refine (add_le_add
        ((eLpNorm_mono_ae (p := 2) (g := fun ω ↦ Ys n ω - Ys l ω)
          ((memLp_sum hz (hf' n) _).sub (memLp_sum hz (hf' l) _)).aestronglyMeasurable ?_).trans (htri _ _ U))
        ((eLpNorm_mono_ae (p := 2) (g := fun ω ↦ Ws n ω - Ws l ω)
          ((memLp_tensor hz (hf' n) _).sub (memLp_tensor hz (hf' l) _)).aestronglyMeasurable ?_).trans
            (htri _ _ W))).trans_eq
          (add_add_add_comm _ _ _ _)
      · filter_upwards [hYe n, hYe l] with ω hn hl
        show ‖(∑ i, f' n i ω • ι (k n i)) - ∑ i, f' l i ω • ι (k l i)‖ ≤ ‖Ys n ω - Ys l ω‖
        rw [hn, hl, ← map_sub, ι.norm_map]
      · filter_upwards [hWe n, hWe l] with ω hn hl
        show ‖(∑ i, V' n i ω ⊗ₜ[ℝ] ι (k n i)) - ∑ i, V' l i ω ⊗ₜ[ℝ] ι (k l i)‖ ≤
          ‖Ws n ω - Ws l ω‖
        rw [hn, hl, hWc, hWc, ← map_sub, ← map_sub, LinearIsometry.norm_map, LinearIsometry.norm_map])
  refine ⟨fun ω ↦ -γ ω, (hgen ξ _).2 ((hasOrnsteinUhlenbeckGenerator_iff_hasDivergence_neg hz).2 ⟨_, hU, ?_⟩)⟩
  simpa only [neg_neg] using hγ

end SecondDomain

/-- Around [kallenberg2021], Corollary 21.27: for `p ≥ 2`, a variable with two Malliavin derivatives
in `L^p` is in the domain of `L`. So the terms `L ξ_i` of the corollary exist. -/
theorem exists_hasOrnsteinUhlenbeckGenerator_of_hasSecondMalliavinDerivative {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P)
    {p : ℝ≥0∞} (hp : 2 ≤ p) {ξ : Ω → ℝ} {U : Ω → H} {W : Ω → UniformSpace.Completion (H ⊗[ℝ] H)}
    (hξ : HasSecondMalliavinDerivative ζ P p ξ U W) :
    ∃ η : Ω → ℝ, HasOrnsteinUhlenbeckGenerator hζ ξ η :=
  SecondDomain.exists_generator hζ hp hξ

end

end Kallenberg.Internal.MalliavinCalculus
