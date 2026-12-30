/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
import all Kallenberg.Internal.MalliavinCalculus.ProcessRealization -- private pairing helper
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
public import Kallenberg.Internal.MalliavinCalculus.SmoothCore
public import Kallenberg.Internal.MalliavinCalculus.ClosedChain
public import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
import all Kallenberg.Internal.MalliavinCalculus.SectionIsometry -- private section-limit helper
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.Prod
import Mathlib.Order.Filter.AtTopBot.Prod

/-! # Auxiliary results: Slice the completed tensor graph

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.AdaptedDerivatives`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

set_option linter.style.longFile 1800

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

/-- Finite sums of `MemGaussianLp` elements stay in `MemGaussianLp`. -/
private lemma memGaussianLp_finset_sum {Ω ι G F : Type*} {m : MeasurableSpace Ω}
    {ζ : G → Ω → ℝ} {P : Measure Ω} {s : Finset ι} [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → Ω → F} (hf : ∀ i ∈ s, MemGaussianLp ζ (f i) 2 P) :
    MemGaussianLp ζ (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  induction s using Finset.induction_on with
  | empty =>
      have hzero : (fun ω ↦ ∑ i ∈ (∅ : Finset ι), f i ω) = (0 : Ω → F) := by
        funext ω
        simp
      rw [hzero]
      exact memGaussianLp_zero ζ 2 P
  | insert a s ha ih =>
      have ha_mem := hf a (Finset.mem_insert_self a s)
      have hs_mem : ∀ i ∈ s, MemGaussianLp ζ (f i) 2 P :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum := ih hs_mem
      have hadd : MemGaussianLp ζ (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) 2 P :=
        ⟨ha_mem.1.add hsum.1, ha_mem.2.add hsum.2⟩
      convert hadd using 2
      rw [Finset.sum_insert ha]

/-- A finite linear combination of scalar derivatives is a derivative, with the corresponding linear
combination of derivatives. -/
private lemma hasMalliavinDerivative_finset_linear {Ω H ι : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hz : IsIsonormal ζ P) (hm : ∀ h, Measurable (ζ h))
    {s : Finset ι} [DecidableEq ι] (c : ι → ℝ) (ξ : ι → Ω → ℝ) (U : ι → Ω → H)
    (h : ∀ i ∈ s, HasMalliavinDerivative ζ P 2 (ξ i) (U i)) :
    HasMalliavinDerivative ζ P 2 (fun ω ↦ ∑ i ∈ s, c i * ξ i ω)
      (fun ω ↦ ∑ i ∈ s, c i • U i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hzero := (ClosedChain.linear (p := 2) hz hm (by norm_num) (by norm_num)).1
      have h1 : (fun ω ↦ ∑ i ∈ (∅ : Finset ι), c i * ξ i ω) = (0 : Ω → ℝ) := by
        funext ω; simp
      have h2 : (fun ω ↦ ∑ i ∈ (∅ : Finset ι), c i • U i ω) = (0 : Ω → H) := by
        funext ω; simp
      rw [h1, h2]
      exact hzero
  | insert a s ha ih =>
      have ha_h : HasMalliavinDerivative ζ P 2 (ξ a) (U a) :=
        h a (Finset.mem_insert_self a s)
      have hs_h : ∀ i ∈ s, HasMalliavinDerivative ζ P 2 (ξ i) (U i) :=
        fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
      have hsum := ih hs_h
      have hlin := (ClosedChain.linear (p := 2) hz hm (by norm_num) (by norm_num)).2
        (c a) 1 (ξ a) (fun ω ↦ ∑ i ∈ s, c i * ξ i ω) (U a)
        (fun ω ↦ ∑ i ∈ s, c i • U i ω) ha_h hsum
      convert hlin using 2
      · rw [Finset.sum_insert ha, one_mul]
      · rw [Finset.sum_insert ha, one_smul]

/-- The sum of the images of a finite family in a completion is the image of the sum. -/
private lemma finset_sum_coe_completion {E ι : Type*} [NormedAddCommGroup E] [DecidableEq ι]
    (s : Finset ι) (f : ι → E) :
    (∑ i ∈ s, (f i : UniformSpace.Completion E)) = ((∑ i ∈ s, f i : E) : UniformSpace.Completion E) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← UniformSpace.Completion.coe_add]

/-- The squared `L²(μ)` norm of a finite sum of scaled elements of `L²(μ)` equals the squared norm
of the corresponding finite sum of tensors in the completion of `L²(μ) ⊗ L²(μ)`. -/
private lemma lintegral_norm_finset_smul {T ι : Type*} [MeasurableSpace T] [DecidableEq ι]
    {μ : Measure T} {s : Finset ι}
    (k : ι → Lp ℝ 2 μ) (c : ι → T → ℝ) (hk : ∀ i, (k i : T → ℝ) =ᵐ[μ] c i)
    (v : ι → Lp ℝ 2 μ) :
    ∫⁻ x, ‖∑ i ∈ s, c i x • v i‖ₑ ^ (2 : ℝ) ∂μ =
      ‖∑ i ∈ s, ((v i ⊗ₜ[ℝ] k i : Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) :
        UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ))‖ₑ ^ (2 : ℝ) := by
  classical
  let V : T → Lp ℝ 2 μ := fun x ↦ ∑ i ∈ s, c i x • v i
  let Z : UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) :=
    ∑ i ∈ s, ((v i ⊗ₜ[ℝ] k i : Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) :
      UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ))
  have hc_mem (i : ι) : MemLp (c i) 2 μ :=
    MemLp.ae_eq (hk i) (Lp.memLp (k i))
  have hcij_int (i j : ι) : Integrable (fun x : T ↦ c i x * c j x) μ :=
    (hc_mem i).integrable_mul (hc_mem j)
  have hinner_expand (x : T) :
      inner ℝ (V x) (V x) =
        ∑ i ∈ s, ∑ j ∈ s, (c i x * c j x) * inner ℝ (v i) (v j) := by
    dsimp [V]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hVint_inner : Integrable (fun x : T ↦ inner ℝ (V x) (V x)) μ := by
    have hfun : (fun x : T ↦ inner ℝ (V x) (V x)) =
        fun x ↦ ∑ i ∈ s, ∑ j ∈ s, (c i x * c j x) * inner ℝ (v i) (v j) :=
      funext hinner_expand
    rw [hfun]
    refine integrable_finsetSum s (fun i _ => ?_)
    refine integrable_finsetSum s (fun j _ => ?_)
    exact (hcij_int i j).mul_const (inner ℝ (v i) (v j))
  have hVint_norm : Integrable (fun x : T ↦ ‖V x‖ ^ 2) μ := by
    convert hVint_inner using 1
    funext x
    exact (real_inner_self_eq_norm_sq (V x)).symm
  have hIntEq :
      ∫ x, inner ℝ (V x) (V x) ∂μ =
        ∑ i ∈ s, ∑ j ∈ s, inner ℝ (k i) (k j) * inner ℝ (v i) (v j) := by
    have hfun : (fun x : T ↦ inner ℝ (V x) (V x)) =
        fun x ↦ ∑ i ∈ s, ∑ j ∈ s, (c i x * c j x) * inner ℝ (v i) (v j) :=
      funext hinner_expand
    rw [hfun]
    have hInnerInt (i : ι) : Integrable
        (fun x : T ↦ ∑ j ∈ s, (c i x * c j x) * inner ℝ (v i) (v j)) μ :=
      integrable_finsetSum s (fun j _ => (hcij_int i j).mul_const (inner ℝ (v i) (v j)))
    rw [integral_finsetSum s (fun i _ => hInnerInt i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum s (fun j _ => (hcij_int i j).mul_const (inner ℝ (v i) (v j)))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_mul_const]
    have hcij_inner : ∫ x, c i x * c j x ∂μ = inner ℝ (k i) (k j) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hk i, hk j] with x hix hjx
      rw [← hix, ← hjx, Real.inner_apply]
    rw [hcij_inner]
  have hZnorm : ‖Z‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, inner ℝ (v i) (v j) * inner ℝ (k i) (k j) := by
    rw [← real_inner_self_eq_norm_sq Z]
    have hZeq : Z = ((∑ i ∈ s, (v i ⊗ₜ[ℝ] k i : Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) :
        Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) : UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ)) :=
      finset_sum_coe_completion s (fun i ↦ v i ⊗ₜ[ℝ] k i)
    rw [hZeq, UniformSpace.Completion.inner_coe]
    change inner ℝ (∑ i ∈ s, (v i ⊗ₜ[ℝ] k i : Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ))
        (∑ j ∈ s, (v j ⊗ₜ[ℝ] k j : Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ)) = _
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [TensorProduct.inner_tmul]
  have hRealEq : ∫ x, ‖V x‖ ^ 2 ∂μ = ‖Z‖ ^ 2 := by
    have hfun : (fun x : T ↦ ‖V x‖ ^ 2) = fun x ↦ inner ℝ (V x) (V x) :=
      funext fun x ↦ (real_inner_self_eq_norm_sq (V x)).symm
    rw [hfun, hIntEq, hZnorm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hL : ∫⁻ x, ‖V x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (‖Z‖ ^ 2) := by
    have hpow : ∀ x : T, ‖V x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖V x‖ ^ 2) := by
      intro x
      rw [← ofReal_norm (V x)]
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (V x)) zero_le_two]
      congr 1
      rw [Real.rpow_two]
    simp_rw [hpow]
    rw [← ofReal_integral_eq_lintegral_ofReal hVint_norm (Eventually.of_forall fun x ↦ sq_nonneg _)]
    rw [hRealEq]
  have hR : ‖Z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖Z‖ ^ 2) := by
    rw [← ofReal_norm Z]
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg Z) zero_le_two]
    congr 1
    rw [Real.rpow_two]
  rw [hL, hR]

/-- The scalar multiple of a strongly measurable function of the first variable and an almost
everywhere strongly measurable function of the second is almost everywhere strongly measurable on
the product. -/
private lemma aeStronglyMeasurable_smul_prod
    {S α F : Type*} [MeasurableSpace S] [MeasurableSpace α] [TopologicalSpace F]
    [SMul ℝ F] [ContinuousSMul ℝ F] {m m₀ : MeasurableSpace α}
    {μS : Measure S} {ν : Measure[m₀] α} {f : S → ℝ} {g : α → F}
    (hf : StronglyMeasurable f) (hg : AEStronglyMeasurable[m] g ν) :
    AEStronglyMeasurable[(inferInstance : MeasurableSpace S).prod m]
      (fun p : S × α ↦ f p.1 • g p.2) (μS.prod ν) := by
  obtain ⟨g0, hg0, hge⟩ := hg
  refine ⟨fun p : S × α ↦ f p.1 • g0 p.2, ?_, ?_⟩
  · exact (hf.comp_measurable measurable_fst).smul (hg0.comp_measurable measurable_snd)
  · have hset : {x : α | g x = g0 x} =ᵐ[ν] Set.univ := by
      rw [ae_eq_set]
      refine ⟨by simp, ?_⟩
      have hnull : ν {x : α | g x ≠ g0 x} = 0 := by
        simpa [ne_eq] using (ae_iff.mp hge)
      refine measure_mono_null ?_ hnull
      intro x hx
      exact hx.2
    have hpre : Prod.snd ⁻¹' {x : α | g x = g0 x} =ᵐ[μS.prod ν] Set.univ :=
      Measure.quasiMeasurePreserving_snd.preimage_ae_eq hset
    have hbad : (μS.prod ν) {p : S × α | ¬ g p.2 = g0 p.2} = 0 := by
      have h2 := (ae_eq_set.mp hpre).2
      convert h2 using 2
      ext p
      simp [Set.preimage]
    have hprod : ∀ᵐ p ∂(μS.prod ν), g p.2 = g0 p.2 := by
      rw [ae_iff]
      exact hbad
    filter_upwards [hprod] with p hp
    rw [hp]

/-- Finite sums of almost everywhere strongly measurable functions are almost everywhere strongly
measurable, with an explicit measurable space. -/
private lemma aestronglyMeasurable_finset_sum' {α M ι : Type*} [MeasurableSpace α]
    {m m₀ : MeasurableSpace α} {μ : Measure[m₀] α} [DecidableEq ι]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M] {s : Finset ι}
    {f : ι → α → M} (hf : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) μ) :
    AEStronglyMeasurable[m] (fun a ↦ ∑ i ∈ s, f i a) μ := by
  induction s using Finset.induction_on with
  | empty =>
      have hzero : (fun a ↦ ∑ i ∈ (∅ : Finset ι), f i a) = (0 : α → M) := by
        funext a; simp
      rw [hzero]
      exact stronglyMeasurable_zero.aestronglyMeasurable
  | insert a s ha ih =>
      have ha' := hf a (Finset.mem_insert_self a s)
      have hs' : ∀ i ∈ s, AEStronglyMeasurable[m] (f i) μ :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum := ih hs'
      have hadd : AEStronglyMeasurable[m] (fun x ↦ f a x + ∑ i ∈ s, f i x) μ := ha'.add hsum
      convert hadd using 2
      rw [Finset.sum_insert ha]

/-- The `L²(μ)`-valued finite sum associated with a finite family. -/
private noncomputable def familyV {T Ω ι : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (s : Finset ι) (μ : Measure T) (c : ι → T → ℝ) (U : ι → Ω → Lp ℝ 2 μ) :
    T × Ω → Lp ℝ 2 μ :=
  fun p ↦ ∑ i ∈ s, c i p.1 • U i p.2

/-- The completed tensor-product finite sum associated with a finite family. -/
private noncomputable def familyZ {T Ω ι : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (s : Finset ι) (μ : Measure T) (k : ι → Lp ℝ 2 μ) (U : ι → Ω → Lp ℝ 2 μ) :
    Ω → UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) :=
  fun ω ↦ ∑ i ∈ s, ((U i ω ⊗ₜ[ℝ] k i : Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) :
    UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ))

/-- Membership and norm identity for the finite-sum `L²(μ)`-valued process and its completed tensor
product. -/
private lemma familyV_memLp_eLpNorm {Ω T ι : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {s : Finset ι} [DecidableEq ι]
    {k : ι → Lp ℝ 2 μ} {c : ι → T → ℝ}
    (hc : ∀ i, StronglyMeasurable (c i)) (hk : ∀ i, (k i : T → ℝ) =ᵐ[μ] c i)
    {U : ι → Ω → Lp ℝ 2 μ} (hU : ∀ i, MemGaussianLp ζ (U i) 2 P) :
    MemLp (familyV s μ c U) 2 (μ.prod P) ∧
      AEStronglyMeasurable (familyV s μ c U) (μ.prod P) ∧
      AEStronglyMeasurable (familyZ s μ k U) P ∧
      eLpNorm (familyV s μ c U) 2 (μ.prod P) = eLpNorm (familyZ s μ k U) 2 P := by
  classical
  have hc_mem (i : ι) : MemLp (c i) 2 μ := MemLp.ae_eq (hk i) (Lp.memLp (k i))
  have hterm_asm (i : ι) : AEStronglyMeasurable (fun p : T × Ω ↦ c i p.1 • U i p.2) (μ.prod P) :=
    aeStronglyMeasurable_smul_prod (m := inferInstance) (hc i) (hU i).1.aestronglyMeasurable
  have hVfun_asm : AEStronglyMeasurable (familyV s μ c U) (μ.prod P) := by
    have h := Finset.aestronglyMeasurable_fun_sum s
      (f := fun (i : ι) (p : T × Ω) ↦ c i p.1 • U i p.2) (fun i _ ↦ hterm_asm i)
    exact h
  have hU_sq (i : ι) : Integrable (fun ω ↦ ‖U i ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hU i).1.aestronglyMeasurable).mp (hU i).1
  have hterm_int (i : ι) : Integrable (fun p : T × Ω ↦ ‖c i p.1 • U i p.2‖ ^ 2) (μ.prod P) := by
    have hprod_int : Integrable (fun p : T × Ω ↦ c i p.1 ^ 2 * ‖U i p.2‖ ^ 2) (μ.prod P) :=
      Integrable.mul_prod (hc_mem i).integrable_sq (hU_sq i)
    convert hprod_int using 1
    funext p
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hterm_mem (i : ι) : MemLp (fun p : T × Ω ↦ c i p.1 • U i p.2) 2 (μ.prod P) :=
    (memLp_two_iff_integrable_sq_norm (hterm_asm i)).mpr (hterm_int i)
  have hV_mem : MemLp (familyV s μ c U) 2 (μ.prod P) := by
    have h := memLp_finsetSum s
      (f := fun (i : ι) (p : T × Ω) ↦ c i p.1 • U i p.2) (fun i _ ↦ hterm_mem i)
    exact h
  have hZterm_asm (i : ι) :
      AEStronglyMeasurable (fun ω : Ω ↦ ((U i ω ⊗ₜ[ℝ] k i : Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) :
        UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ))) P := by
    let Tmap : Lp ℝ 2 μ →L[ℝ] UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) :=
      (UniformSpace.Completion.toComplₗᵢ : Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ →ₗᵢ[ℝ]
        UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ)).toContinuousLinearMap.comp
          ((TensorProduct.mkL ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ)).flip (k i))
    exact Tmap.continuous.comp_aestronglyMeasurable (hU i).1.aestronglyMeasurable
  have hZfun_asm : AEStronglyMeasurable (familyZ s μ k U) P := by
    have h := Finset.aestronglyMeasurable_fun_sum s
      (f := fun (i : ι) (ω : Ω) ↦ ((U i ω ⊗ₜ[ℝ] k i : Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) :
        UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ))) (fun i _ ↦ hZterm_asm i)
    exact h
  have hAEm : AEMeasurable (fun p : T × Ω ↦ ‖familyV s μ c U p‖ₑ ^ (2 : ℝ)) (μ.prod P) := by
    have h1 : AEMeasurable (fun p : T × Ω ↦ ‖familyV s μ c U p‖ₑ) (μ.prod P) :=
      hVfun_asm.enorm
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast] using
      h1.pow_const 2
  have hZAEm : AEMeasurable (fun ω : Ω ↦ ‖familyZ s μ k U ω‖ₑ ^ (2 : ℝ)) P := by
    have h1 : AEMeasurable (fun ω : Ω ↦ ‖familyZ s μ k U ω‖ₑ) P :=
      hZfun_asm.enorm
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast] using
      h1.pow_const 2
  have hVpow : eLpNorm (familyV s μ c U) 2 (μ.prod P) ^ (2 : ℝ) =
      ∫⁻ p : T × Ω, ‖familyV s μ c U p‖ₑ ^ (2 : ℝ) ∂(μ.prod P) := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hVfun_asm)
  have hZpow : eLpNorm (familyZ s μ k U) 2 P ^ (2 : ℝ) =
      ∫⁻ ω : Ω, ‖familyZ s μ k U ω‖ₑ ^ (2 : ℝ) ∂P := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hZfun_asm)
  have hpow : eLpNorm (familyV s μ c U) 2 (μ.prod P) ^ (2 : ℝ) =
      eLpNorm (familyZ s μ k U) 2 P ^ (2 : ℝ) := by
    rw [hVpow, lintegral_prod_symm (fun p : T × Ω ↦ ‖familyV s μ c U p‖ₑ ^ (2 : ℝ)) hAEm]
    have hcongr : (fun ω : Ω ↦ ∫⁻ t : T, ‖familyV s μ c U (t, ω)‖ₑ ^ (2 : ℝ) ∂μ) =
        fun ω : Ω ↦ ‖familyZ s μ k U ω‖ₑ ^ (2 : ℝ) := by
      funext ω
      simpa [familyV, familyZ] using
        (lintegral_norm_finset_smul (s := s) k c hk (fun i ↦ U i ω))
    rw [hcongr]
    exact hZpow.symm
  exact ⟨hV_mem, hVfun_asm, hZfun_asm,
    ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0) hpow⟩

/-- The curried two-time process attached to a finite family. -/
private noncomputable def familyWcur {T Ω ι : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (s : Finset ι) (c : ι → T → ℝ) (u : ι → T → Ω → ℝ) : T × (T × Ω) → ℝ :=
  fun q ↦ ∑ i ∈ s, c i q.1 * u i q.2.1 q.2.2

/-- The two-time process attached to a finite family, in the expected coordinate order. -/
private noncomputable def familyW {T Ω ι : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (s : Finset ι) (c : ι → T → ℝ) (u : ι → T → Ω → ℝ) : (T × T) × Ω → ℝ :=
  fun p ↦ ∑ i ∈ s, c i p.1.2 * u i p.1.1 p.2

/-- The measurable equivalence putting the section time first and grouping the derivative time with
the sample point. -/
private noncomputable def timeCurryEquiv (T Ω : Type*) [MeasurableSpace T] [MeasurableSpace Ω] :
    (T × T) × Ω ≃ᵐ T × (T × Ω) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm : T × T ≃ᵐ T × T) (MeasurableEquiv.refl Ω)).trans
    MeasurableEquiv.prodAssoc

private lemma measurePreserving_timeCurryEquiv {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} [SFinite μ] {P : Measure Ω} [SFinite P] :
    MeasurePreserving (timeCurryEquiv T Ω) ((μ.prod μ).prod P) (μ.prod (μ.prod P)) := by
  let e1 : (T × T) × Ω ≃ᵐ (T × T) × Ω :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm : T × T ≃ᵐ T × T) (MeasurableEquiv.refl Ω)
  have he1 : MeasurePreserving e1 ((μ.prod μ).prod P) ((μ.prod μ).prod P) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id P)
  have he2 : MeasurePreserving (MeasurableEquiv.prodAssoc : (T × T) × Ω ≃ᵐ T × (T × Ω))
      ((μ.prod μ).prod P) (μ.prod (μ.prod P)) :=
    measurePreserving_prodAssoc μ μ P
  have h : MeasurePreserving (fun p : (T × T) × Ω ↦ MeasurableEquiv.prodAssoc (e1 p))
      ((μ.prod μ).prod P) (μ.prod (μ.prod P)) := he2.comp he1
  convert h using 1
  funext p
  simp [timeCurryEquiv, e1, MeasurableEquiv.prodCongr]

/-- Almost surely, the sections in the derivative time of the curried two-time process represent the
corresponding `L²(μ)`-valued finite sums. -/
private lemma familyWcur_section_eq {Ω T ι : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {s : Finset ι} [DecidableEq ι]
    {U : ι → Ω → Lp ℝ 2 μ} {c : ι → T → ℝ}
    {u : ι → T → Ω → ℝ} (hu : ∀ i, IsLpProcessVersion ζ P (u i) (U i)) :
    ∀ᵐ ω ∂P, ∀ s0 : T,
      (fun t ↦ familyWcur s c u (s0, (t, ω))) =ᵐ[μ] ⇑(familyV s μ c U (s0, ω)) := by
  classical
  have hsec_all : ∀ᵐ ω ∂P, ∀ i ∈ s, (fun t ↦ u i t ω) =ᵐ[μ] ⇑(U i ω) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        filter_upwards [ProcessRealization.section (hu a), ih] with ω hωa hωs i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hωa
        · exact hωs i his
  filter_upwards [hsec_all] with ω hω
  intro s0
  have hterm_eq : ∀ i ∈ s, (fun t ↦ c i s0 * u i t ω) =ᵐ[μ]
      (fun t ↦ c i s0 * ⇑(U i ω) t) := by
    intro i hi
    filter_upwards [hω i hi] with t ht
    rw [ht]
  have hsum_eq : (fun t ↦ familyWcur s c u (s0, (t, ω))) =ᵐ[μ]
      (fun t ↦ ∑ i ∈ s, c i s0 * ⇑(U i ω) t) := by
    have h : (∑ i ∈ s, fun t ↦ c i s0 * u i t ω) =ᵐ[μ]
        (∑ i ∈ s, fun t ↦ c i s0 * ⇑(U i ω) t) := eventuallyEq_sum hterm_eq
    filter_upwards [h] with t ht
    simpa [familyWcur, Finset.sum_apply] using ht
  have hcoesum : ⇑(familyV s μ c U (s0, ω)) =ᵐ[μ]
      (fun t ↦ ∑ i ∈ s, c i s0 * ⇑(U i ω) t) := by
    have hsum : ⇑(familyV s μ c U (s0, ω)) =ᵐ[μ]
        (fun t ↦ ∑ i ∈ s, ⇑(c i s0 • U i ω) t) := by
      have hsum0 := Lp.coeFn_finsetSum s (fun i ↦ c i s0 • U i ω)
      filter_upwards [hsum0] with t ht
      have hfam : ⇑(familyV s μ c U (s0, ω)) =
          ⇑(∑ i ∈ s, (c i s0 • U i ω : Lp ℝ 2 μ)) := by
        simp [familyV]
      rw [hfam, ht]
      simp [Finset.sum_apply]
    have hterm : ∀ i ∈ s, (fun t ↦ ⇑(c i s0 • U i ω) t) =ᵐ[μ]
        (fun t ↦ c i s0 * ⇑(U i ω) t) := by
      intro i _
      have hsm := Lp.coeFn_smul (c i s0) (U i ω)
      filter_upwards [hsm] with t ht
      simpa [Pi.smul_apply, smul_eq_mul] using ht
    have hfin : (∑ i ∈ s, fun t ↦ ⇑(c i s0 • U i ω) t) =ᵐ[μ]
        (∑ i ∈ s, fun t ↦ c i s0 * ⇑(U i ω) t) := eventuallyEq_sum hterm
    filter_upwards [hsum, hfin] with t ht1 ht2
    rw [ht1]
    simpa [Finset.sum_apply] using ht2
  exact hsum_eq.trans hcoesum.symm

/-- For almost every sample point, every section of the curried two-time process has squared
`L²(μ)` norm equal to the squared norm of the corresponding `L²(μ)`-valued finite sum. -/
private lemma familyWcur_section_lintegral {Ω T ι : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {s : Finset ι} [DecidableEq ι]
    {U : ι → Ω → Lp ℝ 2 μ} {c : ι → T → ℝ}
    {u : ι → T → Ω → ℝ} (hu : ∀ i, IsLpProcessVersion ζ P (u i) (U i)) :
    ∀ᵐ ω ∂P, ∀ s0 : T,
      ∫⁻ t, ‖familyWcur s c u (s0, (t, ω))‖ₑ ^ (2 : ℝ) ∂μ =
        ‖familyV s μ c U (s0, ω)‖ₑ ^ (2 : ℝ) := by
  classical
  filter_upwards [familyWcur_section_eq (s := s) (U := U) (c := c) (u := u) hu] with ω hω
  intro s0
  have hsec : (fun t ↦ familyWcur s c u (s0, (t, ω))) =ᵐ[μ] ⇑(familyV s μ c U (s0, ω)) :=
    hω s0
  have hWsec_asm : AEStronglyMeasurable (fun t ↦ familyWcur s c u (s0, (t, ω))) μ :=
    (Lp.aestronglyMeasurable (familyV s μ c U (s0, ω))).congr hsec.symm
  have heLpEq : eLpNorm (fun t ↦ familyWcur s c u (s0, (t, ω))) 2 μ =
      eLpNorm (⇑(familyV s μ c U (s0, ω))) 2 μ :=
    eLpNorm_congr_ae hsec
  have hL : ∫⁻ t, ‖familyWcur s c u (s0, (t, ω))‖ₑ ^ (2 : ℝ) ∂μ =
      eLpNorm (fun t ↦ familyWcur s c u (s0, (t, ω))) 2 μ ^ (2 : ℝ) := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hWsec_asm).symm
  rw [hL, heLpEq, Lp.enorm_def]

/-- Membership and norm identity for the curried two-time process and the `L²(μ)`-valued finite sum.
-/
private lemma familyWcur_memLp_eLpNorm {Ω T ι : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {s : Finset ι} [DecidableEq ι]
    {k : ι → Lp ℝ 2 μ} {c : ι → T → ℝ}
    (hc : ∀ i, StronglyMeasurable (c i)) (hk : ∀ i, (k i : T → ℝ) =ᵐ[μ] c i)
    {U : ι → Ω → Lp ℝ 2 μ} (hU : ∀ i, MemGaussianLp ζ (U i) 2 P)
    {u : ι → T → Ω → ℝ} (hu : ∀ i, IsLpProcessVersion ζ P (u i) (U i)) :
    MemLp (familyWcur s c u) 2 (μ.prod (μ.prod P)) ∧
      AEStronglyMeasurable (familyWcur s c u) (μ.prod (μ.prod P)) ∧
      eLpNorm (familyWcur s c u) 2 (μ.prod (μ.prod P)) =
        eLpNorm (familyV s μ c U) 2 (μ.prod P) := by
  classical
  have hc_mem (i : ι) : MemLp (c i) 2 μ := MemLp.ae_eq (hk i) (Lp.memLp (k i))
  have hterm_asm (i : ι) :
      AEStronglyMeasurable (fun q : T × (T × Ω) ↦ c i q.1 * u i q.2.1 q.2.2)
        (μ.prod (μ.prod P)) := by
    have h := aeStronglyMeasurable_smul_prod (μS := μ) (m := inferInstance) (hc i)
      (hu i).1.aestronglyMeasurable
    simpa [Function.uncurry, smul_eq_mul] using h
  have hWcur_asm : AEStronglyMeasurable (familyWcur s c u) (μ.prod (μ.prod P)) := by
    have h := Finset.aestronglyMeasurable_fun_sum s
      (f := fun (i : ι) (q : T × (T × Ω)) ↦ c i q.1 * u i q.2.1 q.2.2)
      (fun i _ ↦ hterm_asm i)
    exact h
  have hterm_int (i : ι) :
      Integrable (fun q : T × (T × Ω) ↦ ‖c i q.1 * u i q.2.1 q.2.2‖ ^ 2)
        (μ.prod (μ.prod P)) := by
    have hc_sq : Integrable (fun t : T ↦ c i t ^ 2) μ := (hc_mem i).integrable_sq
    have hu_sq : Integrable (fun q : T × Ω ↦ (Function.uncurry (u i) q) ^ 2) (μ.prod P) :=
      (hu i).1.integrable_sq
    have hprod_int : Integrable
        (fun z : T × (T × Ω) ↦ c i z.1 ^ 2 * (Function.uncurry (u i) z.2) ^ 2)
        (μ.prod (μ.prod P)) :=
      Integrable.mul_prod hc_sq hu_sq
    convert hprod_int using 1
    funext q
    simp [Function.uncurry, Real.norm_eq_abs, mul_pow, sq_abs]
  have hterm_mem (i : ι) :
      MemLp (fun q : T × (T × Ω) ↦ c i q.1 * u i q.2.1 q.2.2) 2 (μ.prod (μ.prod P)) := by
    apply (memLp_two_iff_integrable_sq (hterm_asm i)).mpr
    convert hterm_int i using 1
    funext q
    rw [Real.norm_eq_abs, sq_abs]
  have hWcur_mem : MemLp (familyWcur s c u) 2 (μ.prod (μ.prod P)) := by
    have h := memLp_finsetSum s
      (f := fun (i : ι) (q : T × (T × Ω)) ↦ c i q.1 * u i q.2.1 q.2.2)
      (fun i _ ↦ hterm_mem i)
    exact h
  have hV := familyV_memLp_eLpNorm (s := s) (k := k) (c := c) (U := U) hc hk hU
  have hV_asm : AEStronglyMeasurable (familyV s μ c U) (μ.prod P) := hV.2.1
  have hVpow : eLpNorm (familyV s μ c U) 2 (μ.prod P) ^ (2 : ℝ) =
      ∫⁻ p : T × Ω, ‖familyV s μ c U p‖ₑ ^ (2 : ℝ) ∂(μ.prod P) := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hV_asm)
  have hAEmV : AEMeasurable (fun p : T × Ω ↦ ‖familyV s μ c U p‖ₑ ^ (2 : ℝ)) (μ.prod P) := by
    have h1 : AEMeasurable (fun p : T × Ω ↦ ‖familyV s μ c U p‖ₑ) (μ.prod P) := hV_asm.enorm
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast] using
      h1.pow_const 2
  have hWpow : eLpNorm (familyWcur s c u) 2 (μ.prod (μ.prod P)) ^ (2 : ℝ) =
      ∫⁻ q : T × (T × Ω), ‖familyWcur s c u q‖ₑ ^ (2 : ℝ) ∂(μ.prod (μ.prod P)) := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hWcur_asm)
  have hF_ae : AEMeasurable
      (fun q : T × (T × Ω) ↦ ‖familyWcur s c u q‖ₑ ^ (2 : ℝ)) (μ.prod (μ.prod P)) := by
    have h1 : AEMeasurable (fun q : T × (T × Ω) ↦ ‖familyWcur s c u q‖ₑ)
        (μ.prod (μ.prod P)) := hWcur_asm.enorm
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast] using
      h1.pow_const 2
  have hinner_eq : ∀ᵐ s0 ∂μ,
      ∫⁻ q2 : T × Ω, ‖familyWcur s c u (s0, q2)‖ₑ ^ (2 : ℝ) ∂(μ.prod P) =
        ∫⁻ ω, ∫⁻ t, ‖familyWcur s c u (s0, (t, ω))‖ₑ ^ (2 : ℝ) ∂μ ∂P := by
    have hslice_ae : ∀ᵐ s0 ∂μ, ∀ᵐ q2 ∂(μ.prod P),
        familyWcur s c u (s0, q2) = (hWcur_asm.mk (familyWcur s c u)) (s0, q2) :=
      Measure.ae_ae_of_ae_prod hWcur_asm.ae_eq_mk
    filter_upwards [hslice_ae] with s0 hs0
    let g0 : T × (T × Ω) → ℝ := hWcur_asm.mk (familyWcur s c u)
    have hg0_sm : StronglyMeasurable g0 := hWcur_asm.stronglyMeasurable_mk
    have hg0_slice_sm : StronglyMeasurable (fun q2 : T × Ω ↦ g0 (s0, q2)) :=
      hg0_sm.comp_measurable (measurable_prodMk_left (x := s0))
    have hAEm_g0 : AEMeasurable (fun q2 : T × Ω ↦ ‖g0 (s0, q2)‖ₑ ^ (2 : ℝ)) (μ.prod P) := by
      have h1 : AEMeasurable (fun q2 : T × Ω ↦ ‖g0 (s0, q2)‖ₑ) (μ.prod P) :=
        hg0_slice_sm.aestronglyMeasurable.enorm
      simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast] using
        h1.pow_const 2
    have hcongr : (fun q2 : T × Ω ↦ ‖familyWcur s c u (s0, q2)‖ₑ ^ (2 : ℝ)) =ᵐ[μ.prod P]
        (fun q2 : T × Ω ↦ ‖g0 (s0, q2)‖ₑ ^ (2 : ℝ)) := by
      filter_upwards [hs0] with q2 hq
      rw [hq]
    have hAEm : AEMeasurable
        (fun q2 : T × Ω ↦ ‖familyWcur s c u (s0, q2)‖ₑ ^ (2 : ℝ)) (μ.prod P) :=
      hAEm_g0.congr hcongr.symm
    exact lintegral_prod_symm
      (fun q2 : T × Ω ↦ ‖familyWcur s c u (s0, q2)‖ₑ ^ (2 : ℝ)) hAEm
  have hsec := familyWcur_section_lintegral (s := s) (U := U) (c := c) (u := u) hu
  have hstep2 : ∫⁻ s0, ∫⁻ q2 : T × Ω, ‖familyWcur s c u (s0, q2)‖ₑ ^ (2 : ℝ)
        ∂(μ.prod P) ∂μ =
      ∫⁻ s0, ∫⁻ ω, ∫⁻ t, ‖familyWcur s c u (s0, (t, ω))‖ₑ ^ (2 : ℝ) ∂μ ∂P ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hinner_eq] with s0 hs0
    exact hs0
  have hstep3 : ∫⁻ s0, ∫⁻ ω, ∫⁻ t, ‖familyWcur s c u (s0, (t, ω))‖ₑ ^ (2 : ℝ) ∂μ ∂P ∂μ =
      ∫⁻ s0, ∫⁻ ω, ‖familyV s μ c U (s0, ω)‖ₑ ^ (2 : ℝ) ∂P ∂μ := by
    apply lintegral_congr
    intro s0
    apply lintegral_congr_ae
    filter_upwards [hsec] with ω hω
    exact hω s0
  have hstep4 : ∫⁻ s0, ∫⁻ ω, ‖familyV s μ c U (s0, ω)‖ₑ ^ (2 : ℝ) ∂P ∂μ =
      eLpNorm (familyV s μ c U) 2 (μ.prod P) ^ (2 : ℝ) := by
    rw [hVpow]
    exact (lintegral_prod (fun p : T × Ω ↦ ‖familyV s μ c U p‖ₑ ^ (2 : ℝ)) hAEmV).symm
  have hpow : eLpNorm (familyWcur s c u) 2 (μ.prod (μ.prod P)) ^ (2 : ℝ) =
      eLpNorm (familyV s μ c U) 2 (μ.prod P) ^ (2 : ℝ) := by
    rw [hWpow, lintegral_prod _ hF_ae, hstep2, hstep3, hstep4]
  exact ⟨hWcur_mem, hWcur_asm, ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0) hpow⟩

/-- Almost every section in the first variable of an `L²` function on a product is an `L²` section.
-/
private lemma section_memLp_ae {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → E} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y ↦ f (x, y)) 2 ν := by
  obtain ⟨g, hg_sm, hg_eq⟩ := hf.aestronglyMeasurable
  have hsec_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x, y) = g (x, y) := Measure.ae_ae_of_ae_prod hg_eq
  have hint : Integrable (fun z : α × β ↦ ‖f z‖ ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hint_sec : ∀ᵐ x ∂μ, Integrable (fun y ↦ ‖f (x, y)‖ ^ 2) ν := hint.prod_right_ae
  filter_upwards [hsec_ae, hint_sec] with x hx hix
  have hg_slice_sm : StronglyMeasurable (fun y : β ↦ g (x, y)) :=
    hg_sm.comp_measurable (measurable_prodMk_left (x := x))
  have hx_eq : (fun y : β ↦ f (x, y)) =ᵐ[ν] (fun y : β ↦ g (x, y)) := by
    filter_upwards [hx] with y hy
    exact hy
  have hsec_asm : AEStronglyMeasurable (fun y : β ↦ f (x, y)) ν :=
    hg_slice_sm.aestronglyMeasurable.congr hx_eq.symm
  exact (memLp_two_iff_integrable_sq_norm hsec_asm).mpr hix

/-- The squared `L²` seminorm of a `MemLp` function is the `ofReal` of the integral of its squared
norm. -/
private lemma eLpNorm_two_pow_eq_ofReal_integral_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have h1 : eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hf.aestronglyMeasurable)
  rw [h1]
  have h2 : ∀ x, ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f x‖ ^ 2) := by
    intro x
    rw [← ofReal_norm (f x)]
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) zero_le_two]
    congr 1
    rw [Real.rpow_two]
  simp_rw [h2]
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ sq_nonneg _)]

/-- Convergence to zero in `L²` seminorm follows from convergence to zero of the integral of the
squared norm. -/
private lemma tendsto_eLpNorm_two_of_tendsto_integral_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : ℕ → α → E} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n ↦ ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hlim_pow : Tendsto (fun n ↦ eLpNorm (f n) 2 μ ^ (2 : ℝ)) atTop (𝓝 0) := by
    simp_rw [eLpNorm_two_pow_eq_ofReal_integral_sq (hf _)]
    have := (ENNReal.continuous_ofReal.tendsto 0).comp h
    simpa [Function.comp_def] using this
  have heq_sqrt (n : ℕ) :
      eLpNorm (f n) 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖f n x‖ ^ 2 ∂μ)) := by
    have hfin : eLpNorm (f n) 2 μ ≠ ∞ := (hf n).eLpNorm_ne_top
    have h1 : (eLpNorm (f n) 2 μ).toReal ^ 2 = ∫ x, ‖f n x‖ ^ 2 ∂μ := by
      calc
        (eLpNorm (f n) 2 μ).toReal ^ 2
            = (eLpNorm (f n) 2 μ ^ (2 : ℝ)).toReal := by
              rw [ENNReal.rpow_two, ENNReal.toReal_pow]
        _ = (ENNReal.ofReal (∫ x, ‖f n x‖ ^ 2 ∂μ)).toReal := by
              rw [eLpNorm_two_pow_eq_ofReal_integral_sq (hf n)]
        _ = ∫ x, ‖f n x‖ ^ 2 ∂μ :=
              ENNReal.toReal_ofReal (integral_nonneg fun x ↦ sq_nonneg _)
    have hsqrt : Real.sqrt (∫ x, ‖f n x‖ ^ 2 ∂μ) = (eLpNorm (f n) 2 μ).toReal := by
      rw [Real.sqrt_eq_iff_eq_sq (integral_nonneg fun x ↦ sq_nonneg _) ENNReal.toReal_nonneg]
      exact h1.symm
    rw [hsqrt]
    exact (ENNReal.ofReal_toReal hfin).symm
  simp_rw [heq_sqrt]
  have hsqrt_cont : Tendsto (fun n ↦ Real.sqrt (∫ x, ‖f n x‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h
    simpa [Function.comp_def] using this
  have hfinal := (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt_cont
  simpa [Function.comp_def] using hfinal

/-- Convergence to zero in `L²` seminorm implies convergence to zero of the integral of the squared
norm. -/
private lemma tendsto_integral_sq_norm_of_eLpNorm_two {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : ℕ → α → E} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n ↦ eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hev : ∀ᶠ n in atTop, eLpNorm (f n) 2 μ ^ (2 : ℝ) ≤ eLpNorm (f n) 2 μ := by
    filter_upwards [h.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))] with n hn
    rw [ENNReal.rpow_two, pow_two]
    calc eLpNorm (f n) 2 μ * eLpNorm (f n) 2 μ ≤ 1 * eLpNorm (f n) 2 μ := by
          gcongr
      _ = eLpNorm (f n) 2 μ := one_mul _
  have hsq : Tendsto (fun n ↦ eLpNorm (f n) 2 μ ^ (2 : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun n => zero_le) hev
  have hof : Tendsto (fun n ↦ ENNReal.ofReal (∫ x, ‖f n x‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    simpa [eLpNorm_two_pow_eq_ofReal_integral_sq (hf _)] using hsq
  have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hof
  simpa [Function.comp_def, ENNReal.toReal_ofReal (integral_nonneg fun x ↦ sq_nonneg _)] using hto

/-- A finite linear combination of scalar Malliavin derivatives gives an `L²` process version whose
bundled random element is the corresponding finite sum of smoothed vectors. -/
private lemma familyX_isLpProcessVersion {Ω T ι : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {s : Finset ι} [DecidableEq ι]
    {k : ι → Lp ℝ 2 μ} {c : ι → T → ℝ}
    (hc : ∀ i, StronglyMeasurable (c i)) (hk : ∀ i, (k i : T → ℝ) =ᵐ[μ] c i)
    {ξ : ι → Ω → ℝ} (hξ : ∀ i, MemGaussianLp ζ (ξ i) 2 P) :
    IsLpProcessVersion ζ P (fun t ω ↦ ∑ i ∈ s, c i t * ξ i ω)
      (fun ω ↦ ∑ i ∈ s, ξ i ω • k i) := by
  classical
  let X : T → Ω → ℝ := fun t ω ↦ ∑ i ∈ s, c i t * ξ i ω
  let Y : Ω → Lp ℝ 2 μ := fun ω ↦ ∑ i ∈ s, ξ i ω • k i
  have hc_mem (i : ι) : MemLp (c i) 2 μ := MemLp.ae_eq (hk i) (Lp.memLp (k i))
  have hterm_asm (i : ι) :
      AEStronglyMeasurable (fun p : T × Ω ↦ c i p.1 * ξ i p.2) (μ.prod P) := by
    have h := aeStronglyMeasurable_smul_prod (μS := μ) (m := inferInstance) (hc i)
      (hξ i).1.aestronglyMeasurable
    simpa [smul_eq_mul] using h
  have hX_asm : AEStronglyMeasurable (Function.uncurry X) (μ.prod P) := by
    have h := Finset.aestronglyMeasurable_fun_sum s
      (f := fun (i : ι) (p : T × Ω) ↦ c i p.1 * ξ i p.2) (fun i _ ↦ hterm_asm i)
    exact h
  have hterm_int (i : ι) :
      Integrable (fun p : T × Ω ↦ (c i p.1 * ξ i p.2) ^ 2) (μ.prod P) := by
    have hprod := Integrable.mul_prod (hc_mem i).integrable_sq (hξ i).1.integrable_sq
    convert hprod using 1
    funext p
    rw [mul_pow]
  have hterm_mem (i : ι) :
      MemLp (fun p : T × Ω ↦ c i p.1 * ξ i p.2) 2 (μ.prod P) :=
    (memLp_two_iff_integrable_sq (hterm_asm i)).mpr (hterm_int i)
  have hX_mem : MemLp (Function.uncurry X) 2 (μ.prod P) := by
    have h := memLp_finsetSum s
      (f := fun (i : ι) (p : T × Ω) ↦ c i p.1 * ξ i p.2) (fun i _ ↦ hterm_mem i)
    exact h
  have hterm_proc_asm (i : ι) :
      AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
        (fun p : T × Ω ↦ c i p.1 * ξ i p.2) (μ.prod P) := by
    have h := aeStronglyMeasurable_smul_prod (μS := μ) (m := processMeasurableSpace ζ) (hc i) (hξ i).2
    simpa [smul_eq_mul] using h
  have hX_proc_asm :
      AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
        (Function.uncurry X) (μ.prod P) := by
    have h := aestronglyMeasurable_finset_sum' (m := (inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
      (μ := μ.prod P) (s := s) (f := fun (i : ι) (p : T × Ω) ↦ c i p.1 * ξ i p.2)
      (fun i _ ↦ hterm_proc_asm i)
    change AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
      (fun p : T × Ω ↦ ∑ i ∈ s, c i p.1 * ξ i p.2) (μ.prod P)
    exact h
  have htermG (i : ι) : MemGaussianLp ζ (fun ω ↦ ξ i ω • k i) 2 P := by
    let A : ℝ →L[ℝ] Lp ℝ 2 μ := (ContinuousLinearMap.id ℝ ℝ).smulRight (k i)
    have hA (r : ℝ) : A r = r • k i := rfl
    refine ⟨?_, ?_⟩
    · simpa only [Function.comp_def, hA] using A.comp_memLp' (hξ i).1
    · simpa only [Function.comp_def, hA] using A.continuous.comp_aestronglyMeasurable (hξ i).2
  have hY_mem : MemGaussianLp ζ Y 2 P := by
    have h := memGaussianLp_finset_sum (Ω := Ω) (ι := ι) (F := Lp ℝ 2 μ) (s := s) (ζ := ζ) (P := P)
      (f := fun (i : ι) (ω : Ω) ↦ ξ i ω • k i) (fun i _ ↦ htermG i)
    exact h
  have hsec (ω : Ω) : (fun t ↦ X t ω) =ᵐ[μ] ⇑(Y ω) := by
    have hsum : ⇑(Y ω) =ᵐ[μ] fun t ↦ ∑ i ∈ s, ⇑(ξ i ω • k i) t := by
      have h0 := Lp.coeFn_finsetSum s (fun i ↦ ξ i ω • k i)
      filter_upwards [h0] with t ht
      have hY : ⇑(Y ω) = ⇑(∑ i ∈ s, (ξ i ω • k i : Lp ℝ 2 μ)) := by
        simp [Y]
      rw [hY, ht]
      simp [Finset.sum_apply]
    have hterm : ∀ i ∈ s, (fun t ↦ ⇑(ξ i ω • k i) t) =ᵐ[μ]
        (fun t ↦ ξ i ω * ⇑(k i) t) := by
      intro i _
      have hsm := Lp.coeFn_smul (ξ i ω) (k i)
      filter_upwards [hsm] with t ht
      simpa [Pi.smul_apply, smul_eq_mul] using ht
    have hfin : (fun t ↦ ∑ i ∈ s, ⇑(ξ i ω • k i) t) =ᵐ[μ]
        (fun t ↦ ∑ i ∈ s, ξ i ω * ⇑(k i) t) := by
      filter_upwards [eventuallyEq_sum hterm] with t ht
      simpa [Finset.sum_apply] using ht
    have hk_eq : ∀ i ∈ s, (fun t ↦ ξ i ω * ⇑(k i) t) =ᵐ[μ]
        (fun t ↦ c i t * ξ i ω) := by
      intro i _
      filter_upwards [hk i] with t ht
      rw [← ht, mul_comm]
    have hfin2 : (fun t ↦ ∑ i ∈ s, ξ i ω * ⇑(k i) t) =ᵐ[μ]
        (fun t ↦ ∑ i ∈ s, c i t * ξ i ω) := by
      filter_upwards [eventuallyEq_sum hk_eq] with t ht
      simpa [Finset.sum_apply] using ht
    have hX_eq : (fun t ↦ X t ω) = fun t ↦ ∑ i ∈ s, c i t * ξ i ω := rfl
    rw [hX_eq]
    exact (hsum.trans (hfin.trans hfin2)).symm
  refine ⟨hX_mem, hX_proc_asm, hY_mem, ?_⟩
  exact pairing_of_section (ae_of_all P hsec)

/-- Almost everywhere equality on a product, read with the second coordinate outermost. -/
private lemma ae_ae_of_ae_prod_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {p : α × β → Prop}
    (h : ∀ᵐ z ∂(μ.prod ν), p z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) := by
  have hmp : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) :=
    Measure.measurePreserving_swap (μ := ν) (ν := μ)
  have h' : ∀ᵐ w ∂(ν.prod μ), p w.swap := hmp.quasiMeasurePreserving.ae (p := p) h
  have h'' := Measure.ae_ae_of_ae_prod (μ := ν) (ν := μ) (p := fun w : β × α ↦ p w.swap) h'
  filter_upwards [h''] with y hy
  filter_upwards [hy] with x hx
  exact hx

/-- An `L²` process version depends only on the almost everywhere class of the process. -/
private lemma isLpProcessVersion_congr_ae {Ω T : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {X₁ X₂ : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ}
    (h : IsLpProcessVersion ζ P X₁ Y)
    (hae : Function.uncurry X₁ =ᵐ[μ.prod P] Function.uncurry X₂) :
    IsLpProcessVersion ζ P X₂ Y := by
  refine ⟨MemLp.ae_eq hae h.1, h.2.1.congr hae, h.2.2.1, ?_⟩
  intro φ
  have hsec : ∀ᵐ ω ∂P, (fun t ↦ X₁ t ω) =ᵐ[μ] (fun t ↦ X₂ t ω) :=
    ae_ae_of_ae_prod_swap hae
  filter_upwards [h.2.2.2 φ, hsec] with ω hpair hω
  rw [← hpair]
  apply integral_congr_ae
  filter_upwards [hω] with t ht
  rw [ht]

/-- Finite sums of process versions are process versions, with the sum process and the sum random
element. -/
private lemma isLpProcessVersion_finsetSum {Ω T : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {ι : Type*} (s : Finset ι)
    {X : ι → T → Ω → ℝ} {Y : ι → Ω → Lp ℝ 2 μ}
    (h : ∀ i ∈ s, IsLpProcessVersion ζ P (X i) (Y i)) :
    IsLpProcessVersion ζ P (fun t ω ↦ ∑ i ∈ s, X i t ω) (fun ω ↦ ∑ i ∈ s, Y i ω) := by
  classical
  have huncurry : Function.uncurry (fun t ω ↦ ∑ i ∈ s, X i t ω) =
      fun p : T × Ω ↦ ∑ i ∈ s, Function.uncurry (X i) p := by
    funext p
    simp [Function.uncurry]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [huncurry]
    exact memLp_finsetSum s fun i hi ↦ (h i hi).1
  · rw [huncurry]
    exact aestronglyMeasurable_finset_sum'
      (m := (inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
      (μ := μ.prod P) (s := s) (f := fun i (p : T × Ω) ↦ X i p.1 p.2)
      fun i hi ↦ (h i hi).2.1
  · exact ⟨memLp_finsetSum s fun i hi ↦ (h i hi).2.2.1.1,
      aestronglyMeasurable_finset_sum' (m := processMeasurableSpace ζ) (μ := P) (s := s)
        (f := fun i ω ↦ Y i ω) fun i hi ↦ (h i hi).2.2.1.2⟩
  · intro φ
    have hsection : ∀ᵐ ω ∂P, ∀ i ∈ s, (fun t ↦ X i t ω) =ᵐ[μ] ⇑(Y i ω) := by
      rw [eventually_all_finset]
      intro i hi
      exact ProcessRealization.section (h i hi)
    have hint : ∀ᵐ ω ∂P, ∀ i ∈ s, Integrable (fun t ↦ φ t * X i t ω) μ := by
      rw [eventually_all_finset]
      intro i hi
      filter_upwards [ProcessRealization.section (h i hi)] with ω hω
      exact (Lp.memLp φ).integrable_mul (Lp.memLp (Y i ω)) |>.congr (by
        filter_upwards [hω] with t ht
        change φ t * (Y i ω : T → ℝ) t = φ t * X i t ω
        rw [← ht])
    have hpair := (eventually_all_finset s).2 fun i hi ↦ (h i hi).2.2.2 φ
    filter_upwards [hint, hpair] with ω hintω hpairω
    calc
      (∫ t, φ t * (∑ i ∈ s, X i t ω) ∂μ) = ∫ t, ∑ i ∈ s, φ t * X i t ω ∂μ := by
        apply integral_congr_ae
        filter_upwards with t
        rw [Finset.mul_sum]
      _ = ∑ i ∈ s, ∫ t, φ t * X i t ω ∂μ := integral_finsetSum s hintω
      _ = ∑ i ∈ s, inner ℝ (Y i ω) φ := Finset.sum_congr rfl fun i hi ↦ hpairω i hi
      _ = inner ℝ (∑ i ∈ s, Y i ω) φ := by rw [sum_inner]

/-- The curried two-time finite sum is measurable for the product of the time σ-field with the
product of the time σ-field and the generated Gaussian σ-field. -/
private lemma familyWcur_asm_small {Ω T ι : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {s : Finset ι} [DecidableEq ι]
    {c : ι → T → ℝ} (hc : ∀ i, StronglyMeasurable (c i))
    {U : ι → Ω → Lp ℝ 2 μ} {u : ι → T → Ω → ℝ}
    (hu : ∀ i, IsLpProcessVersion ζ P (u i) (U i)) :
    AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod
      ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))]
      (familyWcur s c u) (μ.prod (μ.prod P)) := by
  classical
  have hterm (i : ι) :
      AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod
        ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))]
        (fun q : T × (T × Ω) ↦ c i q.1 * u i q.2.1 q.2.2) (μ.prod (μ.prod P)) := by
    have h := aeStronglyMeasurable_smul_prod (μS := μ)
      (m := (inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
      (hc i) (hu i).2.1
    simpa [Function.uncurry, smul_eq_mul] using h
  have hsum := aestronglyMeasurable_finset_sum'
    (m := (inferInstance : MeasurableSpace T).prod
      ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)))
    (μ := μ.prod (μ.prod P)) (s := s)
    (f := fun (i : ι) (q : T × (T × Ω)) ↦ c i q.1 * u i q.2.1 q.2.2) (fun i _ ↦ hterm i)
  exact hsum

/-- The `L²`-valued finite-sum processes converge to strong limits in `L²`, and their completed
tensor sums control the norms of differences. -/
private lemma slice_VW_limits {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {N : ℕ → ℕ}
    {k : (n : ℕ) → Fin (N n) → Lp ℝ 2 μ}
    {kfun : (n : ℕ) → Fin (N n) → T → ℝ}
    {U : (n : ℕ) → Fin (N n) → Ω → Lp ℝ 2 μ}
    {u : (n : ℕ) → Fin (N n) → T → Ω → ℝ}
    {Vseq : ℕ → T × Ω → Lp ℝ 2 μ}
    {Wseq : ℕ → T × (T × Ω) → ℝ}
    {Zseq : ℕ → Ω → UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ)}
    {Ws : ℕ → Ω → UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ)}
    {Z : Ω → UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ)}
    (hVn_mem : ∀ n, MemLp (Vseq n) 2 (μ.prod P))
    (hWn_mem : ∀ n, MemLp (Wseq n) 2 (μ.prod (μ.prod P)))
    (hVseq_def : ∀ n, Vseq n = familyV (Finset.univ : Finset (Fin (N n))) μ (kfun n) (fun i ↦ U n i))
    (hWseq_def : ∀ n, Wseq n = familyWcur (Finset.univ : Finset (Fin (N n))) (kfun n) (fun i ↦ u n i))
    (hZseq_def : ∀ n, Zseq n = familyZ (Finset.univ : Finset (Fin (N n))) μ (k n) (fun i ↦ U n i))
    (hkfun_sm : ∀ n i, StronglyMeasurable (kfun n i))
    (hkfun_ae : ∀ n i, (k n i : T → ℝ) =ᵐ[μ] kfun n i)
    (hUmem : ∀ n i, MemGaussianLp ζ (U n i) 2 P)
    (hu : ∀ n i, IsLpProcessVersion ζ P (u n i) (U n i))
    (hZn_eq : ∀ n, Zseq n = Ws n)
    (hZlim : Tendsto (fun n ↦ eLpNorm (fun ω ↦ Ws n ω - Z ω) 2 P) atTop (𝓝 0)) :
    ∃ (VClass : Lp (Lp ℝ 2 μ) 2 (μ.prod P))
      (WcurClass : Lp ℝ 2 (μ.prod (μ.prod P))),
      Tendsto (fun n ↦ eLpNorm (fun p : T × Ω ↦ Vseq n p - (⇑VClass) p) 2 (μ.prod P))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm
        (fun q : T × (T × Ω) ↦ Wseq n q - (⇑WcurClass) q) 2 (μ.prod (μ.prod P)))
        atTop (𝓝 0) := by
  classical
  let kdiff (n m : ℕ) : Fin (N n) ⊕ Fin (N m) → Lp ℝ 2 μ :=
    Sum.elim (k n) (fun j ↦ -k m j)
  let cdiff (n m : ℕ) : Fin (N n) ⊕ Fin (N m) → T → ℝ :=
    Sum.elim (kfun n) (fun j ↦ -kfun m j)
  let Udiff (n m : ℕ) : Fin (N n) ⊕ Fin (N m) → Ω → Lp ℝ 2 μ :=
    Sum.elim (fun i ↦ U n i) (fun j ↦ U m j)
  let udiff (n m : ℕ) : Fin (N n) ⊕ Fin (N m) → T → Ω → ℝ :=
    Sum.elim (fun i ↦ u n i) (fun j ↦ u m j)
  let Vdiff (n m : ℕ) : T × Ω → Lp ℝ 2 μ :=
    familyV (Finset.univ : Finset (Fin (N n) ⊕ Fin (N m))) μ (cdiff n m) (Udiff n m)
  let Zdiff (n m : ℕ) : Ω → UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) :=
    familyZ (Finset.univ : Finset (Fin (N n) ⊕ Fin (N m))) μ (kdiff n m) (Udiff n m)
  let Wdiff (n m : ℕ) : T × (T × Ω) → ℝ :=
    familyWcur (Finset.univ : Finset (Fin (N n) ⊕ Fin (N m))) (cdiff n m) (udiff n m)
  have hcdiff_sm (n m : ℕ) : ∀ i, StronglyMeasurable (cdiff n m i) := by
    intro i
    cases i with
    | inl i => exact hkfun_sm n i
    | inr j => exact (hkfun_sm m j).neg
  have hkdiff_ae (n m : ℕ) : ∀ i, (kdiff n m i : T → ℝ) =ᵐ[μ] cdiff n m i := by
    intro i
    cases i with
    | inl i => simpa [kdiff, cdiff] using hkfun_ae n i
    | inr j =>
        have hneg : (k m j : T → ℝ) =ᵐ[μ] kfun m j := hkfun_ae m j
        have h1 := Lp.coeFn_neg (k m j)
        filter_upwards [h1, hneg] with t ht1 ht2
        simp only [kdiff, cdiff, Sum.elim_inr, Pi.neg_apply]
        rw [show (⇑(-k m j : Lp ℝ 2 μ)) t = -⇑(k m j) t from ht1, ht2]
  have hUdiff_mem (n m : ℕ) : ∀ i, MemGaussianLp ζ (Udiff n m i) 2 P := by
    intro i
    cases i with
    | inl i => exact hUmem n i
    | inr j => exact hUmem m j
  have hUdiff_ver (n m : ℕ) : ∀ i, IsLpProcessVersion ζ P (udiff n m i) (Udiff n m i) := by
    intro i
    cases i with
    | inl i => exact hu n i
    | inr j => exact hu m j
  have hVdiff_eq (n m : ℕ) : Vdiff n m = fun p ↦ Vseq n p - Vseq m p := by
    funext p
    simp [Vdiff, familyV, cdiff, Udiff, Fintype.sum_sum_type, Finset.sum_neg_distrib,
      sub_eq_add_neg, hVseq_def]
  have hZdiff_eq (n m : ℕ) : Zdiff n m = fun ω ↦ Zseq n ω - Zseq m ω := by
    funext ω
    simp [Zdiff, familyZ, kdiff, Udiff, Fintype.sum_sum_type, TensorProduct.tmul_neg,
      UniformSpace.Completion.coe_neg, Finset.sum_neg_distrib, sub_eq_add_neg, hZseq_def]
  have hWdiff_eq (n m : ℕ) : Wdiff n m = fun q ↦ Wseq n q - Wseq m q := by
    funext q
    simp [Wdiff, familyWcur, cdiff, udiff, Fintype.sum_sum_type, Finset.sum_neg_distrib,
      sub_eq_add_neg, hWseq_def]
  have hVseq_to_Zseq (n m : ℕ) :
      eLpNorm (fun p : T × Ω ↦ Vseq n p - Vseq m p) 2 (μ.prod P) =
        eLpNorm (fun ω : Ω ↦ Zseq n ω - Zseq m ω) 2 P := by
    rw [← hVdiff_eq n m, ← hZdiff_eq n m]
    have hVfamDiff := familyV_memLp_eLpNorm
      (s := (Finset.univ : Finset (Fin (N n) ⊕ Fin (N m))))
      (k := kdiff n m) (c := cdiff n m) (U := Udiff n m)
      (hc := hcdiff_sm n m) (hk := hkdiff_ae n m) (hU := hUdiff_mem n m)
    exact hVfamDiff.2.2.2
  have hWseq_to_Vseq (n m : ℕ) :
      eLpNorm (fun q : T × (T × Ω) ↦ Wseq n q - Wseq m q) 2 (μ.prod (μ.prod P)) =
        eLpNorm (fun p : T × Ω ↦ Vseq n p - Vseq m p) 2 (μ.prod P) := by
    rw [← hWdiff_eq n m, ← hVdiff_eq n m]
    have hWfamDiff := familyWcur_memLp_eLpNorm
      (s := (Finset.univ : Finset (Fin (N n) ⊕ Fin (N m))))
      (k := kdiff n m) (c := cdiff n m) (U := Udiff n m) (u := udiff n m)
      (hc := hcdiff_sm n m) (hk := hkdiff_ae n m) (hU := hUdiff_mem n m) (hu := hUdiff_ver n m)
    exact hWfamDiff.2.2
  have hZseq_tend : Tendsto
      (fun p : ℕ × ℕ ↦ eLpNorm (fun ω : Ω ↦ Zseq p.1 ω - Zseq p.2 ω) 2 P) atTop (𝓝 0) := by
    have hWs_tend : Tendsto
        (fun p : ℕ × ℕ ↦ eLpNorm (fun ω : Ω ↦ Ws p.1 ω - Ws p.2 ω) 2 P) atTop (𝓝 0) := by
      have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
        rw [← prod_atTop_atTop_eq]
        exact tendsto_fst
      have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
        rw [← prod_atTop_atTop_eq]
        exact tendsto_snd
      have h1 : Tendsto (fun p : ℕ × ℕ ↦ eLpNorm (fun ω : Ω ↦ Ws p.1 ω - Z ω) 2 P)
          atTop (𝓝 0) := hZlim.comp hfst
      have h2 : Tendsto (fun p : ℕ × ℕ ↦ eLpNorm (fun ω : Ω ↦ Ws p.2 ω - Z ω) 2 P)
          atTop (𝓝 0) := hZlim.comp hsnd
      have hsum : Tendsto (fun p : ℕ × ℕ ↦ eLpNorm (fun ω : Ω ↦ Ws p.1 ω - Z ω) 2 P
          + eLpNorm (fun ω : Ω ↦ Ws p.2 ω - Z ω) 2 P) atTop (𝓝 0) := by
        simpa using h1.add h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards with p
      have hdecomp : (fun ω : Ω ↦ Ws p.1 ω - Ws p.2 ω) =
          (fun ω : Ω ↦ Ws p.1 ω - Z ω) + (fun ω : Ω ↦ Z ω - Ws p.2 ω) := by
        funext ω
        simp only [Pi.add_apply]
        abel
      rw [hdecomp]
      have hle := eLpNorm_add_le (μ := P) (p := 2) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (f := fun ω : Ω ↦ Ws p.1 ω - Z ω) (g := fun ω : Ω ↦ Z ω - Ws p.2 ω)
      refine hle.trans ?_
      have hneg : eLpNorm (fun ω : Ω ↦ Z ω - Ws p.2 ω) 2 P =
          eLpNorm (fun ω : Ω ↦ Ws p.2 ω - Z ω) 2 P := by
        rw [show (fun ω : Ω ↦ Z ω - Ws p.2 ω) = -(fun ω : Ω ↦ Ws p.2 ω - Z ω) by
          funext ω; simp [Pi.neg_apply]]
        rw [eLpNorm_neg]
      rw [hneg]
    simpa only [hZn_eq] using hWs_tend
  let Vcls : ℕ → Lp (Lp ℝ 2 μ) 2 (μ.prod P) := fun n ↦ (hVn_mem n).toLp (Vseq n)
  have hVcls_to_Vseq (n m : ℕ) :
      eLpNorm (⇑(Vcls n) - ⇑(Vcls m)) 2 (μ.prod P) =
        eLpNorm (fun p : T × Ω ↦ Vseq n p - Vseq m p) 2 (μ.prod P) := by
    apply eLpNorm_congr_ae
    filter_upwards [MemLp.coeFn_toLp (hVn_mem n), MemLp.coeFn_toLp (hVn_mem m)] with p h1 h2
    rw [Pi.sub_apply, h1, h2]
  have hVcls_cauchy : CauchySeq Vcls := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    have hViaZ : Tendsto (fun p : ℕ × ℕ ↦ eLpNorm
        (⇑(Vcls p.1) - ⇑(Vcls p.2)) 2 (μ.prod P)) atTop (𝓝 0) := by
      refine hZseq_tend.congr' ?_
      filter_upwards with p
      rw [hVcls_to_Vseq p.1 p.2, hVseq_to_Zseq p.1 p.2]
    exact hViaZ
  obtain ⟨VClass, hVlim⟩ := cauchySeq_tendsto_of_complete hVcls_cauchy
  let Vfun : T × Ω → Lp ℝ 2 μ := ⇑VClass
  have hVconv : Tendsto (fun n : ℕ ↦ eLpNorm
      (fun p : T × Ω ↦ Vseq n p - Vfun p) 2 (μ.prod P)) atTop (𝓝 0) := by
    have hVlim' : Tendsto Vcls atTop (𝓝 ((Lp.memLp VClass).toLp Vfun)) := by
      simpa [Vfun, Lp.toLp_coeFn] using hVlim
    have h0 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm (p := 2) (μ := μ.prod P)
      (E := Lp ℝ 2 μ) (f := Vcls) (f_lim := Vfun) (f_lim_ℒp := Lp.memLp VClass)).mp hVlim'
    refine h0.congr' ?_
    filter_upwards with n
    apply eLpNorm_congr_ae
    filter_upwards [MemLp.coeFn_toLp (hVn_mem n)] with p hp
    rw [Pi.sub_apply, hp]
  have hVseq_tend : Tendsto (fun p : ℕ × ℕ ↦ eLpNorm
      (fun q : T × Ω ↦ Vseq p.1 q - Vseq p.2 q) 2 (μ.prod P)) atTop (𝓝 0) := by
    refine hZseq_tend.congr' ?_
    filter_upwards with p
    rw [hVseq_to_Zseq p.1 p.2]
  let Wcls : ℕ → Lp ℝ 2 (μ.prod (μ.prod P)) := fun n ↦ (hWn_mem n).toLp (Wseq n)
  have hWcls_to_Wseq (n m : ℕ) :
      eLpNorm (⇑(Wcls n) - ⇑(Wcls m)) 2 (μ.prod (μ.prod P)) =
        eLpNorm (fun q : T × (T × Ω) ↦ Wseq n q - Wseq m q) 2 (μ.prod (μ.prod P)) := by
    apply eLpNorm_congr_ae
    filter_upwards [MemLp.coeFn_toLp (hWn_mem n), MemLp.coeFn_toLp (hWn_mem m)] with q h1 h2
    rw [Pi.sub_apply, h1, h2]
  have hWcls_cauchy : CauchySeq Wcls := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    have hViaV : Tendsto (fun p : ℕ × ℕ ↦ eLpNorm
        (⇑(Wcls p.1) - ⇑(Wcls p.2)) 2 (μ.prod (μ.prod P))) atTop (𝓝 0) := by
      refine hVseq_tend.congr' ?_
      filter_upwards with p
      rw [hWcls_to_Wseq p.1 p.2, hWseq_to_Vseq p.1 p.2]
    exact hViaV
  obtain ⟨WcurClass, hWcurlim⟩ := cauchySeq_tendsto_of_complete hWcls_cauchy
  let Wcur : T × (T × Ω) → ℝ := ⇑WcurClass
  have hWconv : Tendsto (fun n : ℕ ↦ eLpNorm
      (fun q : T × (T × Ω) ↦ Wseq n q - Wcur q) 2 (μ.prod (μ.prod P))) atTop (𝓝 0) := by
    have hWlim' : Tendsto Wcls atTop (𝓝 ((Lp.memLp WcurClass).toLp Wcur)) := by
      simpa [Wcur, Lp.toLp_coeFn] using hWcurlim
    have h0 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm (p := 2) (μ := μ.prod (μ.prod P))
      (E := ℝ) (f := Wcls) (f_lim := Wcur) (f_lim_ℒp := Lp.memLp WcurClass)).mp hWlim'
    refine h0.congr' ?_
    filter_upwards with n
    apply eLpNorm_congr_ae
    filter_upwards [MemLp.coeFn_toLp (hWn_mem n)] with q hq
    rw [Pi.sub_apply, hq]
  exact ⟨VClass, WcurClass, hVconv, hWconv⟩

/-- Almost every section in the first variable of a function measurable for a product σ-field is
measurable for the inner σ-field. -/
private lemma ae_section_aestronglyMeasurable {S α F : Type*} [MeasurableSpace S] [MeasurableSpace α]
    [TopologicalSpace F] {m m₀ : MeasurableSpace α} {μ : Measure S} {ν : Measure[m₀] α} [SFinite ν]
    {f : S × α → F}
    (hf : AEStronglyMeasurable[(inferInstance : MeasurableSpace S).prod m] f (μ.prod ν)) :
    ∀ᵐ s ∂μ, AEStronglyMeasurable[m] (fun a : α ↦ f (s, a)) ν := by
  obtain ⟨g, hg_sm, hg_eq⟩ := hf
  have hsec_ae := Measure.ae_ae_of_ae_prod hg_eq
  filter_upwards [hsec_ae] with s hs
  have hg_slice : StronglyMeasurable[m] (fun a : α ↦ g (s, a)) := by
    let _ : MeasurableSpace α := m
    exact hg_sm.comp_measurable (measurable_prodMk_left (x := s))
  have hs' : (fun a : α ↦ g (s, a)) =ᵐ[ν] (fun a : α ↦ f (s, a)) := by
    filter_upwards [hs] with a ha
    exact ha.symm
  exact hg_slice.aestronglyMeasurable.congr hs'

/-- A product almost-everywhere statement can be recovered from its iterated version when the
failure set is null measurable. -/
private lemma ae_prod_of_ae_ae_prod_of_nullMeasurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : α → β → Prop} (h : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p x y)
    (hset : NullMeasurableSet {z : α × β | ¬ p z.1 z.2} (μ.prod ν)) :
    ∀ᵐ z ∂(μ.prod ν), p z.1 z.2 := by
  classical
  rw [ae_iff]
  let S : Set (α × β) := {z | ¬ p z.1 z.2}
  let T : Set (α × β) := toMeasurable (μ.prod ν) S
  have hT_meas : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTS : T =ᵐ[μ.prod ν] S := hset.toMeasurable_ae_eq
  have hiter : ∀ᵐ y ∂ν, μ {x | ¬ p x y} = 0 := by
    filter_upwards [h] with y hy
    rw [ae_iff] at hy
    exact hy
  have hTS_ae : ∀ᵐ z ∂(μ.prod ν), z ∈ T ↔ z ∈ S := by
    rw [ae_eq_set] at hTS
    have hdiff : (μ.prod ν) (T \ S ∪ S \ T) = 0 := measure_union_null hTS.1 hTS.2
    rw [ae_iff]
    refine measure_mono_null ?_ hdiff
    intro z hz
    by_cases h1 : z ∈ T <;> by_cases h2 : z ∈ S <;> simp [h1, h2] at hz ⊢
  have hT_section : ∀ᵐ y ∂ν, μ {x : α | (x, y) ∈ T} = 0 := by
    have hTS_y := ae_ae_of_ae_prod_swap hTS_ae
    filter_upwards [hTS_y, hiter] with y hy hiy
    have hseteq : {x : α | (x, y) ∈ T} =ᵐ[μ] {x : α | (x, y) ∈ S} := by
      filter_upwards [hy] with x hx
      exact propext hx
    rw [measure_congr hseteq]
    simpa [S] using hiy
  let hswap : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) :=
    Measure.measurePreserving_swap (μ := ν) (ν := μ)
  have hzeroT : (μ.prod ν) T = 0 := by
    have hmeasure_eq : (μ.prod ν) T = (ν.prod μ) (Prod.swap ⁻¹' T) := by
      rw [← hswap.map_eq, Measure.map_apply hswap.measurable hT_meas]
    rw [hmeasure_eq]
    have hswapT : MeasurableSet (Prod.swap ⁻¹' T : Set (β × α)) := measurable_swap hT_meas
    rw [Measure.prod_apply hswapT]
    have hmeas_fun : Measurable (fun y : β ↦ μ (Prod.mk y ⁻¹' (Prod.swap ⁻¹' T))) :=
      measurable_measure_prodMk_left hswapT
    rw [lintegral_eq_zero_iff hmeas_fun]
    filter_upwards [hT_section] with y hy
    have hpre : Prod.mk y ⁻¹' (Prod.swap ⁻¹' T) = {x : α | (x, y) ∈ T} := by
      ext x; simp [Prod.swap]
    rw [hpre]
    exact hy
  calc (μ.prod ν) S = (μ.prod ν) T := measure_congr hTS.symm
    _ = 0 := hzeroT

/-- At a good section time, the slice of the two-time limit is a process version of the sliced
derivative. -/
private lemma slice_section_derivative {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} (hm : ∀ h, Measurable (ζ h))
    {X : T → Ω → ℝ} {Vfun : T × Ω → Lp ℝ 2 μ} {Wcur : T × (T × Ω) → ℝ}
    (s : T)
    {Xseq : ℕ → T × Ω → ℝ} {Vseq : ℕ → T × Ω → Lp ℝ 2 μ} {Wseq : ℕ → T × (T × Ω) → ℝ}
    (φ : ℕ → ℕ)
    (hseq_deriv : ∀ n, HasMalliavinDerivative ζ P 2 (fun ω ↦ Xseq n (s, ω))
      (fun ω ↦ Vseq n (s, ω)))
    (hXlim_s : Tendsto (fun k ↦ eLpNorm (fun ω : Ω ↦ Xseq (φ k) (s, ω) - X s ω) 2 P)
      atTop (𝓝 0))
    (hVlim_s : Tendsto (fun k ↦ eLpNorm (fun ω : Ω ↦ Vseq (φ k) (s, ω) - Vfun (s, ω)) 2 P)
      atTop (𝓝 0))
    (hWlim_s : Tendsto (fun k ↦ eLpNorm
      (fun q : T × Ω ↦ Wseq (φ k) (s, q) - Wcur (s, q)) 2 (μ.prod P)) atTop (𝓝 0))
    (hVsec_mem : ∀ k, MemLp (fun ω : Ω ↦ Vseq (φ k) (s, ω) - Vfun (s, ω)) 2 P)
    (hWsec_mem : ∀ k, MemLp (fun q : T × Ω ↦ Wseq (φ k) (s, q) - Wcur (s, q)) 2 (μ.prod P))
    (hWcur_sec_mem : MemLp (fun q : T × Ω ↦ Wcur (s, q)) 2 (μ.prod P))
    (hWcur_sec_asm :
      AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
        (fun q : T × Ω ↦ Wcur (s, q)) (μ.prod P))
    (hsec_allω : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ s0 : T,
      (fun t ↦ Wseq k (s0, (t, ω))) =ᵐ[μ] ⇑(Vseq k (s0, ω))) :
    HasMalliavinDerivativeProcess ζ P (X s) (fun t ω ↦ Wcur (s, (t, ω))) := by
  classical
  let Wsec : T → Ω → ℝ := fun t ω ↦ Wcur (s, (t, ω))
  let Vs : Ω → Lp ℝ 2 μ := fun ω ↦ Vfun (s, ω)
  have hderiv_XV : HasMalliavinDerivative ζ P 2 (fun ω ↦ X s ω) Vs :=
    SmoothCore.closed (ζ := ζ) (P := P) (H := Lp ℝ 2 μ) hm (p := 2) (by norm_num) (by norm_num)
      (fun k ω ↦ Xseq (φ k) (s, ω)) (fun k ω ↦ Vseq (φ k) (s, ω))
      (fun ω ↦ X s ω) Vs (fun k ↦ hseq_deriv (φ k)) hXlim_s hVlim_s
  have hVsG : MemGaussianLp ζ Vs 2 P := hderiv_XV.2.1
  have hVs_mem : MemLp Vs 2 P := hVsG.1
  have hWseq_mem (k : ℕ) : MemLp (fun q : T × Ω ↦ Wseq (φ k) (s, q)) 2 (μ.prod P) := by
    have h := (hWsec_mem k).add hWcur_sec_mem
    convert h using 1
    funext q; simp
  let WclsSec : ℕ → Lp ℝ 2 (μ.prod P) :=
    fun k ↦ (hWseq_mem k).toLp (fun q : T × Ω ↦ Wseq (φ k) (s, q))
  let WclsLim : Lp ℝ 2 (μ.prod P) :=
    hWcur_sec_mem.toLp (fun q : T × Ω ↦ Wcur (s, q))
  have hWclsSec_conv : Tendsto WclsSec atTop (𝓝 WclsLim) := by
    refine Lp.tendsto_Lp_of_tendsto_eLpNorm (f := WclsSec)
      (fun q : T × Ω ↦ Wcur (s, q)) hWcur_sec_mem ?_
    refine hWlim_s.congr' ?_
    filter_upwards with k
    apply eLpNorm_congr_ae
    filter_upwards [MemLp.coeFn_toLp (hWseq_mem k)] with q hq
    rw [Pi.sub_apply, hq]
  let hswap : MeasurePreserving Prod.swap (P.prod μ) (μ.prod P) :=
    Measure.measurePreserving_swap (μ := P) (ν := μ)
  let fsec : ℕ → Lp ℝ 2 (P.prod μ) := fun k ↦
    Lp.compMeasurePreserving Prod.swap hswap (WclsSec k)
  let fsecLim : Lp ℝ 2 (P.prod μ) := Lp.compMeasurePreserving Prod.swap hswap WclsLim
  have hfsec_conv : Tendsto fsec atTop (𝓝 fsecLim) := by
    have hcont : Continuous (fun g : Lp ℝ 2 (μ.prod P) ↦
        Lp.compMeasurePreserving Prod.swap hswap g) :=
      (Lp.compMeasurePreservingₗᵢ ℝ Prod.swap hswap).continuous
    exact (hcont.tendsto WclsLim).comp hWclsSec_conv
  have hVseq_mem (k : ℕ) : MemLp (fun ω : Ω ↦ Vseq (φ k) (s, ω)) 2 P := by
    have h := (hVsec_mem k).add hVs_mem
    convert h using 1
    funext ω; simp [Vs]
  let gsec : ℕ → Lp (Lp ℝ 2 μ) 2 P :=
    fun k ↦ (hVseq_mem k).toLp (fun ω : Ω ↦ Vseq (φ k) (s, ω))
  let gsecLim : Lp (Lp ℝ 2 μ) 2 P := hVs_mem.toLp Vs
  have hgsec_conv : Tendsto gsec atTop (𝓝 gsecLim) := by
    refine Lp.tendsto_Lp_of_tendsto_eLpNorm (f := gsec) Vs hVs_mem ?_
    refine hVlim_s.congr' ?_
    filter_upwards with k
    apply eLpNorm_congr_ae
    filter_upwards [MemLp.coeFn_toLp (hVseq_mem k)] with ω hω
    rw [Pi.sub_apply, hω]
  have hsec_hyp : ∀ k : ℕ, ∀ᵐ ω ∂P,
      (fun t ↦ ⇑(fsec k) (ω, t)) =ᵐ[μ] ⇑(⇑(gsec k) ω) := by
    intro k
    have hf_ae : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ,
        ⇑(fsec k) (ω, t) = Wseq (φ k) (s, (t, ω)) := by
      have hcoe1 := Lp.coeFn_compMeasurePreserving (WclsSec k) hswap
      have hcoe2 := MemLp.coeFn_toLp (hWseq_mem k)
      have hcoe2_sw := hswap.quasiMeasurePreserving.ae_eq_comp hcoe2
      have hae : (fun p : Ω × T ↦ ⇑(fsec k) p) =ᵐ[P.prod μ]
          fun p : Ω × T ↦ Wseq (φ k) (s, p.swap) := by
        refine hcoe1.trans ?_
        simpa [Function.comp_def, fsec, WclsSec] using hcoe2_sw
      have h := Measure.ae_ae_of_ae_prod hae
      filter_upwards [h] with ω hω
      filter_upwards [hω] with t ht
      simpa [Prod.swap] using ht
    have hg_ae := MemLp.coeFn_toLp (hVseq_mem k)
    filter_upwards [hf_ae, hg_ae, hsec_allω] with ω hf hg hsecω
    filter_upwards [hf, hsecω (φ k) s] with t hft hst
    rw [hft, hst]
    rw [hg]
  have hlim_sec := section_limit hfsec_conv hgsec_conv hsec_hyp
  have hf_lim_ae : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ,
      ⇑(fsecLim) (ω, t) = Wcur (s, (t, ω)) := by
    have hcoe1 := Lp.coeFn_compMeasurePreserving WclsLim hswap
    have hcoe2 := MemLp.coeFn_toLp hWcur_sec_mem
    have hcoe2_sw := hswap.quasiMeasurePreserving.ae_eq_comp hcoe2
    have hae : (fun p : Ω × T ↦ ⇑(fsecLim) p) =ᵐ[P.prod μ]
        fun p : Ω × T ↦ Wcur (s, p.swap) := by
      refine hcoe1.trans ?_
      simpa [Function.comp_def, fsecLim, WclsLim] using hcoe2_sw
    have h := Measure.ae_ae_of_ae_prod hae
    filter_upwards [h] with ω hω
    filter_upwards [hω] with t ht
    simpa [Prod.swap] using ht
  have hg_lim_ae : ∀ᵐ ω ∂P, ⇑(gsecLim) ω = Vs ω := MemLp.coeFn_toLp hVs_mem
  have hWsec_sec : ∀ᵐ ω ∂P, (fun t ↦ Wsec t ω) =ᵐ[μ] ⇑(Vs ω) := by
    filter_upwards [hlim_sec, hf_lim_ae, hg_lim_ae] with ω hω hf hg
    filter_upwards [hω, hf] with t ht hft
    change Wcur (s, (t, ω)) = ⇑(Vs ω) t
    rw [← hft, ht, hg]
  have hle_inner : (inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ) ≤
      (inferInstance : MeasurableSpace T).prod (inferInstance : MeasurableSpace Ω) := by
    refine sup_le_sup (le_rfl) ?_
    exact MeasurableSpace.comap_mono (g := (Prod.snd : T × Ω → Ω)) (processMeasurableSpace_le hm)
  have hWcur_asm_amb : AEStronglyMeasurable (fun q : T × Ω ↦ Wcur (s, q)) (μ.prod P) :=
    AEStronglyMeasurable.mono hle_inner hWcur_sec_asm
  have hWsec_amb : AEStronglyMeasurable (Function.uncurry Wsec) (μ.prod P) := by
    have hEq : Function.uncurry Wsec = fun q : T × Ω => Wcur (s, q) := by
      funext q; simp [Wsec, Function.uncurry]
    rw [hEq]
    exact hWcur_asm_amb
  have hus_ex := ProcessRealization.realize (ζ := ζ) (μ := μ) (P := P) hm hVsG
  let us : T → Ω → ℝ := Classical.choose hus_ex
  have hus : IsLpProcessVersion ζ P us Vs := Classical.choose_spec hus_ex
  have hus_amb : AEStronglyMeasurable (Function.uncurry us) (μ.prod P) :=
    AEStronglyMeasurable.mono hle_inner hus.2.1
  have hnull : NullMeasurableSet
      {z : T × Ω | ¬ Wsec z.1 z.2 = us z.1 z.2} (μ.prod P) := by
    have hEqSet : NullMeasurableSet {z : T × Ω | Wsec z.1 z.2 = us z.1 z.2} (μ.prod P) :=
      AEStronglyMeasurable.nullMeasurableSet_eq_fun hWsec_amb hus_amb
    simpa [Set.compl_ofPred] using hEqSet.compl
  have hp : ∀ᵐ y ∂P, ∀ᵐ x ∂μ, Wsec x y = us x y := by
    filter_upwards [hWsec_sec, ProcessRealization.section hus] with ω h1 h2
    filter_upwards [h1, h2] with t ht1 ht2
    rw [ht1, ht2]
  have hjoint : Function.uncurry Wsec =ᵐ[μ.prod P] Function.uncurry us :=
    ae_prod_of_ae_ae_prod_of_nullMeasurable hp hnull
  have hWsec_version : IsLpProcessVersion ζ P Wsec Vs :=
    isLpProcessVersion_congr_ae hus hjoint.symm
  exact ⟨Vs, hderiv_XV, hWsec_version⟩

/-- The almost-everywhere small-σ-field measurability of the two-time limit. -/
private lemma slice_Wcur_small_measurable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} (hm : ∀ h, Measurable (ζ h))
    {N : ℕ → ℕ}
    {kfun : (n : ℕ) → Fin (N n) → T → ℝ}
    {U : (n : ℕ) → Fin (N n) → Ω → Lp ℝ 2 μ}
    {u : (n : ℕ) → Fin (N n) → T → Ω → ℝ}
    {Wseq : ℕ → T × (T × Ω) → ℝ}
    (WcurClass : Lp ℝ 2 (μ.prod (μ.prod P)))
    (hWn_mem : ∀ n, MemLp (Wseq n) 2 (μ.prod (μ.prod P)))
    (hWseq_def : ∀ n, Wseq n = familyWcur (Finset.univ : Finset (Fin (N n))) (kfun n) (fun i ↦ u n i))
    (hkfun_sm : ∀ n i, StronglyMeasurable (kfun n i))
    (hu : ∀ n i, IsLpProcessVersion ζ P (u n i) (U n i))
    (hWconv : Tendsto (fun n ↦ eLpNorm
      (fun q : T × (T × Ω) ↦ Wseq n q - (⇑WcurClass) q) 2 (μ.prod (μ.prod P))) atTop (𝓝 0)) :
    AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod
      ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))]
      (⇑WcurClass) (μ.prod (μ.prod P)) ∧
    ∀ᵐ s ∂μ, AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
      (fun q : T × Ω ↦ (⇑WcurClass) (s, q)) (μ.prod P) := by
  classical
  let msmall := (inferInstance : MeasurableSpace T).prod
    ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
  let mamb := (inferInstance : MeasurableSpace T).prod
    ((inferInstance : MeasurableSpace T).prod (inferInstance : MeasurableSpace Ω))
  have hle : msmall ≤ mamb := by
    have hinner : (inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ) ≤
        (inferInstance : MeasurableSpace T).prod (inferInstance : MeasurableSpace Ω) := by
      refine sup_le_sup (le_rfl) ?_
      exact MeasurableSpace.comap_mono (g := (Prod.snd : T × Ω → Ω)) (processMeasurableSpace_le hm)
    refine sup_le_sup (le_rfl) ?_
    exact MeasurableSpace.comap_mono (g := (Prod.snd : T × (T × Ω) → T × Ω)) hinner
  have hseq_small (n : ℕ) : AEStronglyMeasurable[msmall] (Wseq n) (μ.prod (μ.prod P)) := by
    have h := familyWcur_asm_small (s := Finset.univ) (c := kfun n)
      (U := fun i ↦ U n i) (u := fun i ↦ u n i) (hc := hkfun_sm n) (hu := fun i ↦ hu n i)
    have hW := hWseq_def n
    simpa [msmall, hW] using h
  let Wcls : ℕ → Lp ℝ 2 (μ.prod (μ.prod P)) := fun n ↦ (hWn_mem n).toLp (Wseq n)
  have hWcls_lim : Tendsto Wcls atTop (𝓝 ((Lp.memLp WcurClass).toLp (⇑WcurClass))) := by
    refine Lp.tendsto_Lp_of_tendsto_eLpNorm (f := Wcls) (⇑WcurClass) (Lp.memLp WcurClass) ?_
    refine hWconv.congr' ?_
    filter_upwards with n
    apply eLpNorm_congr_ae
    filter_upwards [MemLp.coeFn_toLp (hWn_mem n)] with q hq
    rw [Pi.sub_apply, hq]
  have hWcls_lim' : Tendsto Wcls atTop (𝓝 WcurClass) := by
    simpa [Lp.toLp_coeFn] using hWcls_lim
  have hmem_closed : ∀ᶠ n in atTop, Wcls n ∈ {f : Lp ℝ 2 (μ.prod (μ.prod P)) |
      AEStronglyMeasurable[msmall] f (μ.prod (μ.prod P))} := by
    refine Eventually.of_forall fun n ↦ ?_
    exact (hseq_small n).congr (MemLp.coeFn_toLp (hWn_mem n)).symm
  have hWcur_small : AEStronglyMeasurable[msmall] (⇑WcurClass) (μ.prod (μ.prod P)) :=
    (isClosed_aestronglyMeasurable (μ := μ.prod (μ.prod P)) (F := ℝ) (p := 2) hle).mem_of_tendsto
      hWcls_lim' hmem_closed
  refine ⟨?_, ?_⟩
  · simpa [msmall] using hWcur_small
  · have hsec := ae_section_aestronglyMeasurable
      (S := T) (α := T × Ω) (F := ℝ)
      (m := (inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
      (m₀ := (inferInstance : MeasurableSpace T).prod (inferInstance : MeasurableSpace Ω))
      (μ := μ) (ν := μ.prod P) (f := ⇑WcurClass) (by simpa [msmall, mamb] using hWcur_small)
    simpa using hsec

/-- Extraction of a common subsequence along which all three section `L²` errors tend to zero. -/
private lemma slice_subsequence {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ}
    {FX : ℕ → T × Ω → ℝ} {FV : ℕ → T × Ω → Lp ℝ 2 μ}
    {FW : ℕ → T × (T × Ω) → ℝ}
    {Vseq : ℕ → T × Ω → Lp ℝ 2 μ} {Wseq : ℕ → T × (T × Ω) → ℝ}
    {Wcur : T × (T × Ω) → ℝ}
    (hFX_mem : ∀ n, MemLp (FX n) 2 (μ.prod P))
    (hFV_mem : ∀ n, MemLp (FV n) 2 (μ.prod P))
    (hFW_mem : ∀ n, MemLp (FW n) 2 (μ.prod (μ.prod P)))
    (hXconv : Tendsto (fun n ↦ eLpNorm (FX n) 2 (μ.prod P)) atTop (𝓝 0))
    (hVconv : Tendsto (fun n ↦ eLpNorm (FV n) 2 (μ.prod P)) atTop (𝓝 0))
    (hWconv : Tendsto (fun n ↦ eLpNorm (FW n) 2 (μ.prod (μ.prod P))) atTop (𝓝 0))
    (hgood_Wcur_sec : ∀ᵐ s ∂μ, MemLp (fun q : T × Ω ↦ Wcur (s, q)) 2 (μ.prod P))
    (hWcur_sec_asm : ∀ᵐ s ∂μ,
      AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
        (fun q : T × Ω ↦ Wcur (s, q)) (μ.prod P))
    (hsec_all : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ s0 : T,
      (fun t ↦ Wseq k (s0, (t, ω))) =ᵐ[μ] ⇑(Vseq k (s0, ω))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ᵐ ω ∂P, ∀ k : ℕ, ∀ s0 : T,
        (fun t ↦ Wseq k (s0, (t, ω))) =ᵐ[μ] ⇑(Vseq k (s0, ω))) ∧
      ∀ᵐ s ∂μ,
        Tendsto (fun k ↦ eLpNorm (fun ω : Ω ↦ FX (φ k) (s, ω)) 2 P) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ eLpNorm (fun ω : Ω ↦ FV (φ k) (s, ω)) 2 P) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ eLpNorm (fun q : T × Ω ↦ FW (φ k) (s, q)) 2 (μ.prod P))
          atTop (𝓝 0) ∧
        (∀ k, MemLp (fun ω : Ω ↦ FX (φ k) (s, ω)) 2 P) ∧
        (∀ k, MemLp (fun ω : Ω ↦ FV (φ k) (s, ω)) 2 P) ∧
        (∀ k, MemLp (fun q : T × Ω ↦ FW (φ k) (s, q)) 2 (μ.prod P)) ∧
        MemLp (fun q : T × Ω ↦ Wcur (s, q)) 2 (μ.prod P) ∧
        AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
          (fun q : T × Ω ↦ Wcur (s, q)) (μ.prod P) := by
  classical
  have hFX_int (n : ℕ) : Integrable (fun p : T × Ω ↦ ‖FX n p‖ ^ 2) (μ.prod P) :=
    (memLp_two_iff_integrable_sq_norm (hFX_mem n).aestronglyMeasurable).mp (hFX_mem n)
  have hFV_int (n : ℕ) : Integrable (fun p : T × Ω ↦ ‖FV n p‖ ^ 2) (μ.prod P) :=
    (memLp_two_iff_integrable_sq_norm (hFV_mem n).aestronglyMeasurable).mp (hFV_mem n)
  have hFW_int (n : ℕ) :
      Integrable (fun q : T × (T × Ω) ↦ ‖FW n q‖ ^ 2) (μ.prod (μ.prod P)) :=
    (memLp_two_iff_integrable_sq_norm (hFW_mem n).aestronglyMeasurable).mp (hFW_mem n)
  let a : ℕ → T → ℝ := fun n s ↦ ∫ ω, ‖FX n (s, ω)‖ ^ 2 ∂P
  let b : ℕ → T → ℝ := fun n s ↦ ∫ ω, ‖FV n (s, ω)‖ ^ 2 ∂P
  let d : ℕ → T → ℝ := fun n s ↦ ∫ q : T × Ω, ‖FW n (s, q)‖ ^ 2 ∂(μ.prod P)
  have ha_int (n : ℕ) : Integrable (a n) μ := (hFX_int n).integral_prod_left
  have hb_int (n : ℕ) : Integrable (b n) μ := (hFV_int n).integral_prod_left
  have hd_int (n : ℕ) : Integrable (d n) μ := (hFW_int n).integral_prod_left
  have ha_integral (n : ℕ) : ∫ s, a n s ∂μ = ∫ p : T × Ω, ‖FX n p‖ ^ 2 ∂(μ.prod P) :=
    (integral_prod (fun p : T × Ω ↦ ‖FX n p‖ ^ 2) (hFX_int n)).symm
  have hb_integral (n : ℕ) : ∫ s, b n s ∂μ = ∫ p : T × Ω, ‖FV n p‖ ^ 2 ∂(μ.prod P) :=
    (integral_prod (fun p : T × Ω ↦ ‖FV n p‖ ^ 2) (hFV_int n)).symm
  have hd_integral (n : ℕ) : ∫ s, d n s ∂μ =
      ∫ q : T × (T × Ω), ‖FW n q‖ ^ 2 ∂(μ.prod (μ.prod P)) :=
    (integral_prod (fun q : T × (T × Ω) ↦ ‖FW n q‖ ^ 2) (hFW_int n)).symm
  have ha_conv : Tendsto (fun n : ℕ ↦ ∫ s, a n s ∂μ) atTop (𝓝 0) := by
    simpa only [ha_integral] using
      (tendsto_integral_sq_norm_of_eLpNorm_two (f := FX) hFX_mem hXconv)
  have hb_conv : Tendsto (fun n : ℕ ↦ ∫ s, b n s ∂μ) atTop (𝓝 0) := by
    simpa only [hb_integral] using
      (tendsto_integral_sq_norm_of_eLpNorm_two (f := FV) hFV_mem hVconv)
  have hd_conv : Tendsto (fun n : ℕ ↦ ∫ s, d n s ∂μ) atTop (𝓝 0) := by
    simpa only [hd_integral] using
      (tendsto_integral_sq_norm_of_eLpNorm_two (f := FW) hFW_mem hWconv)
  have ha_nn (n : ℕ) (s : T) : 0 ≤ a n s :=
    integral_nonneg (show 0 ≤ (fun ω : Ω ↦ ‖FX n (s, ω)‖ ^ 2) from fun _ ↦ sq_nonneg _)
  have hb_nn (n : ℕ) (s : T) : 0 ≤ b n s :=
    integral_nonneg (show 0 ≤ (fun ω : Ω ↦ ‖FV n (s, ω)‖ ^ 2) from fun _ ↦ sq_nonneg _)
  have hd_nn (n : ℕ) (s : T) : 0 ≤ d n s :=
    integral_nonneg (show 0 ≤ (fun q : T × Ω ↦ ‖FW n (s, q)‖ ^ 2) from fun _ ↦ sq_nonneg _)
  let ε : ℕ → T → ℝ := fun n s ↦ a n s + b n s + d n s
  have hε_int (n : ℕ) : Integrable (ε n) μ :=
    ((ha_int n).add (hb_int n)).add (hd_int n)
  have hε_nn (n : ℕ) (s : T) : 0 ≤ ε n s := by
    dsimp [ε]
    linarith [ha_nn n s, hb_nn n s, hd_nn n s]
  have hε_conv : Tendsto (fun n : ℕ ↦ ∫ s, ε n s ∂μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (∫ s, a n s ∂μ + ∫ s, b n s ∂μ) + ∫ s, d n s ∂μ)
        atTop (𝓝 0) := by
      simpa using (ha_conv.add hb_conv).add hd_conv
    have hEq (n : ℕ) : ∫ s, ε n s ∂μ =
        (∫ s, a n s ∂μ + ∫ s, b n s ∂μ) + ∫ s, d n s ∂μ := by
      have h1 : Integrable (fun s : T ↦ a n s + b n s) μ := (ha_int n).add (hb_int n)
      dsimp [ε]
      calc
        ∫ s, a n s + b n s + d n s ∂μ
            = ∫ s, (fun s : T ↦ a n s + b n s) s + d n s ∂μ := rfl
        _ = ∫ s, (fun s : T ↦ a n s + b n s) s ∂μ + ∫ s, d n s ∂μ :=
            integral_add h1 (hd_int n)
        _ = (∫ s, a n s ∂μ + ∫ s, b n s ∂μ) + ∫ s, d n s ∂μ := by
            rw [integral_add (ha_int n) (hb_int n)]
    simpa only [hEq] using h1
  have hε_eLp_eq (n : ℕ) :
      eLpNorm (ε n) 1 μ = ENNReal.ofReal (∫ s, ε n s ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hε_int n).aestronglyMeasurable]
    have h2 : ∀ s : T, ‖ε n s‖ₑ = ENNReal.ofReal (ε n s) := by
      intro s
      exact Real.enorm_eq_ofReal (hε_nn n s)
    simp_rw [h2]
    rw [← ofReal_integral_eq_lintegral_ofReal (hε_int n) (Eventually.of_forall (hε_nn n))]
  have hε_eLp : Tendsto (fun n : ℕ ↦ eLpNorm (ε n) 1 μ) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hε_conv
    simpa [Function.comp_def, hε_eLp_eq] using h
  have hε_meas : TendstoInMeasure μ ε atTop (0 : T → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by norm_num) (by simpa using hε_eLp)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hε_meas.exists_seq_tendsto_ae
  have hφ_abc_ae : ∀ᵐ s ∂μ,
      Tendsto (fun k ↦ a (φ k) s) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ b (φ k) s) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ d (φ k) s) atTop (𝓝 0) := by
    filter_upwards [hφ_ae] with s hs
    refine ⟨?_, ?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
        (fun k ↦ ha_nn (φ k) s) (fun k ↦ ?_)
      dsimp [ε]
      linarith [hb_nn (φ k) s, hd_nn (φ k) s]
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
        (fun k ↦ hb_nn (φ k) s) (fun k ↦ ?_)
      dsimp [ε]
      linarith [ha_nn (φ k) s, hd_nn (φ k) s]
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
        (fun k ↦ hd_nn (φ k) s) (fun k ↦ ?_)
      dsimp [ε]
      linarith [ha_nn (φ k) s, hb_nn (φ k) s]
  have hgood_X_sec : ∀ᵐ s ∂μ,
      ∀ n : ℕ, MemLp (fun ω : Ω ↦ FX n (s, ω)) 2 P :=
    ae_all_iff.2 (fun n ↦ section_memLp_ae (μ := μ) (ν := P) (hFX_mem n))
  have hgood_V_sec : ∀ᵐ s ∂μ,
      ∀ n : ℕ, MemLp (fun ω : Ω ↦ FV n (s, ω)) 2 P :=
    ae_all_iff.2 (fun n ↦ section_memLp_ae (μ := μ) (ν := P) (hFV_mem n))
  have hgood_W_sec : ∀ᵐ s ∂μ,
      ∀ n : ℕ, MemLp (fun q : T × Ω ↦ FW n (s, q)) 2 (μ.prod P) :=
    ae_all_iff.2 (fun n ↦ section_memLp_ae (μ := μ) (ν := μ.prod P) (hFW_mem n))
  have hgood_sec_tend : ∀ᵐ s ∂μ,
      Tendsto (fun k ↦ eLpNorm (fun ω : Ω ↦ FX (φ k) (s, ω)) 2 P) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun ω : Ω ↦ FV (φ k) (s, ω)) 2 P) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun q : T × Ω ↦ FW (φ k) (s, q)) 2 (μ.prod P))
        atTop (𝓝 0) := by
    filter_upwards [hφ_abc_ae, hgood_X_sec, hgood_V_sec, hgood_W_sec] with s habc hXsec hVsec hWsec
    refine ⟨?_, ?_, ?_⟩
    · exact tendsto_eLpNorm_two_of_tendsto_integral_sq
        (f := fun k ω ↦ FX (φ k) (s, ω)) (fun k ↦ hXsec (φ k)) habc.1
    · exact tendsto_eLpNorm_two_of_tendsto_integral_sq
        (f := fun k ω ↦ FV (φ k) (s, ω)) (fun k ↦ hVsec (φ k)) habc.2.1
    · exact tendsto_eLpNorm_two_of_tendsto_integral_sq
        (f := fun k (q : T × Ω) ↦ FW (φ k) (s, q)) (fun k ↦ hWsec (φ k)) habc.2.2
  refine ⟨φ, hφ_mono, ae_all_iff.2 hsec_all, ?_⟩
  filter_upwards [hgood_sec_tend, hgood_X_sec, hgood_V_sec, hgood_W_sec,
    hgood_Wcur_sec, hWcur_sec_asm] with s hten hXsec hVsec hWsec hWcurmem hWcurasm
  exact ⟨hten.1, hten.2.1, hten.2.2, fun k ↦ hXsec (φ k), fun k ↦ hVsec (φ k),
    fun k ↦ hWsec (φ k), hWcurmem, hWcurasm⟩

/-- Slice a completed Hilbert-valued derivative of an `L²(μ)`-valued random element into a two-time
Malliavin Sobolev process. -/
theorem TensorSections.slice {Ω : Type*} {T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Lp ℝ 2 μ → Ω → ℝ} (hz : IsIsonormal ζ P) (hm : ∀ h, Measurable (ζ h))
    {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} (hx : IsLpProcessVersion ζ P X Y)
    (hy : ∃ Z, HasMalliavinDerivativeHilbertValued ζ P 2 Y Z) :
    ∃ W, MemMalliavinSobolevProcess ζ P X Y W := by
  classical
  obtain ⟨Z, hYmem, hZmem, hrest⟩ := hy
  obtain ⟨Ys, Ws, hWsmooth, hYlim, hZlim⟩ := hrest
  have hpres : ∀ n : ℕ, ∃ (N : ℕ) (ξ : Fin N → Ω → ℝ) (U : Fin N → Ω → Lp ℝ 2 μ)
      (k : Fin N → Lp ℝ 2 μ),
      (∀ i, IsSmoothCylinderDerivative ζ (ξ i) (U i)) ∧
        Ys n = (fun ω ↦ ∑ i, ξ i ω • k i) ∧
        Ws n = (fun ω ↦ ∑ i, ((U i ω ⊗ₜ[ℝ] k i : Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) :
          UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ))) := by
    intro n
    simpa [IsSmoothHilbertValuedDerivative] using hWsmooth n
  choose N ξ U k hpres using hpres
  have hξU (n : ℕ) : ∀ i : Fin (N n), IsSmoothCylinderDerivative ζ (ξ n i) (U n i) :=
    fun i ↦ (hpres n).1 i
  have hYpres (n : ℕ) : Ys n = (fun ω ↦ ∑ i, ξ n i ω • k n i) := (hpres n).2.1
  have hWpres (n : ℕ) : Ws n = (fun ω ↦ ∑ i, ((U n i ω ⊗ₜ[ℝ] k n i :
      Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) : UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ))) :=
    (hpres n).2.2
  have hHderiv (n : ℕ) (i : Fin (N n)) : HasMalliavinDerivative ζ P 2 (ξ n i) (U n i) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hz
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hξU n i)
  have hUmem (n : ℕ) (i : Fin (N n)) : MemGaussianLp ζ (U n i) 2 P := (hHderiv n i).2.1
  let u : (n : ℕ) → Fin (N n) → T → Ω → ℝ := fun n i ↦
    Classical.choose (ProcessRealization.realize (ζ := ζ) (μ := μ) (P := P) hm (hUmem n i))
  have hu (n : ℕ) (i : Fin (N n)) : IsLpProcessVersion ζ P (u n i) (U n i) :=
    Classical.choose_spec (ProcessRealization.realize (ζ := ζ) (μ := μ) (P := P) hm (hUmem n i))
  let kfun : (n : ℕ) → Fin (N n) → T → ℝ := fun n i ↦
    (Lp.aestronglyMeasurable (k n i)).mk (k n i)
  have hkfun_sm (n : ℕ) (i : Fin (N n)) : StronglyMeasurable (kfun n i) :=
    (Lp.aestronglyMeasurable (k n i)).stronglyMeasurable_mk
  have hkfun_ae (n : ℕ) (i : Fin (N n)) : (k n i : T → ℝ) =ᵐ[μ] kfun n i :=
    (Lp.aestronglyMeasurable (k n i)).ae_eq_mk
  let Xseq : ℕ → T × Ω → ℝ := fun n p ↦
    ∑ i ∈ (Finset.univ : Finset (Fin (N n))), kfun n i p.1 * ξ n i p.2
  let Vseq : ℕ → T × Ω → Lp ℝ 2 μ := fun n ↦
    familyV (Finset.univ : Finset (Fin (N n))) μ (kfun n) (fun i ↦ U n i)
  let Wseq : ℕ → T × (T × Ω) → ℝ := fun n ↦
    familyWcur (Finset.univ : Finset (Fin (N n))) (kfun n) (fun i ↦ u n i)
  let Zseq : ℕ → Ω → UniformSpace.Completion (Lp ℝ 2 μ ⊗[ℝ] Lp ℝ 2 μ) := fun n ↦
    familyZ (Finset.univ : Finset (Fin (N n))) μ (k n) (fun i ↦ U n i)
  let Xunc : T × Ω → ℝ := Function.uncurry X
  have hXver (n : ℕ) : IsLpProcessVersion ζ P (fun t ω ↦ Xseq n (t, ω)) (Ys n) := by
    have h := familyX_isLpProcessVersion (s := Finset.univ) (k := k n) (c := kfun n)
      (hξ := fun i ↦ (hHderiv n i).1) (hkfun_sm n) (hkfun_ae n)
    simpa [Xseq, hYpres n] using h
  have hVfam (n : ℕ) := familyV_memLp_eLpNorm (s := Finset.univ) (k := k n) (c := kfun n)
    (U := fun i ↦ U n i) (hc := hkfun_sm n) (hk := hkfun_ae n) (hU := fun i ↦ hUmem n i)
  have hVn_mem (n : ℕ) : MemLp (Vseq n) 2 (μ.prod P) := (hVfam n).1
  have hVn_asm (n : ℕ) : AEStronglyMeasurable (Vseq n) (μ.prod P) := (hVfam n).2.1
  have hVn_eLp (n : ℕ) : eLpNorm (Vseq n) 2 (μ.prod P) = eLpNorm (Zseq n) 2 P :=
    (hVfam n).2.2.2
  have hWfam (n : ℕ) := familyWcur_memLp_eLpNorm (s := Finset.univ) (k := k n) (c := kfun n)
    (U := fun i ↦ U n i) (u := fun i ↦ u n i) (hc := hkfun_sm n) (hk := hkfun_ae n)
    (hU := fun i ↦ hUmem n i) (hu := fun i ↦ hu n i)
  have hWn_mem (n : ℕ) : MemLp (Wseq n) 2 (μ.prod (μ.prod P)) := (hWfam n).1
  have hWn_asm (n : ℕ) : AEStronglyMeasurable (Wseq n) (μ.prod (μ.prod P)) := (hWfam n).2.1
  have hWn_eLp (n : ℕ) : eLpNorm (Wseq n) 2 (μ.prod (μ.prod P)) =
      eLpNorm (Vseq n) 2 (μ.prod P) := (hWfam n).2.2
  have hZn_eq (n : ℕ) : Zseq n = Ws n := by
    funext ω
    simp only [Zseq, familyZ]
    rw [hWpres n]
  obtain ⟨VClass, WcurClass, hVconv, hWconv⟩ :=
    slice_VW_limits (N := N) (k := k) (kfun := kfun) (U := U) (u := u)
      (Vseq := Vseq) (Wseq := Wseq) (Zseq := Zseq) (Ws := Ws) (Z := Z)
      hVn_mem hWn_mem (by intro n; rfl) (by intro n; rfl) (by intro n; rfl)
      hkfun_sm hkfun_ae hUmem hu hZn_eq hZlim
  let Vfun : T × Ω → Lp ℝ 2 μ := ⇑VClass
  let Wcur : T × (T × Ω) → ℝ := ⇑WcurClass
  have hWcur_small_result := slice_Wcur_small_measurable (ζ := ζ) hm
    (N := N) (kfun := kfun) (U := U) (u := u) (Wseq := Wseq) WcurClass
    hWn_mem (by intro n; rfl) hkfun_sm hu hWconv
  have hgood_Wcur_sec : ∀ᵐ s ∂μ,
      MemLp (fun q : T × Ω ↦ Wcur (s, q)) 2 (μ.prod P) :=
    section_memLp_ae (μ := μ) (ν := μ.prod P) (Lp.memLp WcurClass)
  have hWcur_sec_asm : ∀ᵐ s ∂μ,
      AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
        (fun q : T × Ω ↦ Wcur (s, q)) (μ.prod P) := hWcur_small_result.2
  let Xdif : ℕ → T × Ω → ℝ := fun n p ↦ Xseq n p - Xunc p
  let Vdif : ℕ → T × Ω → Lp ℝ 2 μ := fun n p ↦ Vseq n p - Vfun p
  let Wdif : ℕ → T × (T × Ω) → ℝ := fun n q ↦ Wseq n q - Wcur q
  have hXdiff_eLp (n : ℕ) : eLpNorm (Xdif n) 2 (μ.prod P) =
      eLpNorm (fun ω : Ω ↦ Ys n ω - Y ω) 2 P := by
    have h := ProcessRealization.norm_sub (hXver n) hx
    rw [show (Function.uncurry (fun t ω ↦ Xseq n (t, ω)) - Function.uncurry X) = Xdif n from by
      funext p; simp [Function.uncurry, Xunc, Xdif]] at h
    have hfun : (fun ω : Ω ↦ Ys n ω - Y ω) = (Ys n - Y) := by
      funext ω; rfl
    rw [hfun]
    exact h
  have hXconv : Tendsto (fun n : ℕ ↦ eLpNorm (Xdif n) 2 (μ.prod P)) atTop (𝓝 0) := by
    simpa only [hXdiff_eLp] using hYlim
  have hXdiff_mem (n : ℕ) : MemLp (Xdif n) 2 (μ.prod P) := by
    have h := (hXver n).1.sub hx.1
    rw [show (Function.uncurry (fun t ω ↦ Xseq n (t, ω)) - Function.uncurry X) = Xdif n from by
      funext p; simp [Function.uncurry, Xunc, Xdif]] at h
    exact h
  have hVdiff_mem (n : ℕ) : MemLp (Vdif n) 2 (μ.prod P) :=
    (hVn_mem n).sub (Lp.memLp VClass)
  have hWdiff_mem (n : ℕ) : MemLp (Wdif n) 2 (μ.prod (μ.prod P)) :=
    (hWn_mem n).sub (Lp.memLp WcurClass)
  have hVconv' : Tendsto (fun n : ℕ ↦ eLpNorm (Vdif n) 2 (μ.prod P)) atTop (𝓝 0) := by
    simpa [Vdif] using hVconv
  have hWconv' : Tendsto (fun n : ℕ ↦ eLpNorm (Wdif n) 2 (μ.prod (μ.prod P))) atTop (𝓝 0) := by
    simpa [Wdif] using hWconv
  have hsec_all (k : ℕ) : ∀ᵐ ω ∂P, ∀ s0 : T,
      (fun t ↦ Wseq k (s0, (t, ω))) =ᵐ[μ] ⇑(Vseq k (s0, ω)) := by
    have h := familyWcur_section_eq (s := Finset.univ) (U := fun i ↦ U k i)
      (c := kfun k) (u := fun i ↦ u k i) (hu := fun i ↦ hu k i)
    simpa [Wseq, Vseq, familyWcur, familyV] using h
  obtain ⟨φ, hφ_mono, hsec_allω, hgood_all⟩ :=
    slice_subsequence (ζ := ζ) (FX := Xdif) (FV := Vdif) (FW := Wdif)
      (Vseq := Vseq) (Wseq := Wseq) (Wcur := Wcur)
      hXdiff_mem hVdiff_mem hWdiff_mem hXconv hVconv' hWconv' hgood_Wcur_sec hWcur_sec_asm hsec_all
  let W : T → T → Ω → ℝ := fun t s ω => Wcur (s, (t, ω))
  have hgood_deriv_all :
      ∀ᵐ s ∂μ, HasMalliavinDerivativeProcess ζ P (X s) (fun t ↦ W t s) := by
    filter_upwards [hgood_all] with s hs
    obtain ⟨hXtend, hVtend, hWtend, hXsec, hVsec, hWsec, hWcurmem, hWcurasm⟩ := hs
    have hseq_deriv (n : ℕ) : HasMalliavinDerivative ζ P 2
        (fun ω ↦ Xseq n (s, ω)) (fun ω ↦ Vseq n (s, ω)) := by
      have hlin := hasMalliavinDerivative_finset_linear (s := Finset.univ) hz hm
        (c := fun i ↦ kfun n i s) (ξ := ξ n) (U := fun i ↦ U n i)
        (fun i _ ↦ hHderiv n i)
      simpa [Xseq, Vseq, familyV] using hlin
    have hXtend' : Tendsto (fun k ↦ eLpNorm (fun ω : Ω ↦ Xseq (φ k) (s, ω) - X s ω) 2 P)
        atTop (𝓝 0) := by
      simpa [Xdif, Xunc, Function.uncurry] using hXtend
    have hVtend' : Tendsto (fun k ↦ eLpNorm (fun ω : Ω ↦ Vseq (φ k) (s, ω) - Vfun (s, ω)) 2 P)
        atTop (𝓝 0) := by
      simpa [Vdif] using hVtend
    have hWtend' : Tendsto (fun k ↦ eLpNorm
        (fun q : T × Ω ↦ Wseq (φ k) (s, q) - Wcur (s, q)) 2 (μ.prod P)) atTop (𝓝 0) := by
      simpa [Wdif] using hWtend
    have hVsec' : ∀ k, MemLp (fun ω : Ω ↦ Vseq (φ k) (s, ω) - Vfun (s, ω)) 2 P :=
      fun k ↦ by simpa [Vdif] using hVsec k
    have hWsec' : ∀ k, MemLp (fun q : T × Ω ↦ Wseq (φ k) (s, q) - Wcur (s, q)) 2 (μ.prod P) :=
      fun k ↦ by simpa [Wdif] using hWsec k
    have hder := slice_section_derivative (ζ := ζ) hm s φ hseq_deriv hXtend' hVtend' hWtend'
      hVsec' hWsec' hWcurmem hWcurasm hsec_allω
    simpa [W] using hder
  have hWmem : MemLp (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2) 2 ((μ.prod μ).prod P) := by
    have he := measurePreserving_timeCurryEquiv (T := T) (Ω := Ω) (μ := μ) (P := P)
    have hcomp : MemLp ((⇑WcurClass) ∘ (timeCurryEquiv T Ω)) 2 ((μ.prod μ).prod P) :=
      (Lp.memLp WcurClass).comp_measurePreserving he
    have hEq : (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2) =
        (⇑WcurClass) ∘ (timeCurryEquiv T Ω) := by
      funext p
      simp [W, Wcur, timeCurryEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc,
        MeasurableEquiv.prodComm]
    rwa [hEq]
  have hWsmall :
      AEStronglyMeasurable[((inferInstance : MeasurableSpace (T × T)).prod (processMeasurableSpace ζ))]
        (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2) ((μ.prod μ).prod P) := by
    obtain ⟨g, hg_sm, hg_ae⟩ := hWcur_small_result.1
    let esmall := @timeCurryEquiv T Ω (inferInstance) (processMeasurableSpace ζ)
    have hg'_sm : @StronglyMeasurable ((T × T) × Ω) ℝ _
        ((inferInstance : MeasurableSpace (T × T)).prod (processMeasurableSpace ζ))
        (fun p : (T × T) × Ω ↦ g (timeCurryEquiv T Ω p)) :=
      @MeasureTheory.StronglyMeasurable.comp_measurable _ _ _ _
        ((inferInstance : MeasurableSpace T).prod
          ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)))
        ((inferInstance : MeasurableSpace (T × T)).prod (processMeasurableSpace ζ))
        g esmall hg_sm (@MeasurableEquiv.measurable _ _
          ((inferInstance : MeasurableSpace (T × T)).prod (processMeasurableSpace ζ))
          ((inferInstance : MeasurableSpace T).prod
            ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))) esmall)
    refine ⟨fun p : (T × T) × Ω ↦ g (timeCurryEquiv T Ω p), hg'_sm, ?_⟩
    have hcomp_ae := (measurePreserving_timeCurryEquiv (T := T) (Ω := Ω) (μ := μ) (P := P)).quasiMeasurePreserving.ae_eq_comp hg_ae
    have hEq1 : (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2) =
        (⇑WcurClass) ∘ (timeCurryEquiv T Ω) := by
      funext p
      simp [W, Wcur, timeCurryEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc,
        MeasurableEquiv.prodComm]
    have hEq2 : (fun p : (T × T) × Ω ↦ g (timeCurryEquiv T Ω p)) =
        g ∘ (timeCurryEquiv T Ω) := by
      funext p
      congr 1
    rw [hEq1, hEq2]
    exact hcomp_ae
  exact ⟨W, hx, hWmem, hWsmall, hgood_deriv_all⟩

end

end Kallenberg.Internal.MalliavinCalculus
