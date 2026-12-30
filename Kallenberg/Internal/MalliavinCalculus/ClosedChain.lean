/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
public import Kallenberg.Internal.MalliavinCalculus.SmoothCore
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Auxiliary results: Passing the smooth chain rule to limits

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- [kallenberg2021], Lemma 21.5: the chain rule on the closed derivative graph. -/
theorem hasMalliavinDerivative_chain_rule {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {n : ℕ} {ξ : Fin n → Ω → ℝ} {U : Fin n → Ω → H} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hfb : ∃ C : ℝ, ∀ i x, ‖partialDeriv i f x‖ ≤ C)
    (hξ : ∀ i, HasMalliavinDerivative ζ P p (ξ i) (U i)) :
    HasMalliavinDerivative ζ P p (fun ω ↦ f (fun i ↦ ξ i ω))
      (fun ω ↦ ∑ i, partialDeriv i f (fun j ↦ ξ j ω) • U i ω) := by
  classical
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨L, hLip, -⟩ := CylinderComposition.bound hf.differentiable_one ⟨C, hC⟩
  have hpartial_cont (i : Fin n) : Continuous (partialDeriv i f) := by
    change Continuous fun z ↦ fderiv ℝ f z (Pi.single i 1)
    exact (contDiff_one_iff_fderiv.mp hf).2.clm_apply continuous_const
  choose X V hXsmooth hXlim hVlim using fun i ↦ (hξ i).2.2
  have hXV (i : Fin n) (k : ℕ) : HasMalliavinDerivative ζ P p (X i k) (V i k) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ hp_top (hXsmooth i k)
  let E : ℕ → Ω → ℝ := fun k w ↦ ∑ i, ‖X i k w - ξ i w‖
  have hEbound (k : ℕ) : eLpNorm (E k) p P ≤
      ∑ i, eLpNorm (fun w ↦ X i k w - ξ i w) p P := by
    calc
      eLpNorm (E k) p P ≤ ∑ i, eLpNorm (fun w ↦ ‖X i k w - ξ i w‖) p P := by
        simpa only [E, Finset.sum_fn] using
          (eLpNorm_sum_le (μ := P) (p := p) (s := Finset.univ)
            (f := fun i w ↦ ‖X i k w - ξ i w‖) hp)
      _ = ∑ i, eLpNorm (fun w ↦ X i k w - ξ i w) p P := by
        apply Finset.sum_congr rfl
        intro i _hi
        exact eLpNorm_norm _ ((hXV i k).1.1.sub (hξ i).1.1).aestronglyMeasurable
  have hElim : Tendsto (fun k ↦ eLpNorm (E k) p P) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦ ∑ i, eLpNorm (fun w ↦ X i k w - ξ i w) p P)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _hi ↦ hXlim i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) hEbound
  have hEmeasure : TendstoInMeasure P E atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le hp).ne' (by simpa using hElim)
  obtain ⟨φ, hφ, hφae⟩ := hEmeasure.exists_seq_tendsto_ae
  have hXae (i : Fin n) : ∀ᵐ w ∂P,
      Tendsto (fun k ↦ X i (φ k) w) atTop (𝓝 (ξ i w)) := by
    filter_upwards [hφae] with w hw
    apply tendsto_iff_norm_sub_tendsto_zero.2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
    · exact fun _ ↦ norm_nonneg _
    · intro k
      exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (X j (φ k) w - ξ j w))
        (Finset.mem_univ i)
  let Y : ℕ → Ω → ℝ := fun k w ↦ f (fun i ↦ X i k w)
  let Z : ℕ → Ω → H := fun k w ↦ ∑ i, partialDeriv i f (fun j ↦ X j k w) • V i k w
  have hYZ (k : ℕ) : HasMalliavinDerivative ζ P p (Y k) (Z k) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ hp_top
      (CylinderComposition.compose hf ⟨C, hC⟩ (fun i ↦ hXsmooth i k))
  have hYbound (k : ℕ) : eLpNorm (fun w ↦ Y k w - f (fun i ↦ ξ i w)) p P ≤
      ENNReal.ofReal (L : ℝ) * eLpNorm (E k) p P := by
    have hmeas : AEStronglyMeasurable (fun w ↦ Y k w - f (fun i ↦ ξ i w)) P := by
      apply AEStronglyMeasurable.sub (hYZ k).1.1.aestronglyMeasurable
      exact (hf.continuous.measurable.comp_aemeasurable
        (AEMeasurable.of_eval (fun i ↦ (hξ i).1.1.aestronglyMeasurable.aemeasurable))).aestronglyMeasurable
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas
    filter_upwards with w
    have htuple : ‖(fun i ↦ X i k w) - (fun i ↦ ξ i w)‖ ≤ E k w := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (X i k w - ξ i w))).2
      intro i
      exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (X j k w - ξ j w)) (Finset.mem_univ i)
    calc
      ‖Y k w - f (fun i ↦ ξ i w)‖ = dist (f (fun i ↦ X i k w)) (f (fun i ↦ ξ i w)) := by
        rw [dist_eq_norm]
      _ ≤ (L : ℝ) * dist (fun i ↦ X i k w) (fun i ↦ ξ i w) := hLip.dist_le_mul _ _
      _ = (L : ℝ) * ‖(fun i ↦ X i k w) - (fun i ↦ ξ i w)‖ := by rw [dist_eq_norm]
      _ ≤ (L : ℝ) * E k w := mul_le_mul_of_nonneg_left htuple L.coe_nonneg
      _ = (L : ℝ) * ‖E k w‖ := by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (X i k w - ξ i w))]
  have hYlim : Tendsto (fun k ↦ eLpNorm (fun w ↦ Y k w - f (fun i ↦ ξ i w)) p P)
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ ENNReal.ofReal (L : ℝ) * eLpNorm (E k) p P) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_coe_nnreal, mul_zero] using
        ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L : ℝ)) hElim
          (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ ↦ zero_le) hYbound
  let A : Fin n → ℕ → Ω → H := fun i k w ↦
    partialDeriv i f (fun j ↦ X j k w) • (V i k w - U i w)
  let B : Fin n → ℕ → Ω → H := fun i k w ↦
    (partialDeriv i f (fun j ↦ X j k w) - partialDeriv i f (fun j ↦ ξ j w)) • U i w
  have hAmeas (i : Fin n) (k : ℕ) : AEStronglyMeasurable (A i k) P := by
    have htuple : AEMeasurable (fun w j ↦ X j k w) P :=
      AEMeasurable.of_eval (fun j ↦ (hXV j k).1.1.aestronglyMeasurable.aemeasurable)
    exact (((hpartial_cont i).measurable.comp_aemeasurable htuple).aestronglyMeasurable).smul
      ((hXV i k).2.1.1.sub (hξ i).2.1.1).aestronglyMeasurable
  have hAbound (i : Fin n) (k : ℕ) : eLpNorm (A i k) p P ≤
      ENNReal.ofReal |C| * eLpNorm (fun w ↦ V i k w - U i w) p P := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hAmeas i k)
    filter_upwards with w
    calc
      ‖A i k w‖ = |partialDeriv i f (fun j ↦ X j k w)| * ‖V i k w - U i w‖ := by
        simp only [A, norm_smul, Real.norm_eq_abs]
      _ ≤ |C| * ‖V i k w - U i w‖ :=
        mul_le_mul_of_nonneg_right ((hC i _).trans (le_abs_self C)) (norm_nonneg _)
  have hAlim (i : Fin n) : Tendsto (fun k ↦ eLpNorm (A i k) p P) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ ENNReal.ofReal |C| *
        eLpNorm (fun w ↦ V i k w - U i w) p P) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hVlim i) (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ ↦ zero_le) (hAbound i)
  have hBmeas (i : Fin n) (k : ℕ) : AEStronglyMeasurable (B i k) P := by
    have hXtuple : AEMeasurable (fun w j ↦ X j k w) P :=
      AEMeasurable.of_eval (fun j ↦ (hXV j k).1.1.aestronglyMeasurable.aemeasurable)
    have hξtuple : AEMeasurable (fun w j ↦ ξ j w) P :=
      AEMeasurable.of_eval (fun j ↦ (hξ j).1.1.aestronglyMeasurable.aemeasurable)
    exact ((((hpartial_cont i).measurable.comp_aemeasurable hXtuple).aestronglyMeasurable).sub
      (((hpartial_cont i).measurable.comp_aemeasurable hξtuple).aestronglyMeasurable)).smul
        (hξ i).2.1.1.aestronglyMeasurable
  have hBmajor (i : Fin n) : MemLp (fun w ↦ 2 * |C| * ‖U i w‖) p P :=
    (hξ i).2.1.1.norm.const_mul _
  have hBbound (i : Fin n) (k : ℕ) (w : Ω) : ‖B i k w‖ ≤ 2 * |C| * ‖U i w‖ := by
    calc
      ‖B i k w‖ = ‖partialDeriv i f (fun j ↦ X j k w) - partialDeriv i f (fun j ↦ ξ j w)‖ *
          ‖U i w‖ := by simp only [B, norm_smul]
      _ ≤ (‖partialDeriv i f (fun j ↦ X j k w)‖ +
          ‖partialDeriv i f (fun j ↦ ξ j w)‖) * ‖U i w‖ :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ (|C| + |C|) * ‖U i w‖ := by
        gcongr
        · exact (hC i _).trans (le_abs_self C)
        · exact (hC i _).trans (le_abs_self C)
      _ = 2 * |C| * ‖U i w‖ := by ring
  have hXae_all : ∀ᵐ w ∂P, ∀ i, Tendsto (fun k ↦ X i (φ k) w) atTop (𝓝 (ξ i w)) :=
    ae_all_iff.mpr hXae
  have hBlim (i : Fin n) : Tendsto (fun k ↦ eLpNorm (B i (φ k)) p P) atTop (𝓝 0) := by
    have hpoint : ∀ᵐ w ∂P, Tendsto (fun k ↦ B i (φ k) w) atTop (𝓝 0) := by
      filter_upwards [hXae_all] with w hw
      have htuple : Tendsto (fun k j ↦ X j (φ k) w) atTop (𝓝 (fun j ↦ ξ j w)) :=
        tendsto_pi_nhds.2 hw
      have hcoef : Tendsto
          (fun k ↦ partialDeriv i f (fun j ↦ X j (φ k) w) - partialDeriv i f (fun j ↦ ξ j w))
          atTop (𝓝 0) := by
        have hlim := ((hpartial_cont i).continuousAt.tendsto.comp htuple).sub
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ partialDeriv i f (fun j ↦ ξ j w)) atTop
            (𝓝 (partialDeriv i f (fun j ↦ ξ j w))))
        simpa only [Function.comp_apply, sub_self] using hlim
      simpa only [B, zero_smul] using hcoef.smul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ U i w) atTop (𝓝 (U i w)))
    simpa only [show (fun _ : Ω ↦ (0 : H)) = 0 from rfl, sub_zero] using
      GraphLimits.dominated hp hp_top (fun k ↦ hBmeas i (φ k)) (hBmajor i)
        (fun k ↦ Eventually.of_forall (hBbound i (φ k))) hpoint
  have hdecomp (k : ℕ) : (fun w ↦ Z k w - ∑ i, partialDeriv i f (fun j ↦ ξ j w) • U i w) =
      ∑ i, (A i k + B i k) := by
    funext w
    simp only [Z, A, B, Pi.add_apply, Finset.sum_fn, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [smul_sub, sub_smul]
    abel
  have hZbound (k : ℕ) :
      eLpNorm (fun w ↦ Z k w - ∑ i, partialDeriv i f (fun j ↦ ξ j w) • U i w) p P ≤
        ∑ i, (eLpNorm (A i k) p P + eLpNorm (B i k) p P) := by
    rw [hdecomp]
    calc
      eLpNorm (∑ i, (A i k + B i k)) p P ≤ ∑ i, eLpNorm (A i k + B i k) p P :=
        eLpNorm_sum_le hp
      _ ≤ ∑ i, (eLpNorm (A i k) p P + eLpNorm (B i k) p P) := by
        apply Finset.sum_le_sum
        intro i _hi
        exact eLpNorm_add_le hp
  have hZlim : Tendsto
      (fun k ↦ eLpNorm (fun w ↦ Z (φ k) w - ∑ i, partialDeriv i f (fun j ↦ ξ j w) • U i w) p P)
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦ ∑ i, (eLpNorm (A i (φ k)) p P + eLpNorm (B i (φ k)) p P))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _hi ↦
        ((hAlim i).comp hφ.tendsto_atTop).add (hBlim i))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) (fun k ↦ hZbound (φ k))
  exact SmoothCore.closed hζm hp hp_top (fun k ↦ Y (φ k)) (fun k ↦ Z (φ k)) _ _
    (fun k ↦ hYZ (φ k)) (hYlim.comp hφ.tendsto_atTop) hZlim

/-- The one-variable form of the chain rule on the closed derivative graph. -/
theorem ClosedChain.unary {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {X : Ω → ℝ} {U : Ω → H} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hgb : ∃ C : ℝ, ∀ x, |deriv g x| ≤ C)
    (hX : HasMalliavinDerivative ζ P p X U) :
    HasMalliavinDerivative ζ P p (g ∘ X) (fun w ↦ deriv g (X w) • U w) := by
  let f : (Fin 1 → ℝ) → ℝ := fun z ↦ g (z 0)
  have hf : ContDiff ℝ 1 f := hg.comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)
  have hpartial (i : Fin 1) (z : Fin 1 → ℝ) : partialDeriv i f z = deriv g (z 0) := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [partialDeriv]
    change fderiv ℝ (g ∘ (fun z : Fin 1 → ℝ ↦ z 0)) z (Pi.single 0 1) = _
    rw [fderiv_comp z hg.differentiable_one.differentiableAt
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) z).differentiableAt]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) z).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
    rfl
  obtain ⟨C, hC⟩ := hgb
  have hfb : ∃ C : ℝ, ∀ i z, ‖partialDeriv i f z‖ ≤ C := by
    refine ⟨C, fun i z ↦ ?_⟩
    rw [hpartial, Real.norm_eq_abs]
    exact hC (z 0)
  change HasMalliavinDerivative ζ P p (fun w ↦ g (X w)) (fun w ↦ deriv g (X w) • U w)
  simpa only [f, Fin.sum_univ_one, hpartial] using
    (hasMalliavinDerivative_chain_rule hζ hζm hp hp_top (ξ := fun _ : Fin 1 ↦ X)
      (U := fun _ : Fin 1 ↦ U) hf hfb (fun _ ↦ hX))

/-- The zero and two-scalar-combination clauses of the closed linear derivative relation. -/
theorem ClosedChain.linear {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    HasMalliavinDerivative ζ P p (0 : Ω → ℝ) (0 : Ω → H) ∧
      ∀ a b ξ η U V, HasMalliavinDerivative ζ P p ξ U → HasMalliavinDerivative ζ P p η V →
        HasMalliavinDerivative ζ P p (fun w ↦ a * ξ w + b * η w)
          (fun w ↦ a • U w + b • V w) := by
  constructor
  · have hzero := hasMalliavinDerivative_chain_rule hζ hζm hp hp_top (n := 0)
      (ξ := fun i ↦ Fin.elim0 i) (U := fun i ↦ Fin.elim0 i)
      (f := fun _ : Fin 0 → ℝ ↦ (0 : ℝ)) contDiff_const
      ⟨0, fun i ↦ Fin.elim0 i⟩ (fun i ↦ Fin.elim0 i)
    convert hzero using 1
    ext w
    simp
  · intro a b ξ η U V hξ hη
    let f : (Fin 2 → ℝ) → ℝ := fun z ↦ a * z 0 + b * z 1
    have hf : ContDiff ℝ 1 f :=
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)).add
        (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1))
    have hfderiv (z : Fin 2 → ℝ) : fderiv ℝ f z =
        a • ContinuousLinearMap.proj 0 + b • ContinuousLinearMap.proj 1 := by
      change fderiv ℝ ((fun z : Fin 2 → ℝ ↦ a * z 0) + (fun z ↦ b * z 1)) z = _
      exact (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) z).const_mul a).add
        ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z).const_mul b)).fderiv
    have hpartial (i : Fin 2) (z : Fin 2 → ℝ) :
        partialDeriv i f z = if i = 0 then a else b := by
      fin_cases i <;> simp [partialDeriv, hfderiv]
    have hfb : ∃ C : ℝ, ∀ i z, ‖partialDeriv i f z‖ ≤ C := by
      refine ⟨|a| + |b|, fun i z ↦ ?_⟩
      rw [hpartial]
      fin_cases i <;> simp
    have hpair : ∀ i, HasMalliavinDerivative ζ P p (![ξ, η] i) (![U, V] i) := by
      intro i
      fin_cases i <;> assumption
    simpa [f, hpartial] using
      (hasMalliavinDerivative_chain_rule hζ hζm hp hp_top hf hfb hpair)

end

end Kallenberg.Internal.MalliavinCalculus
