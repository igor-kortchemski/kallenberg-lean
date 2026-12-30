/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.SeparateRotatableRepresentation
public import Kallenberg.Internal.Exchangeability.RotatableConstantCoefficients
public import Kallenberg.Internal.Exchangeability.RotatableNoiseArrays

/-! # Auxiliary results: Moments of rotatable arrays; constant coefficients in the dissociated case

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RotatableArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.Exchangeability

private lemma ae_integral_comp_eq_const_of_indepFun_prod {A N E : Type*}
    [MeasurableSpace A] [MeasurableSpace N] [MeasurableSpace E] [Zero E] {μ : Measure A} {ν : Measure N}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F₀ F₁ : A × N → E) (hF₀ : Measurable F₀) (hF₁ : Measurable F₁) (φ : E → ℝ) (hφ : Measurable φ)
    {B : ℝ} (hφB : ∀ x, ‖φ x‖ ≤ B)
    (hmarg : ∀ a, ∫ n, φ (F₁ (a, n)) ∂ν = ∫ n, φ (F₀ (a, n)) ∂ν)
    (hind : IndepFun
      (fun z : A × (N × N) ↦ F₀ (z.1, z.2.1))
      (fun z : A × (N × N) ↦ F₁ (z.1, z.2.2)) (μ.prod (ν.prod ν))) :
    ∀ᵐ a ∂μ, ∫ n, φ (F₀ (a, n)) ∂ν =
      ∫ z : A × N, φ (F₀ z) ∂(μ.prod ν) := by
  let Q : Measure (A × (N × N)) := μ.prod (ν.prod ν)
  let L₀ : A × (N × N) → E := fun z ↦ F₀ (z.1, z.2.1)
  let L₁ : A × (N × N) → E := fun z ↦ F₁ (z.1, z.2.2)
  let q : A → ℝ := fun a ↦ ∫ n, φ (F₀ (a, n)) ∂ν
  let c : ℝ := ∫ a, q a ∂μ
  have hB : 0 ≤ B := (norm_nonneg (φ 0)).trans (hφB 0)
  have hL₀ : Measurable L₀ := hF₀.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hL₁ : Measurable L₁ := hF₁.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hφL₀ : Integrable (fun z ↦ φ (L₀ z)) Q :=
    Integrable.of_bound (hφ.comp hL₀).aestronglyMeasurable B (.of_forall fun z ↦ hφB _)
  have hφL₁ : Integrable (fun z ↦ φ (L₁ z)) Q :=
    Integrable.of_bound (hφ.comp hL₁).aestronglyMeasurable B (.of_forall fun z ↦ hφB _)
  have hqmeas : Measurable q :=
    ((hφ.comp hF₀).stronglyMeasurable.integral_prod_right').measurable
  have hqbound : ∀ a, ‖q a‖ ≤ B := by
    intro a
    have h := norm_integral_le_of_norm_le_const (μ := ν)
      (f := fun n ↦ φ (F₀ (a, n))) (.of_forall fun n ↦ hφB _)
    simpa [q] using h
  have hqint : Integrable q μ := Integrable.of_bound hqmeas.aestronglyMeasurable B (.of_forall hqbound)
  have hq2int : Integrable (fun a ↦ q a ^ 2) μ := by
    refine Integrable.of_bound (hqmeas.pow_const 2).aestronglyMeasurable (B ^ 2)
      (.of_forall fun a ↦ ?_)
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hqbound a) 2
  have hinner₀ : ∀ a : A, ∫ w : N × N, φ (F₀ (a, w.1)) ∂(ν.prod ν) = q a := by
    intro a
    have hInt : Integrable (fun w : N × N ↦ φ (F₀ (a, w.1))) (ν.prod ν) := by
      refine Integrable.of_bound (hφ.comp (hF₀.comp (measurable_const.prodMk measurable_fst))).aestronglyMeasurable
        B (.of_forall fun w ↦ hφB _)
    rw [integral_prod _ hInt]
    simp [q]
  have hinner₁ : ∀ a : A, ∫ w : N × N, φ (F₁ (a, w.2)) ∂(ν.prod ν) = q a := by
    intro a
    have hInt : Integrable (fun w : N × N ↦ φ (F₁ (a, w.2))) (ν.prod ν) := by
      refine Integrable.of_bound (hφ.comp (hF₁.comp (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
        B (.of_forall fun w ↦ hφB _)
    rw [integral_prod _ hInt]
    simp only
    rw [integral_integral_swap (f := fun n₀ n₁ ↦ φ (F₁ (a, n₁))) hInt]
    simpa [q] using hmarg a
  have hc₀ : ∫ z, φ (L₀ z) ∂Q = c := by
    rw [show Q = μ.prod (ν.prod ν) from rfl, integral_prod _ hφL₀]
    exact integral_congr_ae (.of_forall hinner₀)
  have hφF₀ : Integrable (fun z : A × N ↦ φ (F₀ z)) (μ.prod ν) :=
    Integrable.of_bound (hφ.comp hF₀).aestronglyMeasurable B (.of_forall fun z ↦ hφB _)
  have hsingle : ∫ z : A × N, φ (F₀ z) ∂(μ.prod ν) = c := by
    rw [integral_prod _ hφF₀]
  have hc₁ : ∫ z, φ (L₁ z) ∂Q = c := by
    rw [show Q = μ.prod (ν.prod ν) from rfl, integral_prod _ hφL₁]
    exact integral_congr_ae (.of_forall hinner₁)
  have hjoint : ∫ z, φ (L₀ z) * φ (L₁ z) ∂Q = ∫ a, q a ^ 2 ∂μ := by
    rw [show Q = μ.prod (ν.prod ν) from rfl]
    have hInt : Integrable (fun z : A × (N × N) ↦ φ (L₀ z) * φ (L₁ z)) Q := by
      refine Integrable.of_bound (((hφ.comp hL₀).mul (hφ.comp hL₁))).aestronglyMeasurable
        (B * B) (.of_forall fun z ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hφB _) (hφB _) (norm_nonneg _) hB
    rw [integral_prod _ hInt]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    change (∫ w : N × N, φ (F₀ (a, w.1)) * φ (F₁ (a, w.2)) ∂(ν.prod ν)) = q a ^ 2
    rw [sq, integral_prod_mul (fun n₀ ↦ φ (F₀ (a, n₀))) (fun n₁ ↦ φ (F₁ (a, n₁)))]
    change q a * (∫ n₁, φ (F₁ (a, n₁)) ∂ν) = q a * q a
    rw [hmarg]
  have hind' : IndepFun L₀ L₁ Q := hind
  have hprod : ∫ z, φ (L₀ z) * φ (L₁ z) ∂Q =
      (∫ z, φ (L₀ z) ∂Q) * ∫ z, φ (L₁ z) ∂Q := by
    simpa only [Function.comp_def, Pi.mul_apply] using
      (hind'.comp hφ hφ).integral_mul_eq_mul_integral hφL₀.aestronglyMeasurable hφL₁.aestronglyMeasurable
  have hq2 : ∫ a, q a ^ 2 ∂μ = c ^ 2 := by
    rw [← hjoint, hprod, hc₀, hc₁, sq]
  have hzero : ∫ a, (q a - c) ^ 2 ∂μ = 0 := by
    have hfun : (fun a ↦ (q a - c) ^ 2) = fun a ↦ q a ^ 2 - (2 * c) * q a + c ^ 2 := by
      funext a
      ring
    rw [hfun]
    have hint1 : Integrable (fun a ↦ q a ^ 2 - (2 * c) * q a) μ :=
      hq2int.sub (hqint.const_mul (2 * c))
    rw [integral_add hint1 (integrable_const _),
      integral_sub hq2int (hqint.const_mul (2 * c)), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    rw [hq2]
    ring
  have hsqInt : Integrable (fun a ↦ (q a - c) ^ 2) μ := by
    have hmeas : Measurable (fun a ↦ q a - c) := hqmeas.sub measurable_const
    refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable ((B + |c|) ^ 2)
      (.of_forall fun a ↦ ?_)
    rw [norm_pow, Real.norm_eq_abs]
    have hca : |c| ≤ B := by
      dsimp only [c]
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (.of_forall hqbound)).trans_eq (by simp)
    have hsub : |q a - c| ≤ B + |c| := by
      calc
        |q a - c| ≤ |q a| + |c| := abs_sub _ _
        _ ≤ B + |c| := add_le_add (by simpa [Real.norm_eq_abs] using hqbound a) le_rfl
    exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
  have hzero' : (fun a ↦ (q a - c) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun a ↦ sq_nonneg (q a - c)) hsqInt).1 hzero
  filter_upwards [hzero'] with a ha
  have hqa : q a = c := by
    have : (q a - c) ^ 2 = 0 := by simpa using ha
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  change q a = ∫ z : A × N, φ (F₀ z) ∂(μ.prod ν)
  exact hqa.trans hsingle.symm

end Kallenberg.Internal.Exchangeability

namespace Kallenberg.Internal.Exchangeability

set_option maxHeartbeats 400000 in
-- The representation extension and the law transport are elaborated in one declaration.
/-- A separately rotatable array has the law of a canonical Gaussian-series array on the product
of its coefficient law and the standard Gaussian noise law. -/
private lemma exists_measure_map_eq_map_fullLimitArray {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i j, Measurable (X i j)) (hrot : IsSeparatelyRotatable X P) :
    ∃ μ : Measure (ℝ × (ℕ → ℝ)), IsProbabilityMeasure μ ∧
      (∀ᵐ a ∂μ, (∑' k, ENNReal.ofReal (a.2 k ^ 2)) < ∞) ∧
      P.map (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) =
        (μ.prod fullGaussianNoiseMeasure).map
          (fun z (t : ℕ × ℕ) ↦ fullLimitArray z.1 z.2 t.1 t.2) := by
  obtain ⟨Ω', mΩ', P', π, σ, α, ξ, η, ζ, hP', hπ, -, hsys, hrep⟩ :=
    (isSeparatelyRotatable_iff_exists_isSeparateGaussianSystem hX).1 hrot
  let _ : IsProbabilityMeasure P' := hP'
  let A : Ω' → ℝ × (ℕ → ℝ) := fun ω ↦ (σ ω, fun k ↦ α k ω)
  let gauss : GaussianNoiseIndex → Ω' → ℝ :=
    Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)
  let N : Ω' → GaussianNoiseIndex → ℝ := fun ω t ↦ gauss t ω
  let μ : Measure (ℝ × (ℕ → ℝ)) := P'.map A
  have hA : Measurable A := hsys.measurable_noise.prodMk (measurable_pi_iff.2 hsys.measurable_coefficient)
  have hN : Measurable N := measurable_pi_iff.2 hsys.isStandardGaussianFamily.measurable
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hsum : ∀ᵐ a ∂μ, (∑' k, ENNReal.ofReal (a.2 k ^ 2)) < ∞ :=
    ae_tsum_ofReal_sq_coefficients hsys
  refine ⟨μ, hμ, hsum, ?_⟩
  have hXm : Measurable (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) :=
    measurable_pi_iff.2 fun t ↦ hX _ _
  have hF : Measurable (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦
      fun t : ℕ × ℕ ↦ fullLimitArray z.1 z.2 t.1 t.2) := measurable_fullLimitArray_uncurry
  have hpair : P'.map (fun ω ↦ (A ω, N ω)) = μ.prod fullGaussianNoiseMeasure :=
    map_coefficients_fullNoise hsys
  have hae : (fun ω ↦ (fun t : ℕ × ℕ ↦ X t.1 t.2 (π ω))) =ᵐ[P']
      (fun ω ↦ (fun t : ℕ × ℕ ↦ fullLimitArray (A ω) (N ω) t.1 t.2)) := by
    filter_upwards [ae_all_iff.2 (fun t : ℕ × ℕ ↦ hrep t.1 t.2)] with ω hω
    funext t
    exact (tendsto_nhds_unique
      (tendsto_nhds_limUnder ⟨X t.1 t.2 (π ω), hω t⟩) (hω t)).symm
  calc
    P.map (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) =
        (P'.map π).map (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) := by rw [hπ.map_eq]
    _ = P'.map (fun ω ↦ (fun t : ℕ × ℕ ↦ X t.1 t.2 (π ω))) :=
      (by simpa [Function.comp_def] using (Measure.map_map (μ := P') hXm hπ.measurable))
    _ = P'.map (fun ω ↦ (fun t : ℕ × ℕ ↦ fullLimitArray (A ω) (N ω) t.1 t.2)) :=
      Measure.map_congr hae
    _ = (P'.map (fun ω ↦ (A ω, N ω))).map
        (fun z (t : ℕ × ℕ) ↦ fullLimitArray z.1 z.2 t.1 t.2) :=
      (Measure.map_map hF (hA.prodMk hN)).symm
    _ = (μ.prod fullGaussianNoiseMeasure).map
        (fun z (t : ℕ × ℕ) ↦ fullLimitArray z.1 z.2 t.1 t.2) := by rw [hpair]

/-- Two independent copies of the complete Gaussian noise, indexed by a binary layer. -/
private abbrev DoubleNoiseIndex : Type := Fin 2 × GaussianNoiseIndex

/-- The canonical law on two layers of Gaussian noise. -/
private noncomputable abbrev doubleNoiseMeasure : Measure (DoubleNoiseIndex → ℝ) :=
  Measure.infinitePi fun _ : DoubleNoiseIndex ↦ gaussianReal 0 1

/-- Split the two layers of Gaussian noise. -/
private def splitDoubleNoise (n : DoubleNoiseIndex → ℝ) :
    (GaussianNoiseIndex → ℝ) × (GaussianNoiseIndex → ℝ) :=
  (fun t ↦ n (0, t), fun t ↦ n (1, t))

/-- The Gaussian coordinates used by entries in the upper-right quadrant. -/
private def isUpperNoise (m : ℕ) : GaussianNoiseIndex → Prop
  | Sum.inl (_, i) => m ≤ i
  | Sum.inr (Sum.inl (_, j)) => m ≤ j
  | Sum.inr (Sum.inr (i, j)) => m ≤ i ∧ m ≤ j

/-- Merge the first noise layer below the diagonal cut and the second layer above it. -/
private noncomputable def mergeDoubleNoise (m : ℕ) (n : DoubleNoiseIndex → ℝ) :
    GaussianNoiseIndex → ℝ := by
  classical
  exact fun t ↦ n (if isUpperNoise m t then 1 else 0, t)

/-- Splitting two canonical Gaussian layers gives two independent complete Gaussian noises. -/
private lemma map_splitDoubleNoise :
    doubleNoiseMeasure.map splitDoubleNoise =
      fullGaussianNoiseMeasure.prod fullGaussianNoiseMeasure := by
  let e₁ := MeasurableEquiv.curry (Fin 2) GaussianNoiseIndex ℝ
  let e₂ := MeasurableEquiv.finTwoArrow (α := GaussianNoiseIndex → ℝ)
  have he : splitDoubleNoise = e₂ ∘ e₁ := rfl
  rw [he, ← Measure.map_map e₂.measurable e₁.measurable]
  change (doubleNoiseMeasure.map e₁).map e₂ = _
  have he₁ : doubleNoiseMeasure.map e₁ =
      Measure.infinitePi (fun _ : Fin 2 ↦ fullGaussianNoiseMeasure) := by
    simpa only [e₁, doubleNoiseMeasure, fullGaussianNoiseMeasure] using
      (Measure.infinitePi_map_curry (fun _ : Fin 2 ↦ fun _ : GaussianNoiseIndex ↦ gaussianReal 0 1))
  rw [he₁]
  change (Measure.infinitePi (fun _ : Fin 2 ↦ fullGaussianNoiseMeasure)).map e₂ = _
  simp_rw [Measure.infinitePi_eq_pi]
  exact (measurePreserving_finTwoArrow fullGaussianNoiseMeasure).map_eq

/-- Merging the two layers according to any measurable quadrant cut preserves the complete
standard Gaussian law. -/
private lemma map_mergeDoubleNoise (m : ℕ) :
    doubleNoiseMeasure.map (mergeDoubleNoise m) = fullGaussianNoiseMeasure := by
  classical
  let f : GaussianNoiseIndex → DoubleNoiseIndex := fun t ↦
    (if isUpperNoise m t then 1 else 0, t)
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.snd h
  have h := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : DoubleNoiseIndex ↦ gaussianReal 0 1) hf
  change Measure.map (fun n t ↦ n (f t)) doubleNoiseMeasure = fullGaussianNoiseMeasure
  exact h

/-- The lower-left block of the canonical array. -/
private noncomputable def lowerBlock (m : ℕ) (a : ℝ × (ℕ → ℝ))
    (n : GaussianNoiseIndex → ℝ) : Fin m × Fin m → ℝ := fun t ↦
  fullLimitArray a n t.1 t.2

/-- The upper-right block of the canonical array, with its indices shifted back to zero. -/
private noncomputable def upperBlock (m : ℕ) (a : ℝ × (ℕ → ℝ))
    (n : GaussianNoiseIndex → ℝ) : Fin m × Fin m → ℝ := fun t ↦
  fullLimitArray a n ((t.1 : ℕ) + m) ((t.2 : ℕ) + m)

/-- The lower block depends only on the first layer after merging. -/
private lemma lowerBlock_merge (m : ℕ) (a : ℝ × (ℕ → ℝ)) (n : DoubleNoiseIndex → ℝ) :
    lowerBlock m a (mergeDoubleNoise m n) = lowerBlock m a (splitDoubleNoise n).1 := by
  funext t
  have hi : ¬m ≤ (t.1 : ℕ) := Nat.not_le.mpr t.1.isLt
  have hj : ¬m ≤ (t.2 : ℕ) := Nat.not_le.mpr t.2.isLt
  simp [lowerBlock, fullLimitArray, mergeDoubleNoise, splitDoubleNoise,
    isUpperNoise, hi, hj]

/-- The upper block depends only on the second layer after merging. -/
private lemma upperBlock_merge (m : ℕ) (a : ℝ × (ℕ → ℝ)) (n : DoubleNoiseIndex → ℝ) :
    upperBlock m a (mergeDoubleNoise m n) = upperBlock m a (splitDoubleNoise n).2 := by
  funext t
  have hi : m ≤ (t.1 : ℕ) + m := by omega
  have hj : m ≤ (t.2 : ℕ) + m := by omega
  simp [upperBlock, fullLimitArray, mergeDoubleNoise, splitDoubleNoise,
    isUpperNoise, hi, hj]

/-- The lower and upper blocks of the canonical array are jointly measurable. -/
private lemma measurable_lowerBlock_uncurry (m : ℕ) :
    Measurable (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦ lowerBlock m z.1 z.2) := by
  refine measurable_pi_iff.2 fun t ↦ ?_
  exact (StronglyMeasurable.limUnder fun N ↦ by fun_prop).measurable

/-- The shifted upper block is jointly measurable. -/
private lemma measurable_upperBlock_uncurry (m : ℕ) :
    Measurable (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦ upperBlock m z.1 z.2) := by
  refine measurable_pi_iff.2 fun t ↦ ?_
  exact (StronglyMeasurable.limUnder fun N ↦ by fun_prop).measurable

/-- Dissociation implies independence of a lower-left and an upper-right finite block. -/
private lemma indepFun_blocks_of_isDissociated {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (hdis : IsDissociated X P) (m : ℕ) :
    IndepFun (fun ω (t : Fin m × Fin m) ↦ X t.1 t.2 ω)
      (fun ω (t : Fin m × Fin m) ↦ X ((t.1 : ℕ) + m) ((t.2 : ℕ) + m) ω) P := by
  rw [IndepFun_iff_Indep]
  apply indep_of_indep_of_le (hdis m m)
  · rw [MeasurableSpace.comap_process_pi]
    refine iSup_le fun t ↦ le_iSup₂ (f := fun (u : ℕ × ℕ) (_ : u.1 < m ∧ u.2 < m) ↦
      MeasurableSpace.comap (X u.1 u.2) inferInstance) (t.1, t.2) ⟨t.1.isLt, t.2.isLt⟩
  · rw [MeasurableSpace.comap_process_pi]
    refine iSup_le fun t ↦ le_iSup₂ (f := fun (u : ℕ × ℕ) (_ : m ≤ u.1 ∧ m ≤ u.2) ↦
      MeasurableSpace.comap (X u.1 u.2) inferInstance) ((t.1 : ℕ) + m, (t.2 : ℕ) + m)
      ⟨by omega, by omega⟩

/-- The array law transports dissociation to the canonical Gaussian-series blocks. -/
private lemma indepFun_canonicalBlocks_of_map_eq {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i j, Measurable (X i j)) (hdis : IsDissociated X P)
    {μ : Measure (ℝ × (ℕ → ℝ))} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) =
      (μ.prod fullGaussianNoiseMeasure).map
        (fun z (t : ℕ × ℕ) ↦ fullLimitArray z.1 z.2 t.1 t.2)) (m : ℕ) :
    IndepFun (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦ lowerBlock m z.1 z.2)
      (fun z ↦ upperBlock m z.1 z.2) (μ.prod fullGaussianNoiseMeasure) := by
  let B : (ℕ × ℕ → ℝ) → (Fin m × Fin m → ℝ) × (Fin m × Fin m → ℝ) := fun x ↦
    ((fun t ↦ x (t.1, t.2)), fun t ↦ x ((t.1 : ℕ) + m, (t.2 : ℕ) + m))
  have hB : Measurable B := by
    apply Measurable.prodMk <;> refine measurable_pi_iff.2 fun t ↦ ?_ <;>
      exact measurable_pi_apply _
  have hXm : Measurable (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) :=
    measurable_pi_iff.2 fun t ↦ hX _ _
  have hident : IdentDistrib (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω)
      (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦ fun (t : ℕ × ℕ) ↦
        fullLimitArray z.1 z.2 t.1 t.2) P (μ.prod fullGaussianNoiseMeasure) :=
    ⟨hXm.aemeasurable, measurable_fullLimitArray_uncurry.aemeasurable, hlaw⟩
  have hp := indepFun_of_identDistrib_pair (indepFun_blocks_of_isDissociated hdis m) (hident.comp hB)
  exact hp

/-- Splitting and merging the coefficient-and-noise product preserve the intended product laws. -/
private lemma measurable_mergeDoubleNoise (m : ℕ) : Measurable (mergeDoubleNoise m) := by
  classical
  refine measurable_pi_iff.2 fun t ↦ ?_
  by_cases ht : isUpperNoise m t <;> simp [mergeDoubleNoise, ht] <;> fun_prop

/-- Splitting the two layers is measurable. -/
private lemma measurable_splitDoubleNoise : Measurable splitDoubleNoise := by
  apply Measurable.prodMk <;> refine measurable_pi_iff.2 fun t ↦ ?_ <;>
    exact measurable_pi_apply _

/-- The coefficient law times the double-noise law maps to the coefficient law times one noise. -/
private lemma map_prod_mergeDoubleNoise {μ : Measure (ℝ × (ℕ → ℝ))} (m : ℕ) :
    (μ.prod doubleNoiseMeasure).map (Prod.map id (mergeDoubleNoise m)) =
      μ.prod fullGaussianNoiseMeasure := by
  calc
    (μ.prod doubleNoiseMeasure).map (Prod.map id (mergeDoubleNoise m)) =
        (μ.map id).prod (doubleNoiseMeasure.map (mergeDoubleNoise m)) :=
      (Measure.map_prod_map μ doubleNoiseMeasure measurable_id (measurable_mergeDoubleNoise m)).symm
    _ = μ.prod fullGaussianNoiseMeasure := by rw [Measure.map_id, map_mergeDoubleNoise]

/-- The coefficient law times the double-noise law maps to two independent noises. -/
private lemma map_prod_splitDoubleNoise {μ : Measure (ℝ × (ℕ → ℝ))} :
    (μ.prod doubleNoiseMeasure).map (Prod.map id splitDoubleNoise) =
      μ.prod (fullGaussianNoiseMeasure.prod fullGaussianNoiseMeasure) := by
  calc
    (μ.prod doubleNoiseMeasure).map (Prod.map id splitDoubleNoise) =
        (μ.map id).prod (doubleNoiseMeasure.map splitDoubleNoise) :=
      (Measure.map_prod_map μ doubleNoiseMeasure measurable_id measurable_splitDoubleNoise).symm
    _ = μ.prod (fullGaussianNoiseMeasure.prod fullGaussianNoiseMeasure) := by
      rw [Measure.map_id, map_splitDoubleNoise]

/-- Shift all row and column indices in the complete noise family by a fixed amount. -/
private def shiftNoiseIndex (m : ℕ) : GaussianNoiseIndex → GaussianNoiseIndex
  | Sum.inl (k, i) => Sum.inl (k, i + m)
  | Sum.inr (Sum.inl (k, j)) => Sum.inr (Sum.inl (k, j + m))
  | Sum.inr (Sum.inr (i, j)) => Sum.inr (Sum.inr (i + m, j + m))

/-- The shifted complete noise family. -/
private def shiftNoise (m : ℕ) (n : GaussianNoiseIndex → ℝ) : GaussianNoiseIndex → ℝ :=
  fun t ↦ n (shiftNoiseIndex m t)

/-- The shift of Gaussian coordinates is injective. -/
private lemma shiftNoiseIndex_injective (m : ℕ) : Function.Injective (shiftNoiseIndex m) := by
  intro a b hab
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
    simp [shiftNoiseIndex, Prod.ext_iff] at hab ⊢ <;> omega

/-- Shifting preserves the standard Gaussian product law. -/
private lemma map_shiftNoise (m : ℕ) :
    fullGaussianNoiseMeasure.map (shiftNoise m) = fullGaussianNoiseMeasure := by
  have h := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : GaussianNoiseIndex ↦ gaussianReal 0 1) (shiftNoiseIndex_injective m)
  exact h

/-- The upper block is the lower block of the shifted noise. -/
private lemma upperBlock_eq_lowerBlock_shift (m : ℕ) (a : ℝ × (ℕ → ℝ))
    (n : GaussianNoiseIndex → ℝ) :
    upperBlock m a n = lowerBlock m a (shiftNoise m n) := by
  funext t
  rfl

/-- The split/merge law transport preserves independence of the canonical blocks. -/
private lemma indepFun_splitBlocks_of_canonical {μ : Measure (ℝ × (ℕ → ℝ))}
    [IsProbabilityMeasure μ] (m : ℕ)
    (hcan : IndepFun (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦ lowerBlock m z.1 z.2)
      (fun z ↦ upperBlock m z.1 z.2) (μ.prod fullGaussianNoiseMeasure)) :
    IndepFun (fun z : (ℝ × (ℕ → ℝ)) × (DoubleNoiseIndex → ℝ) ↦
        lowerBlock m z.1 (splitDoubleNoise z.2).1)
      (fun z ↦ upperBlock m z.1 (splitDoubleNoise z.2).2) (μ.prod doubleNoiseMeasure) := by
  let C : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) →
      (Fin m × Fin m → ℝ) × (Fin m × Fin m → ℝ) := fun z ↦
    (lowerBlock m z.1 z.2, upperBlock m z.1 z.2)
  let S : (ℝ × (ℕ → ℝ)) × (DoubleNoiseIndex → ℝ) →
      (Fin m × Fin m → ℝ) × (Fin m × Fin m → ℝ) := fun z ↦
    (lowerBlock m z.1 (splitDoubleNoise z.2).1, upperBlock m z.1 (splitDoubleNoise z.2).2)
  have hC : Measurable C := (measurable_lowerBlock_uncurry m).prodMk (measurable_upperBlock_uncurry m)
  have hS : Measurable S := by
    apply Measurable.prodMk
    · refine measurable_pi_iff.2 fun t ↦ ?_
      exact (StronglyMeasurable.limUnder fun N ↦ by fun_prop).measurable
    · refine measurable_pi_iff.2 fun t ↦ ?_
      exact (StronglyMeasurable.limUnder fun N ↦ by fun_prop).measurable
  apply indepFun_of_identDistrib_pair hcan
  refine ⟨hC.aemeasurable, hS.aemeasurable, ?_⟩
  calc
    (μ.prod fullGaussianNoiseMeasure).map C =
        ((μ.prod doubleNoiseMeasure).map (Prod.map id (mergeDoubleNoise m))).map C := by
      rw [map_prod_mergeDoubleNoise]
    _ = (μ.prod doubleNoiseMeasure).map (C ∘ Prod.map id (mergeDoubleNoise m)) :=
      Measure.map_map hC (measurable_id.prodMap (measurable_mergeDoubleNoise m))
    _ = (μ.prod doubleNoiseMeasure).map S := by
      apply Measure.map_congr
      filter_upwards [] with z
      exact Prod.ext (lowerBlock_merge m z.1 z.2) (upperBlock_merge m z.1 z.2)

/-- Splitting two independent noise layers preserves independence of the two blocks. -/
private lemma indepFun_twoBlocks_of_split {μ : Measure (ℝ × (ℕ → ℝ))}
    [IsProbabilityMeasure μ] (m : ℕ)
    (hinds : IndepFun (fun z : (ℝ × (ℕ → ℝ)) × (DoubleNoiseIndex → ℝ) ↦
        lowerBlock m z.1 (splitDoubleNoise z.2).1)
      (fun z ↦ upperBlock m z.1 (splitDoubleNoise z.2).2) (μ.prod doubleNoiseMeasure)) :
    IndepFun
      (fun z : (ℝ × (ℕ → ℝ)) × ((GaussianNoiseIndex → ℝ) × (GaussianNoiseIndex → ℝ)) ↦
        lowerBlock m z.1 z.2.1)
      (fun z ↦ upperBlock m z.1 z.2.2)
      (μ.prod (fullGaussianNoiseMeasure.prod fullGaussianNoiseMeasure)) := by
  let S : (ℝ × (ℕ → ℝ)) × (DoubleNoiseIndex → ℝ) →
      (Fin m × Fin m → ℝ) × (Fin m × Fin m → ℝ) := fun z ↦
    (lowerBlock m z.1 (splitDoubleNoise z.2).1, upperBlock m z.1 (splitDoubleNoise z.2).2)
  let F : (ℝ × (ℕ → ℝ)) × ((GaussianNoiseIndex → ℝ) × (GaussianNoiseIndex → ℝ)) →
      (Fin m × Fin m → ℝ) × (Fin m × Fin m → ℝ) := fun z ↦
    (lowerBlock m z.1 z.2.1, upperBlock m z.1 z.2.2)
  have hS : Measurable S := by
    apply Measurable.prodMk
    · refine measurable_pi_iff.2 fun t ↦ ?_
      exact (StronglyMeasurable.limUnder fun N ↦ by fun_prop).measurable
    · refine measurable_pi_iff.2 fun t ↦ ?_
      exact (StronglyMeasurable.limUnder fun N ↦ by fun_prop).measurable
  have hF : Measurable F := by
    apply Measurable.prodMk
    · refine measurable_pi_iff.2 fun t ↦ ?_
      exact (StronglyMeasurable.limUnder fun N ↦ by fun_prop).measurable
    · refine measurable_pi_iff.2 fun t ↦ ?_
      exact (StronglyMeasurable.limUnder fun N ↦ by fun_prop).measurable
  apply indepFun_of_identDistrib_pair hinds
  refine ⟨hS.aemeasurable, hF.aemeasurable, ?_⟩
  calc
    (μ.prod doubleNoiseMeasure).map S =
        (μ.prod doubleNoiseMeasure).map (F ∘ Prod.map id splitDoubleNoise) := by
      apply Measure.map_congr
      filter_upwards [] with z
      rfl
    _ = ((μ.prod doubleNoiseMeasure).map (Prod.map id splitDoubleNoise)).map F :=
      (Measure.map_map hF (measurable_id.prodMap measurable_splitDoubleNoise)).symm
    _ = (μ.prod (fullGaussianNoiseMeasure.prod fullGaussianNoiseMeasure)).map F := by
      rw [map_prod_splitDoubleNoise]

/-- Dissociation gives independence of the two blocks on two independent noise copies. -/
private lemma indepFun_twoBlocks_of_map_eq {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i j, Measurable (X i j)) (hdis : IsDissociated X P)
    {μ : Measure (ℝ × (ℕ → ℝ))} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) =
      (μ.prod fullGaussianNoiseMeasure).map
        (fun z (t : ℕ × ℕ) ↦ fullLimitArray z.1 z.2 t.1 t.2)) (m : ℕ) :
    IndepFun
      (fun z : (ℝ × (ℕ → ℝ)) × ((GaussianNoiseIndex → ℝ) × (GaussianNoiseIndex → ℝ)) ↦
        lowerBlock m z.1 z.2.1)
      (fun z ↦ upperBlock m z.1 z.2.2)
      (μ.prod (fullGaussianNoiseMeasure.prod fullGaussianNoiseMeasure)) :=
  indepFun_twoBlocks_of_split m (indepFun_splitBlocks_of_canonical m
    (indepFun_canonicalBlocks_of_map_eq hX hdis hlaw m))

set_option maxHeartbeats 400000 in
-- The shifted-product integral requires unfolding several layers of canonical noise maps.
/-- Upper- and lower-block test functions have the same integral for every deterministic
coefficient choice. -/
private lemma integral_upperBlock_eq_lowerBlock (m : ℕ) (a : ℝ × (ℕ → ℝ))
    (φ : (Fin m × Fin m → ℝ) → ℝ) (hφ : Measurable φ) :
    ∫ n, φ (upperBlock m a n) ∂fullGaussianNoiseMeasure =
      ∫ n, φ (lowerBlock m a n) ∂fullGaussianNoiseMeasure := by
  have hshift : Measurable (shiftNoise m) := measurable_pi_iff.2 fun t ↦ measurable_pi_apply _
  have heq : (fun n ↦ φ (upperBlock m a n)) =
      (fun n ↦ φ (lowerBlock m a (shiftNoise m n))) := by
    funext n
    rw [upperBlock_eq_lowerBlock_shift]
  rw [heq]
  have hLa : Measurable (fun n ↦ lowerBlock m a n) := by
    refine measurable_pi_iff.2 fun t ↦ ?_
    exact (StronglyMeasurable.limUnder fun N ↦ by fun_prop).measurable
  have hInt := integral_map (μ := fullGaussianNoiseMeasure) hshift.aemeasurable
    (f := fun n ↦ φ (lowerBlock m a n)) (hφ.comp hLa).aestronglyMeasurable
  rw [map_shiftNoise] at hInt
  exact hInt.symm

/-- A finite intersection of strict rational coordinate rays on a real array. -/
private def rayCylinder (S : Finset ((ℕ × ℕ) × ℚ)) : Set (ℕ × ℕ → ℝ) :=
  {x | ∀ z ∈ S, x z.1 < (z.2 : ℝ)}

/-- Every rational ray cylinder is measurable. -/
private lemma measurableSet_rayCylinder (S : Finset ((ℕ × ℕ) × ℚ)) :
    MeasurableSet (rayCylinder S) := by
  rw [show rayCylinder S = ⋂ z ∈ S, {x : ℕ × ℕ → ℝ | x z.1 < (z.2 : ℝ)} by
    ext x; simp [rayCylinder]]
  exact S.measurableSet_biInter fun z _ ↦ measurableSet_lt (measurable_pi_apply z.1) measurable_const

/-- Rational ray cylinders form a π-system. -/
private lemma isPiSystem_rayCylinder : IsPiSystem (Set.range rayCylinder) := by
  rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _
  refine ⟨S ∪ T, ?_⟩
  ext x
  simp [rayCylinder, or_imp, forall_and]

/-- Rational ray cylinders generate the product σ-field on arrays. -/
private lemma generateFrom_rayCylinder :
    (inferInstance : MeasurableSpace (ℕ × ℕ → ℝ)) =
      MeasurableSpace.generateFrom (Set.range rayCylinder) := by
  apply le_antisymm
  · change (⨆ t : ℕ × ℕ, MeasurableSpace.comap (fun x : ℕ × ℕ → ℝ ↦ x t) inferInstance) ≤ _
    refine iSup_le fun t ↦ ?_
    have hreal : (inferInstance : MeasurableSpace ℝ) =
        MeasurableSpace.generateFrom (⋃ a : ℚ, {Set.Iio (a : ℝ)}) :=
      BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iio_rat
    rw [hreal]
    refine MeasurableSpace.comap_le_iff_le_map.2 ?_
    refine MeasurableSpace.generateFrom_le ?_
    intro A hA
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hA
    obtain ⟨q, rfl⟩ := hA
    have hmem : rayCylinder {(t, q)} ∈ Set.range rayCylinder := ⟨{(t, q)}, rfl⟩
    have hpre : (fun x : ℕ × ℕ → ℝ ↦ x t) ⁻¹' Set.Iio (q : ℝ) = rayCylinder {(t, q)} := by
      ext x
      simp [rayCylinder]
    rw [MeasurableSpace.map_def, hpre]
    exact MeasurableSpace.measurableSet_generateFrom hmem
  · refine MeasurableSpace.generateFrom_le ?_
    rintro A ⟨S, rfl⟩
    exact measurableSet_rayCylinder S

/-- The smallest square block containing all coordinates of a cylinder. -/
private noncomputable def cylinderCut (S : Finset ((ℕ × ℕ) × ℚ)) : ℕ :=
  S.sup (fun z ↦ max z.1.1 z.1.2) + 1

/-- The first coordinate of a cylinder condition lies below its cut. -/
private lemma fst_lt_cylinderCut {S : Finset ((ℕ × ℕ) × ℚ)} (z : S) :
    z.1.1.1 < cylinderCut S := by
  exact Nat.lt_succ_of_le ((le_max_left _ _).trans (Finset.le_sup (f := fun z : (ℕ × ℕ) × ℚ ↦
    max z.1.1 z.1.2) z.2))

/-- The second coordinate of a cylinder condition lies below its cut. -/
private lemma snd_lt_cylinderCut {S : Finset ((ℕ × ℕ) × ℚ)} (z : S) :
    z.1.1.2 < cylinderCut S := by
  exact Nat.lt_succ_of_le ((le_max_right _ _).trans (Finset.le_sup (f := fun z : (ℕ × ℕ) × ℚ ↦
    max z.1.1 z.1.2) z.2))

/-- A cylinder condition viewed on its containing finite block. -/
private noncomputable def cylinderIndex (S : Finset ((ℕ × ℕ) × ℚ)) (z : S) :
    Fin (cylinderCut S) × Fin (cylinderCut S) :=
  (⟨z.1.1.1, fst_lt_cylinderCut z⟩, ⟨z.1.1.2, snd_lt_cylinderCut z⟩)

/-- The trace of a rational ray cylinder on its containing block. -/
private noncomputable def blockRayCylinder (S : Finset ((ℕ × ℕ) × ℚ)) :
    Set (Fin (cylinderCut S) × Fin (cylinderCut S) → ℝ) :=
  {b | ∀ z : S, b (cylinderIndex S z) < (z.1.2 : ℝ)}

/-- The block trace of a cylinder is measurable. -/
private lemma measurableSet_blockRayCylinder (S : Finset ((ℕ × ℕ) × ℚ)) :
    MeasurableSet (blockRayCylinder S) := by
  rw [show blockRayCylinder S = ⋂ z : S, {b | b (cylinderIndex S z) < (z.1.2 : ℝ)} by
    ext b; simp [blockRayCylinder]]
  exact MeasurableSet.iInter fun z ↦ measurableSet_lt (measurable_pi_apply _) measurable_const

/-- Taking a lower block commutes with tracing a cylinder onto that block. -/
private lemma mem_blockRayCylinder_iff (S : Finset ((ℕ × ℕ) × ℚ))
    (a : ℝ × (ℕ → ℝ)) (n : GaussianNoiseIndex → ℝ) :
    lowerBlock (cylinderCut S) a n ∈ blockRayCylinder S ↔
      (fun t : ℕ × ℕ ↦ fullLimitArray a n t.1 t.2) ∈ rayCylinder S := by
  constructor
  · intro h z hz
    exact h ⟨z, hz⟩
  · intro h z
    exact h z.1 z.2

attribute [local irreducible] fullLimitArray

set_option maxHeartbeats 400000 in
-- This combines the two-block independence transport with the bounded-product integral lemma.
/-- Dissociation makes every finite-block cylinder integral almost surely constant in the
coefficients. -/
private lemma ae_integral_blockRayCylinder_const {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i j, Measurable (X i j)) (hdis : IsDissociated X P)
    {μ : Measure (ℝ × (ℕ → ℝ))} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) =
      (μ.prod fullGaussianNoiseMeasure).map
        (fun z (t : ℕ × ℕ) ↦ fullLimitArray z.1 z.2 t.1 t.2))
    (S : Finset ((ℕ × ℕ) × ℚ)) :
    ∀ᵐ a ∂μ, ∫ n, (blockRayCylinder S).indicator (fun _ ↦ (1 : ℝ))
        (lowerBlock (cylinderCut S) a n) ∂fullGaussianNoiseMeasure =
      ∫ z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ),
        (blockRayCylinder S).indicator (fun _ ↦ (1 : ℝ)) (lowerBlock (cylinderCut S) z.1 z.2) ∂(μ.prod fullGaussianNoiseMeasure) := by
  let φ : (Fin (cylinderCut S) × Fin (cylinderCut S) → ℝ) → ℝ := (blockRayCylinder S).indicator (fun _ ↦ (1 : ℝ))
  have hφ : Measurable φ := measurable_one.indicator (measurableSet_blockRayCylinder S)
  have hbound : ∀ x, ‖φ x‖ ≤ (1 : ℝ) := by
    intro x
    by_cases hx : x ∈ blockRayCylinder S <;> simp [φ, hx]
  have hmarg := fun a ↦ integral_upperBlock_eq_lowerBlock (cylinderCut S) a φ hφ
  have hind := indepFun_twoBlocks_of_map_eq hX hdis hlaw (cylinderCut S)
  exact ae_integral_comp_eq_const_of_indepFun_prod
    (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦ lowerBlock (cylinderCut S) z.1 z.2)
    (fun z ↦ upperBlock (cylinderCut S) z.1 z.2)
    (measurable_lowerBlock_uncurry _) (measurable_upperBlock_uncurry _) φ hφ hbound hmarg hind

set_option maxHeartbeats 400000 in
-- The cylinderwise equality combines Fubini, indicator integrals, and the canonical array law.
/-- Dissociation identifies the original array law with every constant-coefficient array law
outside a common null set, on all rational ray cylinders. -/
private lemma ae_measureReal_rayCylinder {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i j, Measurable (X i j)) (hdis : IsDissociated X P)
    {μ : Measure (ℝ × (ℕ → ℝ))} [IsProbabilityMeasure μ]
    (hlaw : P.map (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) =
      (μ.prod fullGaussianNoiseMeasure).map
        (fun z (t : ℕ × ℕ) ↦ fullLimitArray z.1 z.2 t.1 t.2)) :
    ∀ᵐ a ∂μ, ∀ S : Finset ((ℕ × ℕ) × ℚ),
      (P.map (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω)).real (rayCylinder S) =
        (fullGaussianNoiseMeasure.map (fun n (t : ℕ × ℕ) ↦
          fullLimitArray a n t.1 t.2)).real (rayCylinder S) := by
  have hconst : ∀ᵐ a ∂μ, ∀ S : Finset ((ℕ × ℕ) × ℚ),
      ∫ n, (blockRayCylinder S).indicator (fun _ ↦ (1 : ℝ))
          (lowerBlock (cylinderCut S) a n) ∂fullGaussianNoiseMeasure =
        ∫ z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ),
          (blockRayCylinder S).indicator (fun _ ↦ (1 : ℝ))
            (lowerBlock (cylinderCut S) z.1 z.2) ∂(μ.prod fullGaussianNoiseMeasure) :=
    ae_all_iff.2 fun S ↦ ae_integral_blockRayCylinder_const hX hdis hlaw S
  filter_upwards [hconst] with a hconsta
  intro S
  have hΦa : Measurable (fun n (t : ℕ × ℕ) ↦ fullLimitArray a n t.1 t.2) :=
    measurable_fullLimitArray_uncurry.comp (measurable_const.prodMk measurable_id)
  have hΦ : Measurable (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦
      fun (t : ℕ × ℕ) ↦ fullLimitArray z.1 z.2 t.1 t.2) := measurable_fullLimitArray_uncurry
  have hLa : Measurable (fun n ↦ lowerBlock (cylinderCut S) a n) :=
    (measurable_lowerBlock_uncurry _).comp (measurable_const.prodMk measurable_id)
  have hL : Measurable (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦
      lowerBlock (cylinderCut S) z.1 z.2) := measurable_lowerBlock_uncurry _
  have h := hconsta S
  have hfuna : (fun n ↦ (blockRayCylinder S).indicator (fun _ ↦ (1 : ℝ))
      (lowerBlock (cylinderCut S) a n)) =
      ((fun n ↦ lowerBlock (cylinderCut S) a n) ⁻¹' blockRayCylinder S).indicator
        (fun _ ↦ (1 : ℝ)) := by
    funext n
    by_cases hn : lowerBlock (cylinderCut S) a n ∈ blockRayCylinder S <;>
      simp [Set.indicator, hn]
  have hfun : (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦
      (blockRayCylinder S).indicator (fun _ ↦ (1 : ℝ)) (lowerBlock (cylinderCut S) z.1 z.2)) =
      ((fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦
        lowerBlock (cylinderCut S) z.1 z.2) ⁻¹' blockRayCylinder S).indicator
        (fun _ ↦ (1 : ℝ)) := by
    funext z
    by_cases hz : lowerBlock (cylinderCut S) z.1 z.2 ∈ blockRayCylinder S <;>
      simp [Set.indicator, hz]
  rw [hfuna, hfun, integral_indicator_const (1 : ℝ) (hLa (measurableSet_blockRayCylinder S)),
    integral_indicator_const (1 : ℝ) (hL (measurableSet_blockRayCylinder S))] at h
  simp only [smul_eq_mul, mul_one] at h
  have hpre : (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦ fun (t : ℕ × ℕ) ↦
      fullLimitArray z.1 z.2 t.1 t.2) ⁻¹' rayCylinder S =
      (fun z : (ℝ × (ℕ → ℝ)) × (GaussianNoiseIndex → ℝ) ↦
        lowerBlock (cylinderCut S) z.1 z.2) ⁻¹' blockRayCylinder S := by
    ext z
    exact (mem_blockRayCylinder_iff S z.1 z.2).symm
  have hprea : (fun n (t : ℕ × ℕ) ↦ fullLimitArray a n t.1 t.2) ⁻¹' rayCylinder S =
      (fun n ↦ lowerBlock (cylinderCut S) a n) ⁻¹' blockRayCylinder S := by
    ext n
    exact (mem_blockRayCylinder_iff S a n).symm
  calc
    (P.map (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω)).real (rayCylinder S) =
        ((μ.prod fullGaussianNoiseMeasure).map (fun z (t : ℕ × ℕ) ↦
          fullLimitArray z.1 z.2 t.1 t.2)).real (rayCylinder S) := by rw [← hlaw]
    _ = (μ.prod fullGaussianNoiseMeasure).real ((fun z (t : ℕ × ℕ) ↦
          fullLimitArray z.1 z.2 t.1 t.2) ⁻¹' rayCylinder S) := by
      rw [measureReal_def, Measure.map_apply hΦ (measurableSet_rayCylinder S), measureReal_def]
    _ = (μ.prod fullGaussianNoiseMeasure).real ((fun z : (ℝ × (ℕ → ℝ)) ×
          (GaussianNoiseIndex → ℝ) ↦ lowerBlock (cylinderCut S) z.1 z.2) ⁻¹'
        blockRayCylinder S) := by rw [← hpre]
    _ = fullGaussianNoiseMeasure.real ((fun n ↦ lowerBlock (cylinderCut S) a n) ⁻¹'
        blockRayCylinder S) := h.symm
    _ = fullGaussianNoiseMeasure.real ((fun n (t : ℕ × ℕ) ↦
          fullLimitArray a n t.1 t.2) ⁻¹' rayCylinder S) := by rw [hprea]
    _ = (fullGaussianNoiseMeasure.map (fun n (t : ℕ × ℕ) ↦
          fullLimitArray a n t.1 t.2)).real (rayCylinder S) := by
      change _ = ((fullGaussianNoiseMeasure.map (fun n (t : ℕ × ℕ) ↦
        fullLimitArray a n t.1 t.2)) (rayCylinder S)).toReal
      rw [Measure.map_apply hΦa (measurableSet_rayCylinder S), measureReal_def]

set_option maxHeartbeats 400000 in
-- This final extension uses the previously separated cylinderwise law equality.
/-- A dissociated array with a canonical Gaussian-series law has a constant-coefficient version
of the same law. -/
private lemma exists_const_map_fullLimitArray {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i j, Measurable (X i j)) (hdis : IsDissociated X P)
    {μ : Measure (ℝ × (ℕ → ℝ))} [IsProbabilityMeasure μ]
    (hsum : ∀ᵐ a ∂μ, (∑' k, ENNReal.ofReal (a.2 k ^ 2)) < ∞)
    (hlaw : P.map (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) =
      (μ.prod fullGaussianNoiseMeasure).map
        (fun z (t : ℕ × ℕ) ↦ fullLimitArray z.1 z.2 t.1 t.2)) :
    ∃ a : ℝ × (ℕ → ℝ), (Summable fun k ↦ a.2 k ^ 2) ∧
      P.map (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) = fullGaussianNoiseMeasure.map
        (fun n (t : ℕ × ℕ) ↦ fullLimitArray a n t.1 t.2) := by
  obtain ⟨a, hsuma, hlawa⟩ := (hsum.and (ae_measureReal_rayCylinder hX hdis hlaw)).exists
  have hca : Summable fun k ↦ a.2 k ^ 2 := by
    have h := ENNReal.summable_toReal hsuma.ne
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using h
  refine ⟨a, hca, ?_⟩
  have hXm : Measurable (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) :=
    measurable_pi_iff.2 fun t ↦ hX _ _
  have hΦa : Measurable (fun n (t : ℕ × ℕ) ↦ fullLimitArray a n t.1 t.2) :=
    measurable_fullLimitArray_uncurry.comp (measurable_const.prodMk measurable_id)
  let _ : IsProbabilityMeasure (P.map (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (fullGaussianNoiseMeasure.map
      (fun n (t : ℕ × ℕ) ↦ fullLimitArray a n t.1 t.2)) :=
    (Measure.isProbabilityMeasure_map_iff hΦa.aemeasurable).2 inferInstance
  apply MeasureTheory.ext_of_generate_finite (Set.range rayCylinder)
    generateFrom_rayCylinder isPiSystem_rayCylinder
  · intro A hA
    obtain ⟨S, rfl⟩ := hA
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    exact hlawa S
  · simp

set_option maxHeartbeats 400000 in
-- Transporting the constant canonical law to an arbitrary Gaussian space is elaboration-intensive.
/-- Consequence of [kallenberg2021], Theorem 28.19 (i): a dissociated, separately rotatable array
has the law of a Gaussian-series array with deterministic square-summable coefficients, on every
standard Gaussian noise space. -/
theorem exists_law_const_of_isDissociated {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i j, Measurable (X i j)) (hdis : IsDissociated X P)
    (hrot : IsSeparatelyRotatable X P) :
    ∃ (s : ℝ) (c : ℕ → ℝ), (Summable fun k ↦ c k ^ 2) ∧
      ∀ {Ω' : Type v} {_m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
        {ξ η ζ : ℕ → ℕ → Ω' → ℝ},
        IsStandardGaussianFamily
          (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
            (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P' →
        IdentDistrib (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω)
          (fun ω (t : ℕ × ℕ) ↦ limUnder atTop fun n ↦
            separateGaussianSum (fun _ : Ω' ↦ s) (fun k _ ↦ c k) ξ η ζ n t.1 t.2 ω) P P' := by
  obtain ⟨μ, hμ, hsum, hlaw⟩ := exists_measure_map_eq_map_fullLimitArray hX hrot
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨a, hca, hlawa⟩ := exists_const_map_fullLimitArray hX hdis hsum hlaw
  refine ⟨a.1, a.2, hca, ?_⟩
  intro Ω' m' P' hP' ξ η ζ hG
  let gauss : GaussianNoiseIndex → Ω' → ℝ :=
    Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2)
      (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)
  let N : Ω' → GaussianNoiseIndex → ℝ := fun ω t ↦ gauss t ω
  have hN : Measurable N := measurable_pi_iff.2 hG.measurable
  have hNlaw : P'.map N = fullGaussianNoiseMeasure := by
    dsimp only [N, fullGaussianNoiseMeasure]
    rw [hG.iIndepFun.map_fun_eq_infinitePi_map hG.measurable]
    congr 1
    funext t
    exact (hG.hasLaw t).map_eq
  have hΦa : Measurable (fun n (t : ℕ × ℕ) ↦ fullLimitArray a n t.1 t.2) :=
    measurable_fullLimitArray_uncurry.comp (measurable_const.prodMk measurable_id)
  have hXm : Measurable (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) :=
    measurable_pi_iff.2 fun t ↦ hX _ _
  have hcanon : IdentDistrib (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω)
      (fun n (t : ℕ × ℕ) ↦ fullLimitArray a n t.1 t.2) P fullGaussianNoiseMeasure :=
    ⟨hXm.aemeasurable, hΦa.aemeasurable, hlawa⟩
  apply hcanon.trans
  refine ⟨hΦa.aemeasurable, ?_, ?_⟩
  · apply Measurable.aemeasurable
    refine measurable_pi_iff.2 fun t ↦ ?_
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.limUnder
    intro n
    apply Measurable.stronglyMeasurable
    refine ((hG.measurable (Sum.inr (Sum.inr (t.1, t.2)))).const_mul a.1).add ?_
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact ((hG.measurable (Sum.inl (k, t.1))).const_mul (a.2 k)).mul
      (hG.measurable (Sum.inr (Sum.inl (k, t.2))))
  · rw [← hNlaw, Measure.map_map hΦa hN]
    apply Measure.map_congr
    filter_upwards [] with ω
    funext t
    exact fullLimitArray_eq_limit ω t.1 t.2

set_option maxHeartbeats 400000 in
-- The canonical entry law and the constant-coefficient moment bound are composed here.
/-- Consequence of [kallenberg2021], Theorem 28.19 (i): the entries of a dissociated, separately
rotatable array have finite moments of all orders. -/
theorem integrable_abs_rpow_of_isDissociated_of_isSeparatelyRotatable {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → ℕ → Ω → ℝ}
    (hX : ∀ i j, Measurable (X i j)) (hdis : IsDissociated X P)
    (hrot : IsSeparatelyRotatable X P) {p : ℝ} (hp : 0 < p) (i j : ℕ) :
    Integrable (fun ω ↦ |X i j ω| ^ p) P := by
  obtain ⟨μ, hμ, hsum, hlaw⟩ := exists_measure_map_eq_map_fullLimitArray hX hrot
  let _ : IsProbabilityMeasure μ := hμ
  obtain ⟨a, hca, hlawa⟩ := exists_const_map_fullLimitArray hX hdis hsum hlaw
  have hΦa : Measurable (fun n (t : ℕ × ℕ) ↦ fullLimitArray a n t.1 t.2) :=
    measurable_fullLimitArray_uncurry.comp (measurable_const.prodMk measurable_id)
  have hXm : Measurable (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) :=
    measurable_pi_iff.2 fun t ↦ hX _ _
  have hident : IdentDistrib (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω)
      (fun n (t : ℕ × ℕ) ↦ fullLimitArray a n t.1 t.2) P fullGaussianNoiseMeasure :=
    ⟨hXm.aemeasurable, hΦa.aemeasurable, hlawa⟩
  have hentry := hident.comp (measurable_pi_apply (i, j))
  have hg : Measurable (fun x : ℝ ↦ |x| ^ p) := by fun_prop
  have hpow := hentry.comp hg
  apply hpow.integrable_iff.2
  have hInt := integrable_abs_rpow_limit_const
    (ξ := fun k i (n : GaussianNoiseIndex → ℝ) ↦ n (Sum.inl (k, i)))
    (η := fun k j (n : GaussianNoiseIndex → ℝ) ↦ n (Sum.inr (Sum.inl (k, j))))
    (ζ := fun i j (n : GaussianNoiseIndex → ℝ) ↦ n (Sum.inr (Sum.inr (i, j))))
    isStandardGaussianFamily_fullGaussian a.1 a.2 hca hp i j
  dsimp only at hInt
  have heq : (fun ω : GaussianNoiseIndex → ℝ ↦ |limUnder atTop fun n ↦
      separateGaussianSum (fun _ : GaussianNoiseIndex → ℝ ↦ a.1) (fun k _ ↦ a.2 k)
        (fun k i n ↦ n (Sum.inl (k, i))) (fun k j n ↦ n (Sum.inr (Sum.inl (k, j))))
        (fun i j n ↦ n (Sum.inr (Sum.inr (i, j)))) n i j ω| ^ p) =
      (fun ω ↦ |fullLimitArray a ω i j| ^ p) := by
    funext ω
    rw [fullLimitArray_eq_canonical_limit]
  rw [heq] at hInt
  exact hInt

end Kallenberg.Internal.Exchangeability
