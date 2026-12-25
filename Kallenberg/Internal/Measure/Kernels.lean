/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Auxiliary results for `Kallenberg.Kernel.Disintegration` -/

@[expose] public section

namespace Kallenberg.Internal.Measure

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- Undoing a kernel density at a point where it is positive and finite. -/
theorem withDensity_withDensity_inv_apply {κ : Kernel α β} [IsSFiniteKernel κ]
    {j : α → β → ℝ≥0∞} (hj : Measurable (Function.uncurry j)) (a : α)
    (h0 : ∀ b, j a b ≠ 0) (htop : ∀ b, j a b ≠ ∞) :
    ((κ.withDensity j) a).withDensity (fun b ↦ (j a b)⁻¹) = κ a := by
  have hja : Measurable (j a) := hj.comp measurable_prodMk_left
  rw [Kernel.withDensity_apply _ hj, ← withDensity_mul _ hja
    (show Measurable fun b ↦ (j a b)⁻¹ from hja.inv)]
  have : (j a * fun b ↦ (j a b)⁻¹) = 1 := by
    funext b
    simp only [Pi.mul_apply, Pi.one_apply]
    exact ENNReal.mul_inv_cancel (h0 b) (htop b)
  rw [this, MeasureTheory.withDensity_one]

/-- Uniqueness of disintegrations for s-finite kernels, when the first kernel admits a jointly
measurable positive density with finite row integrals (joint σ-finiteness, as before Lemma 3.2
of [kallenberg2021]) and the base measure is σ-finite. -/
theorem ae_eq_of_compProd_eq_of_density [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ : Measure α} [SigmaFinite μ] {κ η : Kernel α β} [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (f : α × β → ℝ≥0∞) (hf : Measurable f) (hfpos : ∀ x, 0 < f x)
    (hfin : ∀ a, ∫⁻ b, f (a, b) ∂κ a < ∞) (h : μ ⊗ₘ κ = μ ⊗ₘ η) : κ =ᵐ[μ] η := by
  let f₁ : α × β → ℝ≥0∞ := fun x ↦ min (f x) 1
  have hf₁m : Measurable f₁ := hf.min measurable_const
  have hf₁pos : ∀ x, f₁ x ≠ 0 := fun x ↦ (lt_min (hfpos x) one_pos).ne'
  have hf₁top : ∀ x, f₁ x ≠ ∞ := fun x ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let F : α → ℝ≥0∞ := fun a ↦ ∫⁻ b, f₁ (a, b) ∂κ a
  let G : α → ℝ≥0∞ := fun a ↦ ∫⁻ b, f₁ (a, b) ∂η a
  have hFm : Measurable F := hf₁m.lintegral_kernel_prod_right'
  have hGm : Measurable G := hf₁m.lintegral_kernel_prod_right'
  have hFfin : ∀ a, F a ≠ ∞ := fun a ↦
    ne_top_of_le_ne_top (hfin a).ne (lintegral_mono fun b ↦ min_le_left _ _)
  have hFG : F =ᵐ[μ] G := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hFm hGm fun A hA _ ↦ ?_
    have key : ∀ (ξ : Kernel α β) [IsSFiniteKernel ξ],
        ∫⁻ x, (A ×ˢ Set.univ).indicator f₁ x ∂(μ ⊗ₘ ξ) =
          ∫⁻ a in A, ∫⁻ b, f₁ (a, b) ∂ξ a ∂μ := by
      intro ξ _
      rw [Measure.lintegral_compProd (hf₁m.indicator (hA.prod MeasurableSet.univ)),
        ← lintegral_indicator hA]
      refine lintegral_congr fun a ↦ ?_
      by_cases ha : a ∈ A
      · simp [ha]
      · simp [ha]
    calc ∫⁻ a in A, F a ∂μ = ∫⁻ x, (A ×ˢ Set.univ).indicator f₁ x ∂(μ ⊗ₘ κ) := (key κ).symm
      _ = ∫⁻ x, (A ×ˢ Set.univ).indicator f₁ x ∂(μ ⊗ₘ η) := by rw [h]
      _ = ∫⁻ a in A, G a ∂μ := key η
  have hinvle : ∀ c : ℝ≥0∞, c * (1 + c)⁻¹ ≤ 1 := fun c ↦ by
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
  have hinvtop : ∀ c : ℝ≥0∞, (1 + c)⁻¹ ≠ ∞ := fun c ↦ ENNReal.inv_ne_top.2 (by simp)
  let k : α → β → ℝ≥0∞ := fun a b ↦ f₁ (a, b) * (1 + F a)⁻¹
  let k' : α → β → ℝ≥0∞ := fun a b ↦ f₁ (a, b) * (1 + G a)⁻¹
  have hkm : Measurable (Function.uncurry k) :=
    hf₁m.mul (measurable_const.add (hFm.comp measurable_fst)).inv
  have hk'm : Measurable (Function.uncurry k') :=
    hf₁m.mul (measurable_const.add (hGm.comp measurable_fst)).inv
  have : IsSFiniteKernel (κ.withDensity k) :=
    Kernel.IsSFiniteKernel.withDensity _ fun a b ↦ ENNReal.mul_ne_top (hf₁top _) (hinvtop _)
  have : IsSFiniteKernel (η.withDensity k') :=
    Kernel.IsSFiniteKernel.withDensity _ fun a b ↦ ENNReal.mul_ne_top (hf₁top _) (hinvtop _)
  have : IsFiniteKernel (κ.withDensity k) := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun a ↦ ?_⟩⟩
    rw [Kernel.withDensity_apply _ hkm, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_mul_const' _ _ (hinvtop _)]
    exact hinvle _
  have : IsFiniteKernel (η.withDensity k') := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun a ↦ ?_⟩⟩
    rw [Kernel.withDensity_apply _ hk'm, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_mul_const' _ _ (hinvtop _)]
    exact hinvle _
  obtain ⟨g, hgpos, hgm, hgint⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hgm' : Measurable fun a ↦ (g a : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hgm
  have : IsFiniteMeasure (μ.withDensity fun a ↦ (g a : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity (hgint.trans ENNReal.one_lt_top).ne
  have hN : ∀ᵐ x ∂(μ ⊗ₘ κ), F x.1 = G x.1 := by
    rw [Measure.ae_compProd_iff (p := fun x ↦ F x.1 = G x.1) (measurableSet_eq_fun (hFm.comp measurable_fst)
      (hGm.comp measurable_fst))]
    exact hFG.mono fun a ha ↦ Filter.Eventually.of_forall fun _ ↦ ha
  have heq : (μ.withDensity fun a ↦ (g a : ℝ≥0∞)) ⊗ₘ κ.withDensity k =
      (μ.withDensity fun a ↦ (g a : ℝ≥0∞)) ⊗ₘ η.withDensity k' := by
    rw [Measure.withDensity_compProd_withDensity hgm' hkm,
      Measure.withDensity_compProd_withDensity hgm' hk'm, ← h]
    refine withDensity_congr_ae (hN.mono fun x hx ↦ ?_)
    simp only [k, k', hx]
  have hae := Kernel.ae_eq_of_compProd_eq heq
  have hac : μ ≪ μ.withDensity fun a ↦ (g a : ℝ≥0∞) :=
    withDensity_absolutelyContinuous' hgm'.aemeasurable
      (Filter.Eventually.of_forall fun a ↦ by simpa using (hgpos a).ne')
  filter_upwards [hac.ae_le hae, hFG] with a ha hFGa
  have hk : k a = k' a := by
    funext b
    simp only [k, k', hFGa]
  rw [← withDensity_withDensity_inv_apply (κ := κ) hkm a
      (fun b ↦ (ENNReal.mul_pos (hf₁pos _) (ENNReal.inv_ne_zero.2 (by simpa using hFfin a))).ne')
      (fun b ↦ ENNReal.mul_ne_top (hf₁top _) (hinvtop _)),
    ← withDensity_withDensity_inv_apply (κ := η) hk'm a
      (fun b ↦ (ENNReal.mul_pos (hf₁pos _)
        (ENNReal.inv_ne_zero.2 (by simpa [← hFGa] using hFfin a))).ne')
      (fun b ↦ ENNReal.mul_ne_top (hf₁top _) (hinvtop _)), ha]
  simp only [hk]

/-- An s-finite kernel with a jointly measurable positive density of finite row integrals is
pointwise mutually absolutely continuous with a finite kernel. -/
theorem exists_isFiniteKernel_equiv {κ : Kernel α β} [IsSFiniteKernel κ]
    (f : α × β → ℝ≥0∞) (hf : Measurable f) (hfpos : ∀ x, 0 < f x)
    (hfin : ∀ a, ∫⁻ b, f (a, b) ∂κ a < ∞) :
    ∃ κ' : Kernel α β, IsFiniteKernel κ' ∧ ∀ a, κ a ≪ κ' a ∧ κ' a ≪ κ a := by
  let f₁ : α × β → ℝ≥0∞ := fun x ↦ min (f x) 1
  have hf₁m : Measurable f₁ := hf.min measurable_const
  have hf₁pos : ∀ x, f₁ x ≠ 0 := fun x ↦ (lt_min (hfpos x) one_pos).ne'
  let F : α → ℝ≥0∞ := fun a ↦ ∫⁻ b, f₁ (a, b) ∂κ a
  have hFm : Measurable F := hf₁m.lintegral_kernel_prod_right'
  have hFfin : ∀ a, F a ≠ ∞ := fun a ↦
    ne_top_of_le_ne_top (hfin a).ne (lintegral_mono fun b ↦ min_le_left _ _)
  let k : α → β → ℝ≥0∞ := fun a b ↦ f₁ (a, b) * (1 + F a)⁻¹
  have hkm : Measurable (Function.uncurry k) :=
    hf₁m.mul (measurable_const.add (hFm.comp measurable_fst)).inv
  have hinvtop : ∀ c : ℝ≥0∞, (1 + c)⁻¹ ≠ ∞ := fun c ↦ ENNReal.inv_ne_top.2 (by simp)
  refine ⟨κ.withDensity k, ⟨⟨1, ENNReal.one_lt_top, fun a ↦ ?_⟩⟩,
    fun a ↦ ⟨?_, Kernel.withDensity_absolutelyContinuous _ _⟩⟩
  · rw [Kernel.withDensity_apply _ hkm, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_mul_const' _ _ (hinvtop _), ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
  · have hka : Measurable (k a) := hkm.comp measurable_prodMk_left
    rw [Kernel.withDensity_apply _ hkm]
    exact withDensity_absolutelyContinuous' hka.aemeasurable
      (Filter.Eventually.of_forall fun b ↦ (ENNReal.mul_pos (hf₁pos _)
        (ENNReal.inv_ne_zero.2 (by simpa using hFfin a))).ne')

/-- An s-finite kernel with a jointly measurable positive density of finite row integrals becomes
a finite kernel after multiplication by a jointly measurable, positive and finite density. -/
theorem exists_density_isFiniteKernel {κ : Kernel α β} [IsSFiniteKernel κ]
    (f : α × β → ℝ≥0∞) (hf : Measurable f) (hfpos : ∀ x, 0 < f x)
    (hfin : ∀ a, ∫⁻ b, f (a, b) ∂κ a < ∞) :
    ∃ k : α → β → ℝ≥0∞, Measurable (Function.uncurry k) ∧ (∀ a b, k a b ≠ 0) ∧
      (∀ a b, k a b ≠ ∞) ∧ IsFiniteKernel (κ.withDensity k) := by
  let f₁ : α × β → ℝ≥0∞ := fun x ↦ min (f x) 1
  have hf₁m : Measurable f₁ := hf.min measurable_const
  have hf₁pos : ∀ x, f₁ x ≠ 0 := fun x ↦ (lt_min (hfpos x) one_pos).ne'
  have hf₁top : ∀ x, f₁ x ≠ ∞ := fun x ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let F : α → ℝ≥0∞ := fun a ↦ ∫⁻ b, f₁ (a, b) ∂κ a
  have hFm : Measurable F := hf₁m.lintegral_kernel_prod_right'
  have hFfin : ∀ a, F a ≠ ∞ := fun a ↦
    ne_top_of_le_ne_top (hfin a).ne (lintegral_mono fun b ↦ min_le_left _ _)
  let k : α → β → ℝ≥0∞ := fun a b ↦ f₁ (a, b) * (1 + F a)⁻¹
  have hkm : Measurable (Function.uncurry k) :=
    hf₁m.mul (measurable_const.add (hFm.comp measurable_fst)).inv
  have hinvtop : ∀ c : ℝ≥0∞, (1 + c)⁻¹ ≠ ∞ := fun c ↦ ENNReal.inv_ne_top.2 (by simp)
  refine ⟨k, hkm, fun a b ↦ (ENNReal.mul_pos (hf₁pos _)
      (ENNReal.inv_ne_zero.2 (by simpa using hFfin a))).ne',
    fun a b ↦ ENNReal.mul_ne_top (hf₁top _) (hinvtop _), ⟨⟨1, ENNReal.one_lt_top, fun a ↦ ?_⟩⟩⟩
  rw [Kernel.withDensity_apply _ hkm, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_mul_const' _ _ (hinvtop _), ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)

/-- The first marginal of a kernel as in `exists_isFiniteKernel_equiv` is pointwise mutually
absolutely continuous with a finite kernel. -/
theorem exists_isFiniteKernel_equiv_fst {γ : Type*} {mγ : MeasurableSpace γ}
    {ξ : Kernel α (β × γ)} [IsSFiniteKernel ξ]
    (f : α × (β × γ) → ℝ≥0∞) (hf : Measurable f) (hfpos : ∀ x, 0 < f x)
    (hfin : ∀ a, ∫⁻ b, f (a, b) ∂ξ a < ∞) :
    ∃ ξ' : Kernel α β, IsFiniteKernel ξ' ∧ ∀ a, ξ.fst a ≪ ξ' a ∧ ξ' a ≪ ξ.fst a := by
  obtain ⟨η', _, hη'⟩ := exists_isFiniteKernel_equiv f hf hfpos hfin
  exact ⟨η'.fst, inferInstance, fun a ↦ by
    rw [Kernel.fst_apply, Kernel.fst_apply]
    exact ⟨(hη' a).1.map measurable_fst, (hη' a).2.map measurable_fst⟩⟩

/-- Absolute continuity of composition-products with a common base measure gives almost
everywhere absolute continuity of the kernels, for kernels equivalent to finite kernels. -/
theorem ae_absolutelyContinuous_of_compProd [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ : Measure α} [SFinite μ] {κ η : Kernel α β} [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (hκ : ∃ κ' : Kernel α β, IsFiniteKernel κ' ∧ ∀ a, κ a ≪ κ' a ∧ κ' a ≪ κ a)
    (hη : ∃ η' : Kernel α β, IsFiniteKernel η' ∧ ∀ a, η a ≪ η' a ∧ η' a ≪ η a)
    (h : μ ⊗ₘ κ ≪ μ ⊗ₘ η) : ∀ᵐ a ∂μ, κ a ≪ η a := by
  obtain ⟨κ', _, hκ'⟩ := hκ
  obtain ⟨η', _, hη'⟩ := hη
  have h1 : μ ⊗ₘ κ' ≪ μ ⊗ₘ η' :=
    ((Measure.AbsolutelyContinuous.compProd_right
      (Filter.Eventually.of_forall fun a ↦ (hκ' a).2)).trans h).trans
      (Measure.AbsolutelyContinuous.compProd_right (Filter.Eventually.of_forall fun a ↦ (hη' a).1))
  filter_upwards [h1.kernel_of_compProd] with a ha
  exact ((hκ' a).1.trans ha).trans (hη' a).2

/-- The image of `μ ⊗ₘ κ` under `(a, (b, c)) ↦ (a, b)` is `μ ⊗ₘ κ.fst`. -/
theorem compProd_map_fst {γ : Type*} {mγ : MeasurableSpace γ} (μ : Measure α) [SFinite μ]
    (κ : Kernel α (β × γ)) [IsSFiniteKernel κ] :
    (μ ⊗ₘ κ).map (fun x ↦ (x.1, x.2.1)) = μ ⊗ₘ κ.fst := by
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA, Measure.compProd_apply (hA.preimage (by fun_prop)),
    Measure.compProd_apply hA]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.fst_apply' _ _ (measurable_prodMk_left hA)]
  rfl

/-- The image of `μ ⊗ₘ κ` under `(a, (b, c)) ↦ (a, c)` is `μ ⊗ₘ κ.snd`. -/
theorem compProd_map_snd {γ : Type*} {mγ : MeasurableSpace γ} (μ : Measure α) [SFinite μ]
    (κ : Kernel α (β × γ)) [IsSFiniteKernel κ] :
    (μ ⊗ₘ κ).map (fun x ↦ (x.1, x.2.2)) = μ ⊗ₘ κ.snd := by
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA, Measure.compProd_apply (hA.preimage (by fun_prop)),
    Measure.compProd_apply hA]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.snd_apply' _ _ (measurable_prodMk_left hA)]
  rfl

/-- Swapping the first two coordinates of a composition-product with a swapped kernel. -/
theorem compProd_comap_swap_map {γ : Type*} {mγ : MeasurableSpace γ} (ν : Measure (β × α))
    [SFinite ν] (κ : Kernel (α × β) γ) [IsSFiniteKernel κ] :
    (ν ⊗ₘ κ.comap Prod.swap measurable_swap).map (fun x ↦ ((x.1.2, x.1.1), x.2)) =
      (ν.map Prod.swap) ⊗ₘ κ := by
  ext A hA
  rw [Measure.map_apply (by fun_prop) hA, Measure.compProd_apply (hA.preimage (by fun_prop)),
    Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) measurable_swap]
  rfl

/-- Monotonicity of `withDensity` in the measure. -/
theorem withDensity_mono_measure {m₁ m₂ : Measure α} (h : m₁ ≤ m₂) (f : α → ℝ≥0∞) :
    m₁.withDensity f ≤ m₂.withDensity f := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [withDensity_apply _ hA, withDensity_apply _ hA]
  exact lintegral_mono' (Measure.restrict_mono subset_rfl h) le_rfl

/-- A density bounded by one decreases the measure. -/
theorem withDensity_le_self_of_le_one {m : Measure α} {f : α → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) :
    m.withDensity f ≤ m := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [withDensity_apply _ hA]
  calc ∫⁻ x in A, f x ∂m ≤ ∫⁻ _ in A, 1 ∂m := lintegral_mono hf
    _ = m A := by rw [lintegral_one, Measure.restrict_apply_univ]

/-- Comparison of disintegrations, finite case: if `μ ⊗ₘ κ ≤ μ ⊗ₘ η` with `μ` finite and `η` a
finite kernel, then `κ ≤ η` almost everywhere. -/
theorem ae_le_of_compProd_le_of_isFiniteKernel
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ : Measure α} [IsFiniteMeasure μ] {κ η : Kernel α β} [IsSFiniteKernel κ]
    [IsFiniteKernel η] (h : μ ⊗ₘ κ ≤ μ ⊗ₘ η) : ∀ᵐ a ∂μ, κ a ≤ η a := by
  have : IsFiniteMeasure (μ ⊗ₘ κ) := isFiniteMeasure_of_le _ h
  have hrm : Measurable ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η)) := Measure.measurable_rnDeriv _ _
  have hr : (μ ⊗ₘ η).withDensity ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η)) = μ ⊗ₘ κ :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le h)
  have hr1 : (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) ≤ᵐ[μ ⊗ₘ η] 1 := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hrm fun A hA _ ↦ ?_
    rw [← withDensity_apply _ hA, hr]
    simpa using Measure.le_iff'.1 h A
  let j : α → β → ℝ≥0∞ := fun a b ↦ min ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) (a, b)) 1
  have hjm : Measurable (Function.uncurry j) := hrm.min measurable_const
  have hj1 : ∀ a b, j a b ≤ 1 := fun a b ↦ min_le_right _ _
  have : IsSFiniteKernel (η.withDensity j) :=
    Kernel.IsSFiniteKernel.withDensity _ fun a b ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hj1 a b)
  have heq : μ ⊗ₘ η.withDensity j = μ ⊗ₘ κ := by
    rw [Measure.compProd_withDensity hjm, ← hr]
    exact withDensity_congr_ae (hr1.mono fun x hx ↦ min_eq_left hx)
  have hfin : ∀ a, ∫⁻ _, (1 : ℝ≥0∞) ∂(η.withDensity j a) < ∞ := by
    intro a
    rw [lintegral_one]
    refine lt_of_le_of_lt ?_ (measure_lt_top (η a) Set.univ)
    rw [Kernel.withDensity_apply _ hjm]
    exact Measure.le_iff'.1 (withDensity_le_self_of_le_one (hj1 a)) Set.univ
  have hae := ae_eq_of_compProd_eq_of_density (κ := η.withDensity j) (η := κ) (fun _ ↦ 1)
    measurable_const (fun _ ↦ one_pos) hfin heq
  filter_upwards [hae] with a ha
  rw [← ha, Kernel.withDensity_apply _ hjm]
  exact withDensity_le_self_of_le_one (hj1 a)

/-- Comparison of disintegrations: if `μ ⊗ₘ κ ≤ μ ⊗ₘ η` with `μ` σ-finite and `η` admitting a
jointly measurable positive density with finite row integrals, then `κ ≤ η` almost everywhere. -/
theorem ae_le_of_compProd_le_of_density [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ : Measure α} [SigmaFinite μ] {κ η : Kernel α β} [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (f : α × β → ℝ≥0∞) (hf : Measurable f) (hfpos : ∀ x, 0 < f x)
    (hfin : ∀ a, ∫⁻ b, f (a, b) ∂η a < ∞) (h : μ ⊗ₘ κ ≤ μ ⊗ₘ η) : ∀ᵐ a ∂μ, κ a ≤ η a := by
  obtain ⟨k, hkm, hk0, hktop, hkfin⟩ := exists_density_isFiniteKernel f hf hfpos hfin
  have : IsSFiniteKernel (κ.withDensity k) := Kernel.IsSFiniteKernel.withDensity _ hktop
  obtain ⟨g, hgpos, hgm, hgint⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hgm' : Measurable fun a ↦ (g a : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hgm
  have : IsFiniteMeasure (μ.withDensity fun a ↦ (g a : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity (hgint.trans ENNReal.one_lt_top).ne
  have hle : (μ.withDensity fun a ↦ (g a : ℝ≥0∞)) ⊗ₘ κ.withDensity k ≤
      (μ.withDensity fun a ↦ (g a : ℝ≥0∞)) ⊗ₘ η.withDensity k := by
    rw [Measure.withDensity_compProd_withDensity hgm' hkm,
      Measure.withDensity_compProd_withDensity hgm' hkm]
    exact withDensity_mono_measure h _
  have hae := ae_le_of_compProd_le_of_isFiniteKernel hle
  have hac : μ ≪ μ.withDensity fun a ↦ (g a : ℝ≥0∞) :=
    withDensity_absolutelyContinuous' hgm'.aemeasurable
      (Filter.Eventually.of_forall fun a ↦ by simpa using (hgpos a).ne')
  filter_upwards [hac.ae_le hae] with a ha
  rw [← withDensity_withDensity_inv_apply (κ := κ) hkm a (hk0 a) (hktop a),
    ← withDensity_withDensity_inv_apply (κ := η) hkm a (hk0 a) (hktop a)]
  exact withDensity_mono_measure ha _

end Kallenberg.Internal.Measure
