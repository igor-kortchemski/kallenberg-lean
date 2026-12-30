/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.ClosedChain
public import Kallenberg.Internal.MalliavinCalculus.GaussianStein
public import Kallenberg.Internal.MalliavinCalculus.MehlerGradient
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Auxiliary results: Recovering the stronger graph norm

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`.

The derivative graphs for the exponents `r ≤ p` agree on the pairs with both components in `L^p`.
The proof clips the approximants in the `L^r` graph, averages them over an independent Gaussian
copy, which makes them and their derivatives uniformly bounded, and removes the averaging and then
the clipping in `L^p`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The derivative graph for a larger exponent is contained in the graph for a smaller one. -/
private lemma hasMalliavinDerivative_mono {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {r p : ℝ≥0∞} (hrp : r ≤ p) {ξ : Ω → ℝ} {U : Ω → H} (h : HasMalliavinDerivative ζ P p ξ U) :
    HasMalliavinDerivative ζ P r ξ U := by
  obtain ⟨hξ, hU, X, V, hS, hX, hV⟩ := h
  exact ⟨⟨hξ.1.mono_exponent hrp, hξ.2⟩, ⟨hU.1.mono_exponent hrp, hU.2⟩, X, V, hS,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hX (fun _ ↦ zero_le)
      (fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hrp),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV (fun _ ↦ zero_le)
      (fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hrp)⟩

/-- A uniformly bounded sequence converging in `L¹` converges in every `L^p`, for `1 ≤ p < ∞`. -/
private lemma tendsto_eLpNorm_of_bounded {E : Type*} [NormedAddCommGroup E] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {X : ℕ → Ω → E} {x : Ω → E} {K : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (X n) P) (hK : ∀ n w, ‖X n w‖ ≤ K)
    (hl : Tendsto (fun n ↦ eLpNorm (X n - x) 1 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (X n - x) p P) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hmeas : TendstoInMeasure P (fun n ↦ X (ns n)) atTop x :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hl.comp hns)
  obtain ⟨ms, -, hms⟩ := hmeas.exists_seq_tendsto_ae
  exact ⟨ms, GraphLimits.dominated hp hp_top (fun n ↦ hm (ns (ms n))) (memLp_const K)
    (fun n ↦ .of_forall (hK (ns (ms n)))) hms⟩

/-- The partial derivatives of a scalar function composed with a function of finitely many
coordinates. -/
private lemma partialDeriv_scalar_comp {n : ℕ} {c : ℝ → ℝ} {f : (Fin n → ℝ) → ℝ} (hc : ContDiff ℝ 1 c)
    (hf : ContDiff ℝ 1 f) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (c ∘ f) x = deriv c (f x) * partialDeriv i f x := by
  rw [partialDeriv, fderiv_comp x hc.differentiable_one.differentiableAt hf.differentiable_one.differentiableAt,
    ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]
  rfl

/-- Clipping by a scalar `C¹` function with bounded derivative: the `L¹` graph approximants of
`(ξ, U)` give explicit clipped presentations converging in `L¹` to `(c ∘ ξ, (c' ∘ ξ) • U)`. -/
private lemma exists_clipped {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P)
    {ξ : Ω → ℝ} {U : Ω → H} (h : HasMalliavinDerivative ζ P 1 ξ U) {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c) {B : ℝ}
    (hB : ∀ x, |deriv c x| ≤ B) :
    ∃ (n : ℕ → ℕ) (h : ∀ k, Fin (n k) → H) (f : ∀ k, (Fin (n k) → ℝ) → ℝ),
      (∀ k, ContDiff ℝ 1 (c ∘ f k)) ∧ (∀ k, ∃ L : ℝ, ∀ i x, ‖partialDeriv i (c ∘ f k) x‖ ≤ L) ∧
      Tendsto (fun k ↦ eLpNorm (fun w ↦ (c ∘ f k) (fun i ↦ ζ (h k i) w) - c (ξ w)) 1 P) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun w ↦ ∑ i, partialDeriv i (c ∘ f k) (fun j ↦ ζ (h k j) w) • h k i -
        deriv c (ξ w) • U w) 1 P) atTop (𝓝 0) := by
  obtain ⟨hξ, hU, X, V, hS, hXlim, hVlim⟩ := h
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hdc : Continuous (deriv c) := hc.continuous_deriv_one
  have hXm (k : ℕ) : AEStronglyMeasurable (X k) P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ ENNReal.one_ne_top
      (hS k)).1.1.aestronglyMeasurable
  have hVm (k : ℕ) : AEStronglyMeasurable (V k) P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ ENNReal.one_ne_top
      (hS k)).2.1.1.aestronglyMeasurable
  have hξm := hξ.1.aestronglyMeasurable
  have hUm := hU.1.aestronglyMeasurable
  have hmeasure : TendstoInMeasure P X atTop ξ :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hXlim
  obtain ⟨φ, hφ, hφae⟩ := hmeasure.exists_seq_tendsto_ae
  have hLip (x y : ℝ) : ‖c x - c y‖ ≤ B * ‖x - y‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun z _ ↦ hc.differentiable_one.differentiableAt) (fun z _ ↦ hB z) convex_univ
      (Set.mem_univ y) (Set.mem_univ x)
  have hmul {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
      Tendsto (fun k ↦ ENNReal.ofReal B * u k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hu (Or.inr ENNReal.ofReal_ne_top)
  -- the clipped variables
  have hY : Tendsto (fun k ↦ eLpNorm (fun w ↦ c (X (φ k) w) - c (ξ w)) 1 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hmul (hXlim.comp hφ.tendsto_atTop)) (fun _ ↦ zero_le) fun k ↦ ?_
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hc.continuous.comp_aestronglyMeasurable (hXm _)).sub (hc.continuous.comp_aestronglyMeasurable hξm))
      (.of_forall fun w ↦ hLip _ _) 1
  -- the clipped derivatives
  let A : ℕ → Ω → H := fun k w ↦ deriv c (X (φ k) w) • (V (φ k) w - U w)
  let D : ℕ → Ω → H := fun k w ↦ deriv c (X (φ k) w) • U w
  have hA : Tendsto (fun k ↦ eLpNorm (A k) 1 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hmul (hVlim.comp hφ.tendsto_atTop)) (fun _ ↦ zero_le) fun k ↦ ?_
    have hAm : AEStronglyMeasurable (A k) P :=
      (hdc.comp_aestronglyMeasurable (hXm _)).smul ((hVm _).sub hUm)
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hAm (.of_forall fun w ↦ ?_) 1
    simp only [A, norm_smul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have hD : Tendsto (fun k ↦ eLpNorm (D k - fun w ↦ deriv c (ξ w) • U w) 1 P) atTop (𝓝 0) := by
    refine GraphLimits.dominated le_rfl ENNReal.one_ne_top (B := fun w ↦ B * ‖U w‖)
      (fun k ↦ (hdc.comp_aestronglyMeasurable (hXm _)).smul hUm) (hU.1.norm.const_mul B)
      (fun k ↦ .of_forall fun w ↦ ?_) ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    · filter_upwards [hφae] with w hw
      exact ((hdc.tendsto _).comp hw).smul_const (U w)
  have hZ : Tendsto (fun k ↦ eLpNorm (fun w ↦ deriv c (X (φ k) w) • V (φ k) w - deriv c (ξ w) • U w) 1 P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hA.add hD) (fun _ ↦ zero_le) fun k ↦ ?_
    have hdecomp : (fun w ↦ deriv c (X (φ k) w) • V (φ k) w - deriv c (ξ w) • U w) =
        A k + (D k - fun w ↦ deriv c (ξ w) • U w) := by
      funext w
      simp only [A, D, Pi.add_apply, Pi.sub_apply, smul_sub]
      abel
    rw [hdecomp]
    exact eLpNorm_add_le le_rfl
  choose n a f hf hfb hXeq hVeq using hS
  refine ⟨fun k ↦ n (φ k), fun k ↦ a (φ k), fun k ↦ f (φ k), fun k ↦ hc.comp (hf _), fun k ↦ ?_, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := hfb (φ k)
    refine ⟨B * L, fun i x ↦ ?_⟩
    rw [partialDeriv_scalar_comp hc (hf _), norm_mul]
    exact mul_le_mul (hB _) (hL i x) (norm_nonneg _) hB0
  · refine hY.congr fun k ↦ ?_
    rw [hXeq (φ k)]
    rfl
  · refine hZ.congr fun k ↦ ?_
    congr 1
    funext w
    rw [hXeq (φ k), hVeq (φ k), Finset.smul_sum]
    simp only [partialDeriv_scalar_comp hc (hf _), mul_smul]

/-- Gaussian averaging at a fixed angle carries an `L¹` limit of uniformly bounded smooth cylinders,
whose limiting path functions are in `L^p`, into the `L^p` derivative graph. -/
private lemma hasMalliavinDerivative_avg {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [CompleteSpace H] [SeparableSpace H] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {F : (H → ℝ) → ℝ} {G : (H → ℝ) → H}
    (hF : MemLp F p (P.map fun x h ↦ ζ h x)) (hG : MemLp G p (P.map fun x h ↦ ζ h x))
    {n : ℕ → ℕ} {h : ∀ k, Fin (n k) → H} {f : ∀ k, (Fin (n k) → ℝ) → ℝ} {C : ℝ}
    (hf : ∀ k, ContDiff ℝ 1 (f k)) (hfb : ∀ k, ∃ L : ℝ, ∀ i x, ‖partialDeriv i (f k) x‖ ≤ L)
    (hC : ∀ k x, |f k x| ≤ C)
    (hFlim : Tendsto (fun k ↦ eLpNorm (fun w ↦ f k (fun i ↦ ζ (h k i) w) - F (fun h ↦ ζ h w)) 1 P)
      atTop (𝓝 0))
    (hGlim : Tendsto (fun k ↦ eLpNorm (fun w ↦ ∑ i, partialDeriv i (f k) (fun j ↦ ζ (h k j) w) • h k i -
      G (fun h ↦ ζ h w)) 1 P) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hu : a ^ 2 + b ^ 2 = 1) :
    HasMalliavinDerivative ζ P p (GaussianRotation.avg ζ P a b F)
      (fun x ↦ a • GaussianRotation.avg ζ P a b G x) := by
  have hT : Measurable (fun x h ↦ ζ h x) := Measurable.of_eval hζm
  let Fs : ℕ → (H → ℝ) → ℝ := fun k z ↦ f k (fun i ↦ z (h k i))
  let Gs : ℕ → (H → ℝ) → H := fun k z ↦ ∑ i, partialDeriv i (f k) (fun j ↦ z (h k j)) • h k i
  have hcyl (k : ℕ) : HasMalliavinDerivative ζ P 1 (fun w ↦ Fs k (fun h ↦ ζ h w))
      (fun w ↦ Gs k (fun h ↦ ζ h w)) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ ENNReal.one_ne_top
      ⟨n k, h k, f k, hf k, hfb k, rfl, rfl⟩
  have hproj (k : ℕ) : Measurable (fun (z : H → ℝ) (j : Fin (n k)) ↦ z (h k j)) := by fun_prop
  have hFsm (k : ℕ) : StronglyMeasurable (Fs k) :=
    (hf k).continuous.stronglyMeasurable.comp_measurable (hproj k)
  have hGsm (k : ℕ) : StronglyMeasurable (Gs k) := by
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hcont : Continuous (partialDeriv i (f k)) := by
      change Continuous fun z ↦ fderiv ℝ (f k) z (Pi.single i 1)
      exact (contDiff_one_iff_fderiv.mp (hf k)).2.clm_apply continuous_const
    exact (hcont.stronglyMeasurable.comp_measurable (hproj k)).smul_const (h k i)
  have hFs1 (k : ℕ) : MemLp (Fs k) 1 (P.map fun x h ↦ ζ h x) :=
    (memLp_map_measure_iff (hFsm k).aestronglyMeasurable hT.aemeasurable).2 (hcyl k).1.1
  have hGs1 (k : ℕ) : MemLp (Gs k) 1 (P.map fun x h ↦ ζ h x) :=
    (memLp_map_measure_iff (hGsm k).aestronglyMeasurable hT.aemeasurable).2 (hcyl k).2.1.1
  have hF1 := hF.mono_exponent hp
  have hG1 := hG.mono_exponent hp
  have hXlim : Tendsto (fun k ↦ eLpNorm (GaussianRotation.avg ζ P a b (Fs k) -
      GaussianRotation.avg ζ P a b F) 1 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFlim (fun _ ↦ zero_le) fun k ↦ ?_
    refine (GaussianRotation.contract hζ hζm le_rfl ENNReal.one_ne_top hu (hFs1 k) hF1).trans (le_of_eq ?_)
    exact eLpNorm_map_measure ((hFs1 k).sub hF1).aestronglyMeasurable hT.aemeasurable
  have hVlim : Tendsto (fun k ↦ eLpNorm ((fun x ↦ a • GaussianRotation.avg ζ P a b (Gs k) x) -
      fun x ↦ a • GaussianRotation.avg ζ P a b G x) 1 P) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ ‖a‖ₑ * eLpNorm (fun w ↦
        ∑ i, partialDeriv i (f k) (fun j ↦ ζ (h k j) w) • h k i - G (fun h ↦ ζ h w)) 1 P) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hGlim (Or.inr enorm_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le) fun k ↦ ?_
    have heq : ((fun x ↦ a • GaussianRotation.avg ζ P a b (Gs k) x) -
        fun x ↦ a • GaussianRotation.avg ζ P a b G x) =
        a • (GaussianRotation.avg ζ P a b (Gs k) - GaussianRotation.avg ζ P a b G) := by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_sub]
    rw [heq]
    refine eLpNorm_const_smul_le.trans (mul_le_mul_right ?_ _)
    refine (GaussianRotation.contract hζ hζm le_rfl ENNReal.one_ne_top hu (hGs1 k) hG1).trans (le_of_eq ?_)
    exact eLpNorm_map_measure ((hGs1 k).sub hG1).aestronglyMeasurable hT.aemeasurable
  have havg (k : ℕ) := MehlerGradient.average hζ hζm ha hb (h k) (f k) (hf k) (hfb k) (hC k)
  have hsm (k : ℕ) : HasMalliavinDerivative ζ P p (GaussianRotation.avg ζ P a b (Fs k))
      (fun x ↦ a • GaussianRotation.avg ζ P a b (Gs k) x) :=
    hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal hζ hp_top (havg k).1
  exact SmoothCore.closed hζm hp hp_top _ _ _ _ hsm
    (tendsto_eLpNorm_of_bounded hp hp_top (fun k ↦ (hsm k).1.1.aestronglyMeasurable)
      (fun k x ↦ ((havg k).2 x).1) hXlim)
    (tendsto_eLpNorm_of_bounded hp hp_top (fun k ↦ (hsm k).2.1.1.aestronglyMeasurable)
      (fun k x ↦ ((havg k).2 x).2) hVlim)

/-- An `L¹` limit of uniformly bounded smooth cylinders and their derivatives is in the `L^p`
derivative graph as soon as both limits are in `L^p`. -/
private lemma hasMalliavinDerivative_of_bounded {ζ : H → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    [CompleteSpace H] [SeparableSpace H] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {X : Ω → ℝ} {V : Ω → H} (hX : MemGaussianLp ζ X p P)
    (hV : MemGaussianLp ζ V p P)
    {n : ℕ → ℕ} {h : ∀ k, Fin (n k) → H} {f : ∀ k, (Fin (n k) → ℝ) → ℝ} {C : ℝ}
    (hf : ∀ k, ContDiff ℝ 1 (f k)) (hfb : ∀ k, ∃ L : ℝ, ∀ i x, ‖partialDeriv i (f k) x‖ ≤ L)
    (hC : ∀ k x, |f k x| ≤ C)
    (hXlim : Tendsto (fun k ↦ eLpNorm (fun w ↦ f k (fun i ↦ ζ (h k i) w) - X w) 1 P) atTop (𝓝 0))
    (hVlim : Tendsto (fun k ↦ eLpNorm (fun w ↦ ∑ i, partialDeriv i (f k) (fun j ↦ ζ (h k j) w) • h k i -
      V w) 1 P) atTop (𝓝 0)) :
    HasMalliavinDerivative ζ P p X V := by
  obtain ⟨F, -, hF, hXF⟩ := GraphLimits.factor hζm hX
  obtain ⟨G, -, hG, hVG⟩ := GraphLimits.factor hζm hV
  have hT : Measurable (fun x h ↦ ζ h x) := Measurable.of_eval hζm
  let b : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let a : ℕ → ℝ := fun k ↦ √(1 - b k ^ 2)
  have hb0 (k : ℕ) : 0 < b k := by positivity
  have hb1 (k : ℕ) : b k ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hbsq (k : ℕ) : b k ^ 2 ≤ 1 := pow_le_one₀ (hb0 k).le (hb1 k)
  have hu (k : ℕ) : a k ^ 2 + b k ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.2 (hbsq k))]
    ring
  have hblim : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have halim : Tendsto a atTop (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ ↦ √(1 - t ^ 2)) := by fun_prop
    have hlim : Tendsto a atTop (𝓝 √(1 - 0 ^ 2)) := (hcont.tendsto 0).comp hblim
    simpa using hlim
  have ha1 (k : ℕ) : ‖a k‖ₑ ≤ 1 := by
    rw [← enorm_one (G := ℝ), enorm_le_iff_norm_le, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_one]
    exact Real.sqrt_le_one.2 (by linarith [sq_nonneg (b k)])
  have hFlim : Tendsto (fun k ↦ eLpNorm (fun w ↦ f k (fun i ↦ ζ (h k i) w) - F (fun h ↦ ζ h w)) 1 P)
      atTop (𝓝 0) := by
    refine hXlim.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [hXF] with w hw
    rw [hw]
  have hGlim : Tendsto (fun k ↦ eLpNorm (fun w ↦ ∑ i, partialDeriv i (f k) (fun j ↦ ζ (h k j) w) • h k i -
      G (fun h ↦ ζ h w)) 1 P) atTop (𝓝 0) := by
    refine hVlim.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [hVG] with w hw
    rw [hw]
  have hGT : MemLp (fun w ↦ G (fun h ↦ ζ h w)) p P := hV.1.ae_eq hVG
  have hF' := GaussianRotation.approx hζ hζm hp hp_top hu halim hblim hF
  have hG' := GaussianRotation.approx hζ hζm hp hp_top hu halim hblim hG
  have hclosed : HasMalliavinDerivative ζ P p (fun w ↦ F (fun h ↦ ζ h w)) (fun w ↦ G (fun h ↦ ζ h w)) := by
    refine SmoothCore.closed hζm hp hp_top _ _ _ _
      (fun k ↦ hasMalliavinDerivative_avg hζ hζm hp hp_top hF hG hf hfb hC hFlim hGlim
        (Real.sqrt_nonneg _) (hb0 k) (hu k)) hF' ?_
    have ha0 : Tendsto (fun k ↦ ‖a k - 1‖ₑ) atTop (𝓝 0) := by
      simpa using (halim.sub_const 1).enorm
    have hbound : Tendsto (fun k ↦ eLpNorm (GaussianRotation.avg ζ P (a k) (b k) G -
        fun w ↦ G (fun h ↦ ζ h w)) p P + ‖a k - 1‖ₑ * eLpNorm (fun w ↦ G (fun h ↦ ζ h w)) p P)
        atTop (𝓝 0) := by
      simpa using hG'.add (ENNReal.Tendsto.mul_const ha0 (Or.inr hGT.eLpNorm_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound (fun _ ↦ zero_le) fun k ↦ ?_
    have hdecomp : (fun w ↦ a k • GaussianRotation.avg ζ P (a k) (b k) G w - G (fun h ↦ ζ h w)) =
        a k • (GaussianRotation.avg ζ P (a k) (b k) G - fun w ↦ G (fun h ↦ ζ h w)) +
          (a k - 1) • (fun w ↦ G (fun h ↦ ζ h w)) := by
      funext w
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub, sub_smul, one_smul]
      abel
    dsimp only
    rw [hdecomp]
    refine (eLpNorm_add_le hp).trans (add_le_add ?_ eLpNorm_const_smul_le)
    exact eLpNorm_const_smul_le.trans (mul_le_of_le_one_left zero_le (ha1 k))
  exact hasMalliavinDerivative_congr hclosed hXF.symm hVG.symm

/-- The derivatives for different exponents agree: the `L^p` graph is the part of the `L^r` graph
whose two components are in `L^p`, for `1 ≤ r ≤ p < ∞`. -/
theorem hasMalliavinDerivative_iff_of_le {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {r p : ℝ≥0∞} (hr : 1 ≤ r) (hrp : r ≤ p) (hp_top : p ≠ ∞)
    {ξ : Ω → ℝ} {U : Ω → H} :
    HasMalliavinDerivative ζ P p ξ U ↔
      HasMalliavinDerivative ζ P r ξ U ∧ MemGaussianLp ζ ξ p P ∧ MemGaussianLp ζ U p P := by
  refine ⟨fun h ↦ ⟨hasMalliavinDerivative_mono hrp h, h.1, h.2.1⟩, fun ⟨h, hξ, hU⟩ ↦ ?_⟩
  have hp : 1 ≤ p := hr.trans hrp
  have h1 : HasMalliavinDerivative ζ P 1 ξ U := hasMalliavinDerivative_mono hr h
  obtain ⟨c, B, -, hc⟩ := GaussianStein.cutoff
  have hξm := hξ.1.aestronglyMeasurable
  have hUm := hU.1.aestronglyMeasurable
  have hdc (k : ℕ) : Continuous (deriv (c k)) := (hc k).1.continuous_deriv_one
  have hcm (k : ℕ) : AEStronglyMeasurable (fun w ↦ c k (ξ w)) P :=
    (hc k).1.continuous.comp_aestronglyMeasurable hξm
  have hdm (k : ℕ) : AEStronglyMeasurable (fun w ↦ deriv (c k) (ξ w) • U w) P :=
    ((hdc k).comp_aestronglyMeasurable hξm).smul hUm
  have hdle (k : ℕ) (w : Ω) : ‖deriv (c k) (ξ w) • U w‖ ≤ B * ‖U w‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hc k).2.2.1 _).2 (norm_nonneg _)
  have hBU : MemLp (fun w ↦ B * ‖U w‖) p P := hU.1.norm.const_mul B
  have hclip (k : ℕ) : HasMalliavinDerivative ζ P p (fun w ↦ c k (ξ w))
      (fun w ↦ deriv (c k) (ξ w) • U w) := by
    obtain ⟨C, hC⟩ := (hc k).2.1.exists_bound_of_continuous (hc k).1.continuous
    obtain ⟨n, a, f, hf, hfb, hX, hV⟩ := exists_clipped hζ h1 (hc k).1 (fun x ↦ ((hc k).2.2.1 x).2)
    refine hasMalliavinDerivative_of_bounded hζ hζm hp hp_top ⟨?_, ?_⟩ ⟨?_, ?_⟩ hf hfb
      (fun j x ↦ hC (f j x)) hX hV
    · exact hξ.1.of_le (hcm k) (.of_forall fun w ↦ ((hc k).2.2.1 _).1)
    · exact (hc k).1.continuous.comp_aestronglyMeasurable hξ.2
    · exact hBU.of_le (hdm k) (.of_forall fun w ↦ (hdle k w).trans (le_abs_self _))
    · exact ((hdc k).comp_aestronglyMeasurable hξ.2).smul hU.2
  have hexact (w : Ω) : ∀ᶠ k : ℕ in atTop, c k (ξ w) = ξ w ∧ deriv (c k) (ξ w) = 1 := by
    obtain ⟨N, hN⟩ := exists_nat_ge |ξ w|
    filter_upwards [eventually_ge_atTop N] with k hk
    have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
    exact (hc k).2.2.2 _ (by linarith)
  refine SmoothCore.closed hζm hp hp_top _ _ _ _ hclip ?_ ?_
  · refine GraphLimits.dominated hp hp_top hcm hξ.1.norm
      (fun k ↦ .of_forall fun w ↦ ((hc k).2.2.1 _).1) (.of_forall fun w ↦ ?_)
    exact tendsto_const_nhds.congr' ((hexact w).mono fun k hk ↦ hk.1.symm)
  · refine GraphLimits.dominated hp hp_top hdm hBU (fun k ↦ .of_forall (hdle k)) (.of_forall fun w ↦ ?_)
    refine tendsto_const_nhds.congr' ((hexact w).mono fun k hk ↦ ?_)
    simp only [hk.2, one_smul]

end

end Kallenberg.Internal.MalliavinCalculus
