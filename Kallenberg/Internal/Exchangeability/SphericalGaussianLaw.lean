/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Kallenberg.Internal.Brownian.GaussianProcesses
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.DeFinettiRepresentation
public import Kallenberg.Internal.Exchangeability.RotatableFamilyChecks

/-! # Schoenberg's theorem on spherically symmetric sequences

Steps for [kallenberg2021], Theorem 14.3.

Let `ξ` be a rotatable sequence, directed by `η`, and let `φ` be the (random) characteristic
function of `η`. For real `s`, `t` and `r = √(s² + t²)`, the expansion of `E |φ(r) - φ(s) φ(t)|²`
has four terms, which are the values of the characteristic function of `(ξ_0, …, ξ_3)` at four
vectors of the same norm. By rotatability they are equal, so the expectation is `0`. Hence almost
surely `φ(√(s² + t²)) = φ(s) φ(t)` for all `s`, `t`, and `η` is a centered Gaussian law by Maxwell's
theorem. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Kallenberg.Internal.Exchangeability

section SphericalSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The characteristic function of the image of a measure under a linear isometry. -/
private lemma charFun_map_linearIsometryEquiv (μ : Measure E) (f : E ≃ₗᵢ[ℝ] E) (t : E) :
    charFun (μ.map f) t = charFun μ (f.symm t) := by
  rw [charFun_apply, charFun_apply, integral_map f.continuous.aemeasurable (by fun_prop)]
  simp_rw [LinearIsometryEquiv.inner_map_eq_flip]

/-- The characteristic function of a spherically symmetric measure takes the same value at vectors
of the same norm. -/
theorem charFun_eq_of_isSphericallySymmetric_of_norm_eq {μ : Measure E} (hμ : μ.IsSphericallySymmetric) {s t : E}
    (hst : ‖s‖ = ‖t‖) : charFun μ s = charFun μ t := by
  have h := charFun_map_linearIsometryEquiv μ (Submodule.reflection (ℝ ∙ (s - t))ᗮ) t
  rw [hμ, (LinearIsometryEquiv.symm_apply_eq _).2 (Submodule.reflection_sub hst).symm] at h
  exact h.symm

/-- A finite measure is spherically symmetric if its characteristic function takes the same value at
vectors of the same norm. -/
theorem isSphericallySymmetric_of_charFun_eq_of_norm_eq [CompleteSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (h : ∀ s t : E, ‖s‖ = ‖t‖ → charFun μ s = charFun μ t) : μ.IsSphericallySymmetric := by
  intro f
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_map_linearIsometryEquiv]
  exact h _ _ (f.symm.norm_map t)

end SphericalSymmetry

section Integrals

variable {Ω ι S : Type*} [MeasurableSpace S] {𝓖 m : MeasurableSpace Ω} {P : Measure Ω}

/-- Integration of a bounded function of a conditionally i.i.d. family: `E f(X) = E ∫ f dη^∞`, and
`∫ f dη^∞` is integrable. -/
theorem integrable_and_integral_comp_of_isConditionallyIID [IsProbabilityMeasure P] {X : ι → Ω → S} {η : Ω → Measure S}
    (h : IsConditionallyIID 𝓖 X η P) {f : (ι → S) → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun ω ↦ ∫ x, f x ∂Measure.infinitePi fun _ : ι ↦ η ω) P ∧
      ∫ ω, f (fun i ↦ X i ω) ∂P = ∫ ω, ∫ x, f x ∂(Measure.infinitePi fun _ : ι ↦ η ω) ∂P := by
  have hηm : Measurable[m] η := h.measurable.mono h.le le_rfl
  let κ : Kernel (Measure S) (ι → S) := ⟨fun μ ↦ Measure.infinitePi fun _ : ι ↦ μ, measurable_infinitePi_const⟩
  have hκ : ∀ μ : Measure S, κ μ = Measure.infinitePi fun _ : ι ↦ μ := fun _ ↦ rfl
  have hκfin : IsFiniteKernel κ := by
    refine ⟨1, ENNReal.one_lt_top, fun μ ↦ ?_⟩
    rw [hκ]
    by_cases hμ : ∀ _ : ι, IsProbabilityMeasure μ
    · exact prob_le_one
    · rw [Measure.infinitePi, dite_eq_right hμ]
      simp
  have hc : HasCondDistrib (fun ω i ↦ X i ω) η κ P :=
    (isIIDDirectedBy_iff_hasCondDistrib hηm h.ae_isProbabilityMeasure hκ).1 (isIIDDirectedBy_of_isConditionallyIID h)
  have hηP : IsProbabilityMeasure (P.map η) := inferInstance
  have hF : Measurable fun p : Measure S × (ι → S) ↦ f p.2 := hf.comp measurable_snd
  have hint : Integrable (fun p : Measure S × (ι → S) ↦ f p.2) (P.map η ⊗ₘ κ) :=
    Integrable.of_bound hF.aestronglyMeasurable C (.of_forall fun p ↦ hC p.2)
  have hsm : StronglyMeasurable fun μ : Measure S ↦ ∫ x, f x ∂κ μ := hf.stronglyMeasurable.integral_kernel
  constructor
  · exact (Measure.integrable_compProd_iff hF.aestronglyMeasurable |>.1 hint |>.2 |> fun h2 ↦
      (Integrable.mono h2 hsm.aestronglyMeasurable (.of_forall fun μ ↦ by
        simpa using (norm_integral_le_integral_norm (μ := κ μ) f).trans (le_abs_self _)))).comp_measurable hηm
  · have h1 := integral_map hc.aemeasurable (f := fun p : Measure S × (ι → S) ↦ f p.2) hF.aestronglyMeasurable
    rw [← h1, hc.map_eq, Measure.integral_compProd hint, integral_map hηm.aemeasurable hsm.aestronglyMeasurable]
    rfl

end Integrals

section CharacteristicFunctions

variable {Ω : Type*} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω}

/-- The first `n` terms of a sequence of real numbers, as a vector of the Euclidean space, are a
measurable function of the sequence. -/
private lemma measurable_toLp_fin (n : ℕ) :
    Measurable fun x : ℕ → ℝ ↦ (WithLp.toLp 2 fun k : Fin n ↦ x k : EuclideanSpace ℝ (Fin n)) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp (measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k : ℕ))

/-- The characteristic function of the first `n` terms of an i.i.d. sequence with the law `μ`. -/
private lemma charFun_map_infinitePi (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) :
    charFun ((Measure.infinitePi fun _ : ℕ ↦ μ).map fun x ↦ (WithLp.toLp 2 fun k : Fin n ↦ x k : EuclideanSpace ℝ (Fin n))) t =
      ∏ k, charFun μ (t k) := by
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) ↦ x i) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have h := (iIndepFun_iff_charFun_pi fun k : Fin n ↦ (measurable_pi_apply (k : ℕ)).aemeasurable).1
    (hind.precomp Fin.val_injective) t
  refine h.trans (Finset.prod_congr rfl fun k _ ↦ ?_)
  rw [Measure.infinitePi_map_eval]

/-- For a real sequence `ξ` that is conditionally i.i.d. with the law `η`, the characteristic
function of `(ξ_0, …, ξ_(n-1))` is `t ↦ E ∏ k, φ (t k)`, where `φ` is the characteristic function of
`η`. The product is integrable. -/
theorem integrable_and_charFun_map_of_isConditionallyIID [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} {η : Ω → Measure ℝ}
    (h : IsConditionallyIID 𝓖 ξ η P) {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ ∏ k, charFun (η ω) (t k)) P ∧
      charFun (P.map fun ω ↦ (WithLp.toLp 2 fun k : Fin n ↦ ξ k ω : EuclideanSpace ℝ (Fin n))) t =
        ∫ ω, ∏ k, charFun (η ω) (t k) ∂P := by
  let g : (ℕ → ℝ) → EuclideanSpace ℝ (Fin n) := fun x ↦ WithLp.toLp 2 fun k : Fin n ↦ x k
  have hg : Measurable g := measurable_toLp_fin n
  let e : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ Complex.exp (inner ℝ x t * Complex.I)
  have he : Measurable e := by fun_prop
  have hae : (fun ω ↦ ∫ x, e (g x) ∂Measure.infinitePi fun _ : ℕ ↦ η ω) =ᵐ[P] fun ω ↦ ∏ k, charFun (η ω) (t k) := by
    filter_upwards [h.ae_isProbabilityMeasure] with ω hω
    rw [← charFun_map_infinitePi (η ω) t, charFun_apply, integral_map hg.aemeasurable he.aestronglyMeasurable]
  obtain ⟨h1, h2⟩ := integrable_and_integral_comp_of_isConditionallyIID h (he.comp hg) (C := 1)
    fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le
  refine ⟨h1.congr hae, ?_⟩
  rw [← integral_congr_ae hae, charFun_apply]
  exact (integral_map (hg.comp_aemeasurable h.hasConditionalLaw.aemeasurable) he.aestronglyMeasurable).trans h2

end CharacteristicFunctions

section Gaussian

/-- A probability measure on the line whose characteristic function `φ` satisfies
`φ (√(s² + t²)) = φ s * φ t` is a centered Gaussian law, possibly degenerate. -/
theorem exists_eq_gaussianReal_of_charFun_sqrt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ s t : ℝ, charFun μ √(s ^ 2 + t ^ 2) = charFun μ s * charFun μ t) : ∃ v : ℝ≥0, μ = gaussianReal 0 v := by
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) ↦ x i) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hprob : IsProbabilityMeasure ((Measure.infinitePi fun _ : ℕ ↦ μ).map fun x ↦
      (WithLp.toLp 2 fun k : Fin 2 ↦ x k : EuclideanSpace ℝ (Fin 2))) := inferInstance
  have hnorm : ∀ t : EuclideanSpace ℝ (Fin 2), charFun ((Measure.infinitePi fun _ : ℕ ↦ μ).map fun x ↦
      (WithLp.toLp 2 fun k : Fin 2 ↦ x k : EuclideanSpace ℝ (Fin 2))) t = charFun μ ‖t‖ := fun t ↦ by
    rw [charFun_map_infinitePi, Fin.prod_univ_two, ← h, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  obtain ⟨v, hv⟩ := (Kallenberg.Internal.Brownian.isSphericallySymmetric_iff_gaussianReal (d := 2) le_rfl
    (ξ := fun (k : Fin 2) (x : ℕ → ℝ) ↦ x k) (fun k ↦ (measurable_pi_apply (k : ℕ)).aemeasurable)
    (hind.precomp Fin.val_injective)).1
      (isSphericallySymmetric_of_charFun_eq_of_norm_eq fun s t hst ↦ by rw [hnorm, hnorm, hst])
  refine ⟨v, ?_⟩
  rw [← (hv 0).map_eq]
  exact (Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0).symm

/-- The second moment of the centered Gaussian law `N(0, v)`, written as a lower integral, is `v`.
-/
theorem lintegral_sq_gaussianReal_toNNReal (v : ℝ≥0) : (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 v).toNNReal = v := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := (memLp_id_gaussianReal 2).integrable_sq
  have hvar : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
    simpa using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ sq_nonneg x), hvar, ENNReal.ofReal_coe_nnreal,
    ENNReal.toNNReal_coe]

variable {Ω : Type*} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- If the real sequence `ξ` is rotatable and conditionally i.i.d. with the law `η`, then for fixed
`s` and `t` the characteristic function `φ` of `η` satisfies `φ (√(s² + t²)) = φ s * φ t` almost
surely. -/
private lemma ae_charFun_sqrt_eq_mul {ξ : ℕ → Ω → ℝ} {η : Ω → Measure ℝ} (hrot : IsRotatable ξ P) (h : IsConditionallyIID 𝓖 ξ η P)
    (s t : ℝ) : ∀ᵐ ω ∂P, charFun (η ω) √(s ^ 2 + t ^ 2) = charFun (η ω) s * charFun (η ω) t := by
  set r : ℝ := √(s ^ 2 + t ^ 2) with hr
  have hr2 : r ^ 2 = s ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hξ : ∀ i, AEMeasurable (ξ i) P := fun i ↦ (measurable_pi_apply i).comp_aemeasurable h.hasConditionalLaw.aemeasurable
  have hsph := (isRotatable_nat_iff_forall_isSphericallySymmetric hξ).1 hrot 4
  let T : EuclideanSpace ℝ (Fin 4) → Ω → ℂ := fun c ω ↦ ∏ k, charFun (η ω) (c k)
  have hT : ∀ c, Integrable (T c) P := fun c ↦ (integrable_and_charFun_map_of_isConditionallyIID h c).1
  have hTeq : ∀ c c' : EuclideanSpace ℝ (Fin 4), ‖c‖ = ‖c'‖ → ∫ ω, T c ω ∂P = ∫ ω, T c' ω ∂P := fun c c' hc ↦ by
    rw [← (integrable_and_charFun_map_of_isConditionallyIID h c).2, ← (integrable_and_charFun_map_of_isConditionallyIID h c').2]
    exact charFun_eq_of_isSphericallySymmetric_of_norm_eq hsph hc
  let c₁ : EuclideanSpace ℝ (Fin 4) := !₂[r, -r, 0, 0]
  let c₂ : EuclideanSpace ℝ (Fin 4) := !₂[r, -s, -t, 0]
  let c₃ : EuclideanSpace ℝ (Fin 4) := !₂[-r, s, t, 0]
  let c₄ : EuclideanSpace ℝ (Fin 4) := !₂[s, t, -s, -t]
  have h12 : ‖c₁‖ = ‖c₂‖ := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    congr 1
    simp [c₁, c₂]
    linarith
  have h13 : ‖c₁‖ = ‖c₃‖ := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    congr 1
    simp [c₁, c₃]
    linarith
  have h14 : ‖c₁‖ = ‖c₄‖ := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    congr 1
    simp [c₁, c₄]
    linarith
  let D : Ω → ℝ := fun ω ↦ ‖charFun (η ω) r - charFun (η ω) s * charFun (η ω) t‖ ^ 2
  have hD : (fun ω ↦ (D ω : ℂ)) =ᵐ[P] fun ω ↦ T c₁ ω - T c₂ ω - T c₃ ω + T c₄ ω := by
    filter_upwards [h.ae_isProbabilityMeasure] with ω hω
    have h0 : charFun (η ω) 0 = 1 := by simp
    simp only [D, Complex.ofReal_pow, ← Complex.mul_conj', T, Fin.prod_univ_four, map_sub, map_mul]
    simp [c₁, c₂, c₃, c₄]
    ring
  have hDint : Integrable (fun ω ↦ (D ω : ℂ)) P := ((((hT c₁).sub (hT c₂)).sub (hT c₃)).add (hT c₄)).congr hD.symm
  have hDz : ∫ ω, D ω ∂P = 0 := by
    have h1 : ∫ ω, (T c₁ - T c₂ - T c₃ + T c₄) ω ∂P = 0 := by
      rw [integral_add' (((hT c₁).sub (hT c₂)).sub (hT c₃)) (hT c₄), integral_sub' ((hT c₁).sub (hT c₂)) (hT c₃),
        integral_sub' (hT c₁) (hT c₂), ← hTeq _ _ h12, ← hTeq _ _ h13, ← hTeq _ _ h14]
      ring
    exact Complex.ofReal_eq_zero.1 (integral_ofReal.symm.trans ((integral_congr_ae hD).trans h1))
  have hDre : Integrable D P := by simpa using hDint.re
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ by positivity) hDre).1 hDz] with ω hω
  have h2 : ‖charFun (η ω) r - charFun (η ω) s * charFun (η ω) t‖ ^ 2 = 0 := hω
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

/-- Step for [kallenberg2021], Theorem 14.3: if the real sequence `ξ` is rotatable and conditionally
i.i.d. with the law `η`, given any σ-field, then almost surely `η` is the centered Gaussian law
whose variance is the second moment of `η`. -/
theorem ae_eq_gaussianReal_lintegral_sq_of_isRotatable {ξ : ℕ → Ω → ℝ} {η : Ω → Measure ℝ} (hrot : IsRotatable ξ P)
    (h : IsConditionallyIID 𝓖 ξ η P) :
    ∀ᵐ ω ∂P, η ω = gaussianReal 0 (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂η ω).toNNReal := by
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ,
      charFun (η ω) √((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) = charFun (η ω) q.1 * charFun (η ω) q.2 :=
    ae_all_iff.2 fun q ↦ ae_charFun_sqrt_eq_mul hrot h q.1 q.2
  filter_upwards [hall, h.ae_isProbabilityMeasure] with ω hω hη
  have hc : Continuous (charFun (η ω)) := continuous_charFun
  have hd : DenseRange fun q : ℚ × ℚ ↦ ((q.1 : ℝ), (q.2 : ℝ)) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have heq : (fun p : ℝ × ℝ ↦ charFun (η ω) √(p.1 ^ 2 + p.2 ^ 2)) = fun p ↦ charFun (η ω) p.1 * charFun (η ω) p.2 :=
    hd.equalizer (by fun_prop) (by fun_prop) (funext hω)
  obtain ⟨v, hv⟩ := exists_eq_gaussianReal_of_charFun_sqrt fun s t ↦ congrFun heq (s, t)
  rw [hv, lintegral_sq_gaussianReal_toNNReal]

/-- Step for [kallenberg2021], Theorem 14.3: if the real sequence `ξ` is rotatable and conditionally
i.i.d. with the law `η`, given any σ-field, then `η = N(0, v)` almost surely, for a random variable
`v ≥ 0` that is a measurable function of `η`. -/
theorem exists_ae_eq_gaussianReal_of_isRotatable {ξ : ℕ → Ω → ℝ} {η : Ω → Measure ℝ} (hrot : IsRotatable ξ P)
    (h : IsConditionallyIID 𝓖 ξ η P) :
    ∃ v : Ω → ℝ≥0, Measurable[MeasurableSpace.comap η inferInstance] v ∧ η =ᵐ[P] fun ω ↦ gaussianReal 0 (v ω) := by
  refine ⟨fun ω ↦ (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂η ω).toNNReal, ?_, ae_eq_gaussianReal_lintegral_sq_of_isRotatable hrot h⟩
  have hsq : Measurable fun μ : Measure ℝ ↦ (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ).toNNReal :=
    (Measure.measurable_lintegral (by fun_prop)).ennreal_toNNReal
  exact hsq.comp (comap_measurable η)

/-- Step for [kallenberg2021], Theorem 14.3, necessity: a rotatable sequence of real random
variables is conditionally i.i.d. `N(0, v)` given a random variable `v ≥ 0`. -/
theorem exists_isConditionallyIID_gaussianReal_of_isRotatable {ξ : ℕ → Ω → ℝ} (hξ : ∀ k, Measurable[m] (ξ k)) (hrot : IsRotatable ξ P) :
    ∃ v : Ω → ℝ≥0, Measurable[m] v ∧
      IsConditionallyIID (MeasurableSpace.comap v inferInstance) ξ (fun ω ↦ gaussianReal 0 (v ω)) P := by
  obtain ⟨η, hη⟩ := exists_isIIDDirectedBy_of_isContractable hξ (isContractable_of_isExchangeable (isExchangeable_of_isRotatable hξ hrot))
  obtain ⟨v, hv, heq⟩ := exists_ae_eq_gaussianReal_of_isRotatable hrot hη
  have hvm : Measurable[m] v := hv.mono hη.le le_rfl
  have hg : Measurable fun w : ℝ≥0 ↦ gaussianReal 0 w := by fun_prop
  have hd : IsIIDDirectedBy ξ (fun ω ↦ gaussianReal 0 (v ω)) P := isIIDDirectedBy_of_ae_eq hη (hg.comp hvm) heq
  refine ⟨v, hvm, isConditionallyIID_of_le_of_measurable hd ?_ (hg.comp (comap_measurable v))⟩
  have hsq : Measurable fun μ : Measure ℝ ↦ (∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ).toNNReal :=
    (Measure.measurable_lintegral (by fun_prop)).ennreal_toNNReal
  refine Measurable.comap_le ?_
  have h1 := hsq.comp (comap_measurable fun ω ↦ gaussianReal 0 (v ω))
  simpa only [Function.comp_def, lintegral_sq_gaussianReal_toNNReal] using h1

/-- Step for [kallenberg2021], Theorem 14.3, sufficiency: if the real sequence `ξ` is conditionally
i.i.d. `N(0, v)` given some σ-field, for a random `v`, then the law of `(ξ_0, …, ξ_(n-1))` is
spherically symmetric. -/
theorem isSphericallySymmetric_map_of_isConditionallyIID_gaussianReal {ξ : ℕ → Ω → ℝ} {v : Ω → ℝ≥0}
    (h : IsConditionallyIID 𝓖 ξ (fun ω ↦ gaussianReal 0 (v ω)) P) (n : ℕ) :
    (P.map fun ω ↦ WithLp.toLp 2 fun k : Fin n ↦ ξ k ω : Measure (EuclideanSpace ℝ (Fin n))).IsSphericallySymmetric := by
  have hprob : IsProbabilityMeasure (P.map fun ω ↦ (WithLp.toLp 2 fun k : Fin n ↦ ξ k ω : EuclideanSpace ℝ (Fin n))) := inferInstance
  have hprod : ∀ (w : ℝ≥0) (t : EuclideanSpace ℝ (Fin n)),
      ∏ k, charFun (gaussianReal 0 w) (t k) = Complex.exp (-(w * ((‖t‖ ^ 2 : ℝ) : ℂ) / 2)) := fun w t ↦ by
    simp only [charFun_gaussianReal, ← Complex.exp_sum, EuclideanSpace.real_norm_sq_eq]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine isSphericallySymmetric_of_charFun_eq_of_norm_eq fun s t hst ↦ ?_
  rw [(integrable_and_charFun_map_of_isConditionallyIID h s).2, (integrable_and_charFun_map_of_isConditionallyIID h t).2]
  simp only [hprod, hst]

end Gaussian

section Schoenberg

/-- [kallenberg2021], Theorem 14.3 (Schoenberg, Freedman): for an infinite sequence `ξ` of random
variables, the law of `(ξ_1, …, ξ_n)` is spherically symmetric for every `n` iff the `ξ_k` are
conditionally i.i.d. `N(0, σ²)` given a random variable `σ² ≥ 0`, defined on the same space. The
value `σ² = 0` is allowed, and `N(0, 0)` is the Dirac mass at `0`. -/
theorem forall_isSphericallySymmetric_iff_exists_isConditionallyIID_gaussianReal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : ∀ k, Measurable (ξ k)) :
    (∀ n : ℕ, (P.map fun ω ↦ WithLp.toLp 2 fun k : Fin n ↦ ξ k ω : Measure (EuclideanSpace ℝ (Fin n))).IsSphericallySymmetric) ↔
      ∃ v : Ω → ℝ≥0, Measurable v ∧ IsConditionallyIID (MeasurableSpace.comap v inferInstance) ξ (fun ω ↦ gaussianReal 0 (v ω)) P :=
  ⟨fun h ↦ exists_isConditionallyIID_gaussianReal_of_isRotatable hξ
      ((isRotatable_nat_iff_forall_isSphericallySymmetric fun k ↦ (hξ k).aemeasurable).2 h),
    fun ⟨_, _, h⟩ n ↦ isSphericallySymmetric_map_of_isConditionallyIID_gaussianReal h n⟩

end Schoenberg

end Kallenberg.Internal.Exchangeability
