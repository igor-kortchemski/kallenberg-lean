/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.AbstractMeanErgodicTheorem
public import Kallenberg.Internal.ErgodicTheory.ShiftTailMixing

/-! # Auxiliary results: the four forms of strong ergodicity, for a Markov family

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SpaceTimeInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### The Markov property for the shifted path -/

section Shift

variable {ι S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω} [Preorder ι] {X : ι → Ω → S} {𝓕 : Filtration ι m}
  {θ : ι → Ω → Ω} {P : Kernel S Ω}

/-- Used for [kallenberg2021], Theorem 26.10: the Markov property at a time `t`, for one initial
state, on an event `F` of the past: `P_x(F ∩ θ_t⁻¹ B) = E_x(P_{X_t} B ; F)`. -/
theorem measure_inter_preimage_shift_eq [IsMarkovKernel P] {t : ι} (hX : Measurable (X t)) (hθ : Measurable (θ t))
    (hcond : ∀ x ⦃B : Set Ω⦄, MeasurableSet B → (P x)⟦θ t ⁻¹' B | 𝓕 t⟧ =ᵐ[P x] fun ω ↦ (P (X t ω)).real B) (x : S)
    {F B : Set Ω} (hF : MeasurableSet[𝓕 t] F) (hB : MeasurableSet B) :
    P x (F ∩ θ t ⁻¹' B) = ∫⁻ ω in F, P (X t ω) B ∂P x := by
  have hBt : MeasurableSet (θ t ⁻¹' B) := hθ hB
  have hmeas : Measurable fun ω ↦ P (X t ω) B := (P.measurable_coe hB).comp hX
  have h1 : ∫ ω in F, ((P x)⟦θ t ⁻¹' B | 𝓕 t⟧) ω ∂P x = (P x).real (F ∩ θ t ⁻¹' B) := by
    rw [setIntegral_condExp (𝓕.le t) ((integrable_const (1 : ℝ)).indicator hBt) hF, setIntegral_indicator hBt]
    simp
  have h2 : ∫ ω in F, ((P x)⟦θ t ⁻¹' B | 𝓕 t⟧) ω ∂P x = (∫⁻ ω in F, P (X t ω) B ∂P x).toReal := by
    rw [integral_congr_ae (ae_restrict_of_ae (hcond x hB))]
    simp only [Measure.real]
    exact integral_toReal hmeas.aemeasurable (Eventually.of_forall fun ω ↦ measure_lt_top _ _)
  have hfin : ∫⁻ ω in F, P (X t ω) B ∂P x ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top (P x) F) ?_
    calc ∫⁻ ω in F, P (X t ω) B ∂P x ≤ ∫⁻ _ in F, 1 ∂P x := lintegral_mono fun ω ↦ prob_le_one
      _ = P x F := by simp
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin]
  exact h1.symm.trans h2

/-- Used for [kallenberg2021], Theorem 26.10: the law of the shifted path under `P_x`:
`P_x(θ_t⁻¹ B) = ∫ P_y B κ_t(x, dy)`, where `κ_t = P.map (X t)` is the kernel `x ↦ P_x(X_t ∈ ·)`. -/
theorem measure_preimage_shift_eq [IsMarkovKernel P] {t : ι} (hX : Measurable (X t)) (hθ : Measurable (θ t))
    (hcond : ∀ x ⦃B : Set Ω⦄, MeasurableSet B → (P x)⟦θ t ⁻¹' B | 𝓕 t⟧ =ᵐ[P x] fun ω ↦ (P (X t ω)).real B) (x : S)
    {B : Set Ω} (hB : MeasurableSet B) :
    P x (θ t ⁻¹' B) = ∫⁻ y, P y B ∂(P.map (X t)) x := by
  have h := measure_inter_preimage_shift_eq hX hθ hcond x MeasurableSet.univ hB
  rw [Set.univ_inter, setLIntegral_univ] at h
  rw [h, Kernel.map_apply _ hX, lintegral_map (P.measurable_coe hB) hX]

/-- Used for [kallenberg2021], Theorem 26.10: the image of `P_μ` under the shift `θ_t` is
`P_{μ κ_t}`, where `κ_t = P.map (X t)`. The initial measure `μ` is arbitrary, possibly infinite. -/
theorem map_shift_bind [IsMarkovKernel P] {t : ι} (hX : Measurable (X t)) (hθ : Measurable (θ t))
    (hcond : ∀ x ⦃B : Set Ω⦄, MeasurableSet B → (P x)⟦θ t ⁻¹' B | 𝓕 t⟧ =ᵐ[P x] fun ω ↦ (P (X t ω)).real B) (μ : Measure S) :
    (μ.bind P).map (θ t) = (μ.bind (P.map (X t))).bind P := by
  ext B hB
  rw [Measure.map_apply hθ hB, Measure.bind_apply (hθ hB) P.aemeasurable, Measure.bind_apply hB P.aemeasurable,
    Measure.lintegral_bind (P.map (X t)).aemeasurable (P.measurable_coe hB).aemeasurable]
  exact lintegral_congr fun x ↦ measure_preimage_shift_eq hX hθ hcond x hB

/-- The Markov property at a time `t` under `P_μ`, on an event `F` of the past:
`P_μ(F ∩ θ_t⁻¹ B) = E_μ(P_{X_t} B ; F)`. -/
theorem bind_inter_preimage_shift_eq [IsMarkovKernel P] {t : ι} (hX : Measurable (X t)) (hθ : Measurable (θ t))
    (hcond : ∀ x ⦃B : Set Ω⦄, MeasurableSet B → (P x)⟦θ t ⁻¹' B | 𝓕 t⟧ =ᵐ[P x] fun ω ↦ (P (X t ω)).real B) (μ : Measure S)
    {F B : Set Ω} (hF : MeasurableSet[𝓕 t] F) (hB : MeasurableSet B) :
    (μ.bind P) (F ∩ θ t ⁻¹' B) = ∫⁻ ω in F, P (X t ω) B ∂(μ.bind P) := by
  have hF' : MeasurableSet F := 𝓕.le t F hF
  have hmeas : Measurable fun ω ↦ P (X t ω) B := (P.measurable_coe hB).comp hX
  rw [Measure.bind_apply (hF'.inter (hθ hB)) P.aemeasurable, ← lintegral_indicator hF',
    Measure.lintegral_bind P.aemeasurable (hmeas.indicator hF').aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [measure_inter_preimage_shift_eq hX hθ hcond x hF hB, lintegral_indicator hF']

end Shift

/-! ### Integrals and total variation -/

/-- The integrals of a function bounded by `C` for two probability measures differ by at most `2 C`
times the distance in total variation. -/
private lemma abs_integral_sub_integral_le_etvDist {Ω : Type*} {m : MeasurableSpace Ω} {Q R : Measure Ω} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    |∫ ω, g ω ∂Q - ∫ ω, g ω ∂R| ≤ 2 * C * (etvDist Q R).toReal := by
  have hC0 : 0 ≤ 2 * C := mul_nonneg zero_le_two ((abs_nonneg _).trans (hC (nonempty_of_isProbabilityMeasure Q).some))
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (etvDist_ne_top Q R))
    (enorm_integral_sub_integral_le_mul_etvDist Q R hg hC)
  rwa [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at h

/-! ### The equivalence for a general time set -/

section Core

variable {ι S Ω : Type*} [AddCommMonoid ι] [LinearOrder ι] [CanonicallyOrderedAdd ι] [Sub ι] [OrderedSub ι]
  [MeasurableSpace ι] [MeasurableSub ι] [MeasurableSpace S] {m : MeasurableSpace Ω} {X : ι → Ω → S} {𝓕 : Filtration ι m}
  {θ : ι → Ω → Ω} {P : Kernel S Ω}

omit [CanonicallyOrderedAdd ι] [Sub ι] [OrderedSub ι] [MeasurableSub ι] in
/-- Step for [kallenberg2021], Theorem 26.10, from (iv) to (iii): for a strongly ergodic family,
every bounded, space-time invariant function is a constant. -/
private lemma exists_eq_const_of_isStronglyErgodic [IsMarkovKernel P] (hX : ∀ t, Measurable (X t)) (hθ : ∀ t, Measurable (θ t))
    (heval : ∀ s t ω, X s (θ t ω) = X (s + t) ω) (h : IsStronglyErgodic θ P) {f : S × ι → ℝ}
    (hf : IsSpaceTimeInvariant (fun t ↦ P.map (X t)) f) : ∃ c, ∀ p, f p = c := by
  obtain ⟨C, hC⟩ := hf.exists_le
  have hκ (t : ι) (x : S) : IsProbabilityMeasure ((P.map (X t)) x) := by
    rw [Kernel.map_apply _ (hX t)]
    infer_instance
  have hrepr (x : S) (s t : ι) : f (x, s) = ∫ ω, f (X 0 ω, s + t) ∂(P x).map (θ t) := by
    have hg : Measurable fun y ↦ f (y, s + t) := hf.measurable.comp (measurable_id.prodMk measurable_const)
    have h2 : ∫ ω, f (X 0 ω, s + t) ∂(P x).map (θ t) = ∫ ω, f (X 0 (θ t ω), s + t) ∂P x :=
      integral_map (hθ t).aemeasurable (hg.comp (hX 0)).aestronglyMeasurable
    rw [h2, hf.eq_integral x s t, Kernel.map_apply _ (hX t), integral_map (hX t).aemeasurable hg.aestronglyMeasurable]
    simp only [heval, zero_add]
  have hxy (x y : S) (s : ι) : f (x, s) = f (y, s) := by
    have hlim := h (Measure.dirac x) (Measure.dirac y)
    simp only [Measure.dirac_bind P.measurable] at hlim
    have hlim' := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).const_mul (2 * C)
    rw [ENNReal.toReal_zero, mul_zero] at hlim'
    have hle : |f (x, s) - f (y, s)| ≤ 0 := by
      refine ge_of_tendsto hlim' (Eventually.of_forall fun t ↦ ?_)
      rw [hrepr x s t, hrepr y s t]
      exact abs_integral_sub_integral_le_etvDist
        (hf.measurable.comp ((hX 0).prodMk measurable_const)) fun ω ↦ hC _
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun p ↦ (hS.false p.1).elim⟩
  refine ⟨f (x₀, 0), fun ⟨x, t⟩ ↦ ?_⟩
  have h0 : f (x₀, 0) = f (x, t) := by
    rw [hf.eq_integral x₀ 0 t, integral_congr_ae (Eventually.of_forall fun y ↦ hxy y x (0 + t)), zero_add]
    simp
  exact h0.symm

/-- Step for [kallenberg2021], Theorem 26.10, from (iii) to (i): if every bounded, space-time
invariant function is a constant, then the tail σ-field is trivial under all laws `P_μ`. -/
private lemma measure_eq_zero_or_one_of_forall_isSpaceTimeInvariant [IsMarkovKernel P] (hX : ∀ t, Measurable (X t))
    (hθ : ∀ t, Measurable (θ t)) (hsurj : ∀ t, Function.Surjective (θ t)) (hadd : ∀ s t ω, θ s (θ t ω) = θ (s + t) ω)
    (hcond : ∀ x t ⦃B : Set Ω⦄, MeasurableSet B → (P x)⟦θ t ⁻¹' B | 𝓕 t⟧ =ᵐ[P x] fun ω ↦ (P (X t ω)).real B)
    (h𝓕 : ⨆ t, 𝓕 t = m) (hmeas : ∀ B, MeasurableSet B → Measurable fun p : ι × S ↦ P p.2 {ω | X p.1 ω ∈ B})
    {a : ℕ → ι} (ha : Tendsto a atTop atTop)
    (hconst : ∀ f : S × ι → ℝ, IsSpaceTimeInvariant (fun t ↦ P.map (X t)) f → ∃ c, ∀ p, f p = c)
    (μ : Measure S) [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.shiftTail θ] A) :
    (μ.bind P) A = 0 ∨ (μ.bind P) A = 1 := by
  have hAt (t : ι) : ∃ B, MeasurableSet B ∧ θ t ⁻¹' B = A := (iInf_le (fun s : ι ↦ m.comap (θ s)) t) A hA
  choose B hB hBA using hAt
  have hAm : MeasurableSet A := hBA 0 ▸ hθ 0 (hB 0)
  have hBB (s t : ι) : θ t ⁻¹' B (s + t) = B s := by
    refine (hsurj s).preimage_injective ?_
    rw [hBA s, ← hBA (s + t)]
    ext ω
    simp only [Set.mem_preimage, hadd, add_comm t s]
  have hstep (x : S) (s t : ι) : P x (B s) = ∫⁻ y, P y (B (s + t)) ∂(P.map (X t)) x := by
    rw [← measure_preimage_shift_eq (hX t) (hθ t) (fun x ↦ hcond x t) x (hB (s + t)), hBB]
  -- the function `(x, t) ↦ P_x A_t` is measurable in the pair
  have hfmeas : Measurable fun p : S × ι ↦ P p.1 (B p.2) := by
    let K (n : ℕ) : Kernel (S × ι) S :=
      { toFun := fun p ↦ (P p.1).map (X (a n - p.2))
        measurable' := by
          refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
          simp only [Measure.map_apply (hX _) hC]
          exact (hmeas C hC).comp ((measurable_snd.const_sub (a n)).prodMk measurable_fst) }
    refine measurable_of_tendsto_metrizable (f := fun n p ↦ ∫⁻ y, P y (B (a n)) ∂K n p)
      (fun n ↦ (P.measurable_coe (hB (a n))).lintegral_kernel) (tendsto_pi_nhds.2 fun p ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha.eventually_ge_atTop p.2] with n hn
    have h := hstep p.1 p.2 (a n - p.2)
    rwa [add_tsub_cancel_of_le hn, Kernel.map_apply _ (hX _)] at h
  have hinv : IsSpaceTimeInvariant (fun t ↦ P.map (X t)) fun p : S × ι ↦ (P p.1).real (B p.2) := by
    refine ⟨hfmeas.ennreal_toReal, ⟨1, fun p ↦ ?_⟩, fun x s t ↦ ?_⟩
    · rw [abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    · simp only [Measure.real]
      rw [integral_toReal (P.measurable_coe (hB (s + t))).aemeasurable (Eventually.of_forall fun y ↦ measure_lt_top _ _), hstep x s t]
  obtain ⟨c, hc⟩ := hconst _ hinv
  have hc' (x : S) (t : ι) : P x (B t) = ENNReal.ofReal c := by
    rw [← hc (x, t), ofReal_measureReal]
  -- under `P_μ`, the event `A` is independent of the past at any time, hence of itself
  have hF (t : ι) (F : Set Ω) (hF : MeasurableSet[𝓕 t] F) : (μ.bind P) (F ∩ A) = ENNReal.ofReal c * (μ.bind P) F := by
    conv_lhs => rw [← hBA t]
    rw [bind_inter_preimage_shift_eq (hX t) (hθ t) (fun x ↦ hcond x t) μ hF (hB t)]
    simp only [hc', lintegral_const, Measure.restrict_apply_univ]
  have hext : (μ.bind P).restrict A = ENNReal.ofReal c • μ.bind P := by
    refine ext_of_generate_finite (⋃ t, {s | MeasurableSet[𝓕 t] s}) ?_ ?_ ?_ ?_
    · exact h𝓕.symm.trans (MeasurableSpace.generateFrom_iUnion_measurableSet fun t ↦ 𝓕 t).symm
    · exact isPiSystem_iUnion_of_monotone _ (fun t ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (𝓕 t)) fun s t hst ↦ 𝓕.mono hst
    · intro F hFt
      obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hFt
      rw [Measure.restrict_apply (𝓕.le t F ht), hF t F ht, Measure.smul_apply, smul_eq_mul]
    · rw [Measure.restrict_apply MeasurableSet.univ, hF 0 Set.univ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul]
  have hAc : (μ.bind P) A = ENNReal.ofReal c := by
    simpa using hF 0 Set.univ MeasurableSet.univ
  have hAA : (μ.bind P) A = (μ.bind P) A * (μ.bind P) A := by
    have h := congrArg (fun Q : Measure Ω ↦ Q A) hext
    simpa [Measure.restrict_apply hAm, ← hAc] using h
  by_cases h0 : (μ.bind P) A = 0
  · exact Or.inl h0
  · right
    have h := hAA.symm
    rwa [ENNReal.mul_eq_left h0 (measure_ne_top _ _)] at h

/-- The form in which this project proves [kallenberg2021], Theorem 26.10 (Orey): the four forms of
strong ergodicity are equivalent for a family `P` of laws with the Markov property at fixed times,
for surjective measurable shifts, a filtration that generates the σ-field, and transition kernels
`P_x(X_t ∈ ·)` which are measurable in the pair of the time and the state. The time set is for
example `ℕ` or `ℝ≥0`; the sequence `a` of times is monotone and tends to infinity. No hypothesis on
the law of `X_0` under `P_x` is needed. -/
theorem isStronglyErgodic_tfae_of_condProb [IsMarkovKernel P] (hX : ∀ t, Measurable (X t)) (hθ : ∀ t, Measurable (θ t))
    (hsurj : ∀ t, Function.Surjective (θ t)) (hadd : ∀ s t ω, θ s (θ t ω) = θ (s + t) ω)
    (heval : ∀ s t ω, X s (θ t ω) = X (s + t) ω)
    (hcond : ∀ x t ⦃B : Set Ω⦄, MeasurableSet B → (P x)⟦θ t ⁻¹' B | 𝓕 t⟧ =ᵐ[P x] fun ω ↦ (P (X t ω)).real B)
    (h𝓕 : ⨆ t, 𝓕 t = m) (hmeas : ∀ B, MeasurableSet B → Measurable fun p : ι × S ↦ P p.2 {ω | X p.1 ω ∈ B})
    {a : ℕ → ι} (ha_mono : Monotone a) (ha : Tendsto a atTop atTop) :
    List.TFAE [
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set Ω),
        MeasurableSet[MeasurableSpace.shiftTail θ] A → (μ.bind P) A = 0 ∨ (μ.bind P) A = 1,
      ∀ (μ : Measure S) [IsProbabilityMeasure μ], IsShiftMixing θ (μ.bind P),
      ∀ f : S × ι → ℝ, IsSpaceTimeInvariant (fun t ↦ P.map (X t)) f → ∃ c, ∀ p, f p = c,
      IsStronglyErgodic θ P] := by
  tfae_have 1 → 2 := by
    intro h μ _ B hB hB0
    have : IsProbabilityMeasure ((μ.bind P)[|B]) := cond_isProbabilityMeasure hB0
    exact tendsto_etvDist_map_of_absolutelyContinuous hθ hadd ha_mono ha (h μ) cond_absolutelyContinuous
  tfae_have 2 → 1 := fun h μ _ A hA ↦ measure_eq_zero_or_one_of_isShiftMixing hθ (h μ) hA
  tfae_have 1 → 4 := by
    intro h μ ν _ _
    let ρ : Measure S := (2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν
    have hρ : IsProbabilityMeasure ρ := ⟨by simp [ρ, ENNReal.inv_two_add_inv_two]⟩
    have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
    have hμρ : μ ≪ ρ := (Measure.absolutelyContinuous_smul h2).trans (Measure.le_add_right le_rfl).absolutelyContinuous
    have hνρ : ν ≪ ρ := (Measure.absolutelyContinuous_smul h2).trans (Measure.le_add_left le_rfl).absolutelyContinuous
    have h1 := tendsto_etvDist_map_of_absolutelyContinuous hθ hadd ha_mono ha (h ρ) (hμρ.comp_right P)
    have h3 := tendsto_etvDist_map_of_absolutelyContinuous hθ hadd ha_mono ha (h ρ) (hνρ.comp_right P)
    have hsum := h1.add h3
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun t ↦ zero_le) fun t ↦ ?_
    refine (etvDist_triangle _ ((ρ.bind P).map (θ t)) _).trans ?_
    rw [etvDist_comm ((μ.bind P).map (θ t))]
  tfae_have 4 → 3 := fun h f hf ↦ exists_eq_const_of_isStronglyErgodic hX hθ heval h hf
  tfae_have 3 → 1 := fun h μ _ A hA ↦
    measure_eq_zero_or_one_of_forall_isSpaceTimeInvariant hX hθ hsurj hadd hcond h𝓕 hmeas ha h μ hA
  tfae_finish

end Core

/-! ### Markov families in continuous time -/

section Family

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Theorem 26.10 (Orey), in continuous time, on other path spaces: the four forms
of strong ergodicity are equivalent for any Markov family whose shifts are surjective and whose
filtration generates the σ-field. The transition kernels are `P_x(X_t ∈ ·)`. -/
theorem isStronglyErgodic_of_isMarkovFamily_tfae {Ω : Type*} {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m}
    {θ : ℝ≥0 → Ω → Ω} {P : Kernel S Ω} (hP : IsMarkovFamily X 𝓕 θ P) (h𝓕 : ⨆ t, 𝓕 t = m) (hθ : ∀ t, Function.Surjective (θ t))
    (hmeas : ∀ B, MeasurableSet B → Measurable fun p : ℝ≥0 × S ↦ P p.2 {ω | X p.1 ω ∈ B}) :
    List.TFAE [
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set Ω),
        MeasurableSet[MeasurableSpace.shiftTail θ] A → (μ.bind P) A = 0 ∨ (μ.bind P) A = 1,
      ∀ (μ : Measure S) [IsProbabilityMeasure μ], IsShiftMixing θ (μ.bind P),
      ∀ f : S × ℝ≥0 → ℝ, IsSpaceTimeInvariant (fun t ↦ P.map (X t)) f → ∃ c, ∀ p, f p = c,
      IsStronglyErgodic θ P] := by
  have := hP.isMarkovKernel
  exact isStronglyErgodic_tfae_of_condProb (a := fun n : ℕ ↦ (n : ℝ≥0)) (fun t ↦ (hP.adapted t).mono (𝓕.le t) le_rfl) hP.measurable_shift hθ
    hP.shift_shift hP.eval_shift hP.condProb_shift h𝓕 hmeas (fun _ _ hij ↦ Nat.cast_le.mpr hij) tendsto_natCast_atTop_atTop

/-- Used for [kallenberg2021], Theorem 26.20 (i): for a Markov family and any initial measure `μ`,
possibly infinite, the image of `P_μ` under the shift `θ_t` is `P_{μ κ_t}`, where
`κ_t = P.map (X t)`. -/
theorem map_shift_bind_of_isMarkovFamily {Ω : Type*} {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m}
    {θ : ℝ≥0 → Ω → Ω} {P : Kernel S Ω} (hP : IsMarkovFamily X 𝓕 θ P) (t : ℝ≥0) (μ : Measure S) :
    (μ.bind P).map (θ t) = (μ.bind (P.map (X t))).bind P := by
  have := hP.isMarkovKernel
  exact map_shift_bind ((hP.adapted t).mono (𝓕.le t) le_rfl) (hP.measurable_shift t) (fun x ↦ hP.condProb_shift x t) μ

end Family

end Kallenberg.Internal.ErgodicTheory
