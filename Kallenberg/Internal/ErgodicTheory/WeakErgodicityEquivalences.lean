/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.StationaryProcess
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Kallenberg.Internal.ErgodicTheory.StrongErgodicityMarkov
public import Kallenberg.Internal.ErgodicTheory.AveragedLawErgodicity
public import Kallenberg.Internal.Measure.TotalVariation
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Internal.Markov.PathKernel
public import Kallenberg.Internal.Markov.StrongMarkov

/-! # Auxiliary results

Equivalent forms of weak ergodicity: the common argument, and discrete time.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeakErgodicity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### The common argument -/

section Core

variable {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω} {A : Type*} [AddZeroClass A] [MeasurableSpace A]
  {T : A → Ω → Ω} {π : ℝ≥0 → A} {ρ : A → ℝ≥0} {X : A → Ω → S} {P : Kernel S Ω}

/-- The mean of `g (X 0)` under the averaged laws of a law `Q` is `c`, if `g (X a)` has the mean `c`
under `Q` for every `a`. The process satisfies `X 0 (T a ω) = X a ω`. -/
theorem lintegral_eval_zero_timeAveragedMap (hT : IsMeasurableFlow T) (hπ : Measurable π) (hX : Measurable (X 0))
    (hX0 : ∀ a ω, X 0 (T a ω) = X a ω) (Q : Measure Ω) [SFinite Q] {g : S → ℝ≥0∞} (hg : Measurable g) {c : ℝ≥0∞}
    (hc : ∀ a, ∫⁻ ω, g (X a ω) ∂Q = c) (t : ℝ≥0) : ∫⁻ ω, g (X 0 ω) ∂Q.timeAveragedMap (fun u ↦ T (π u)) t = c := by
  have hθ : Measurable fun p : Ω × ℝ≥0 ↦ T (π p.2) p.1 := hT.measurable_uncurry.comp (measurable_fst.prodMk (hπ.comp measurable_snd))
  have hgX : Measurable fun ω ↦ g (X 0 ω) := hg.comp hX
  have hTu : ∀ u, Measurable (T (π u)) := fun u ↦ hθ.comp (measurable_id.prodMk measurable_const)
  rw [Measure.timeAveragedMap, Measure.lintegral_bind (measurable_map_mul_right (θ := fun u ↦ T (π u)) hθ Q t).aemeasurable hgX.aemeasurable]
  have h1 : ∀ s : ℝ≥0, ∫⁻ ω, g (X 0 ω) ∂Q.map (T (π (s * t))) = c := fun s ↦ by
    rw [lintegral_map hgX (hTu _)]
    simp only [hX0, hc]
  simp only [h1, lintegral_const, Measure.restrict_apply_univ, lebesgueNNReal_Icc_zero_one, mul_one]

/-- Step for [kallenberg2021], Theorem 26.11, from (iv) to (iii): if the averaged laws from any two
initial distributions approach each other in total variation, then a bounded, measurable function
that is invariant under all the transition kernels `P.map (X a)` is a constant. -/
theorem exists_forall_eq_of_isWeaklyErgodic [IsMarkovKernel P] (hT : IsMeasurableFlow T) (hπ : Measurable π) (hX : ∀ a, Measurable (X a))
    (hX0 : ∀ a ω, X 0 (T a ω) = X a ω) (h : IsWeaklyErgodic (fun u ↦ T (π u)) P) {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C)
    (hinv : ∀ a x, f x = (P.map (X a)).transitionOp f x) : ∃ c, ∀ x, f x = c := by
  obtain ⟨C, hC⟩ := hbdd
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ hS.elim x⟩
  have hθ : Measurable fun p : Ω × ℝ≥0 ↦ T (π p.2) p.1 := hT.measurable_uncurry.comp (measurable_fst.prodMk (hπ.comp measurable_snd))
  have h0 : ∀ y, 0 ≤ f y + C := fun y ↦ by linarith [(abs_le.1 (hC y)).1]
  have hgm : Measurable fun y ↦ ENNReal.ofReal (f y + C) := (hf.add_const C).ennreal_ofReal
  have hmean : ∀ x a, ∫⁻ ω, ENNReal.ofReal (f (X a ω) + C) ∂P x = ENNReal.ofReal (f x + C) := by
    intro x a
    have hint : Integrable (fun ω ↦ f (X a ω)) (P x) :=
      Integrable.of_bound (hf.comp (hX a)).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hC _)
    have h1 : f x = ∫ ω, f (X a ω) ∂P x := by
      rw [hinv a x, Kernel.transitionOp, Kernel.map_apply _ (hX a), integral_map (hX a).aemeasurable hf.aestronglyMeasurable]
    have h2 := ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ f (X a ω) + C) (hint.add (integrable_const C)) (ae_of_all _ fun ω ↦ h0 _)
    rw [← h2, integral_add hint (integrable_const C), ← h1]
    simp
  have key : ∀ x y, f x ≤ f y := by
    intro x y
    have hlim := h (Measure.dirac x) (Measure.dirac y)
    rw [Measure.dirac_bind P.measurable, Measure.dirac_bind P.measurable] at hlim
    have h2 := (tendsto_const_nhds (x := ENNReal.ofReal (f y + C))).add
      (ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.ofReal_ne_top (r := 2 * C))))
    rw [mul_zero, add_zero] at h2
    have h3 : ENNReal.ofReal (f x + C) ≤ ENNReal.ofReal (f y + C) := by
      refine ge_of_tendsto' h2 fun t ↦ ?_
      have := isProbabilityMeasure_timeAveragedMap_of_measurable (θ := fun u ↦ T (π u)) hθ (P x) t
      have := isProbabilityMeasure_timeAveragedMap_of_measurable (θ := fun u ↦ T (π u)) hθ (P y) t
      have h4 := Kallenberg.Internal.Measure.setLIntegral_le_add_mul_etvDist (α := (P x).timeAveragedMap (fun u ↦ T (π u)) t)
        (β := (P y).timeAveragedMap (fun u ↦ T (π u)) t) (h := fun ω ↦ ENNReal.ofReal (f (X 0 ω) + C)) (M := ENNReal.ofReal (2 * C))
        (fun ω ↦ ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hC (X 0 ω))).2])) Set.univ
      rwa [setLIntegral_univ, setLIntegral_univ, lintegral_eval_zero_timeAveragedMap hT hπ (hX 0) hX0 (P x) hgm (hmean x) t,
        lintegral_eval_zero_timeAveragedMap hT hπ (hX 0) hX0 (P y) hgm (hmean y) t] at h4
    linarith [(ENNReal.ofReal_le_ofReal_iff (h0 y)).1 h3]
  exact ⟨f x₀, fun x ↦ le_antisymm (key x x₀) (key x₀ x)⟩

omit [AddZeroClass A] [MeasurableSpace A] in
/-- Step for [kallenberg2021], Theorem 26.11, from (iii) to (i), for one event `I`: suppose that
`P_x (B ∩ I) = E_x (P_{X_a} I ; B)` for every event `B` of the past at any time `a`, and that the
bounded, measurable functions that are invariant under all the kernels `P.map (X a)` are constant.
Then `I` has the probability `0` or `1` under `P_μ`, for every initial distribution `μ`. -/
theorem bind_eq_zero_or_one_of_forall_invariant_const [SemilatticeSup A] [IsMarkovKernel P] {𝓕 : A → MeasurableSpace Ω} (hX : ∀ a, Measurable (X a))
    (h𝓕 : Monotone 𝓕) (h𝓕m : ⨆ a, 𝓕 a = m) {I : Set Ω} (hI : MeasurableSet I)
    (hM : ∀ x a ⦃B : Set Ω⦄, MeasurableSet[𝓕 a] B → P x (B ∩ I) = ∫⁻ ω in B, P (X a ω) I ∂P x)
    (h : ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → (∀ a x, f x = (P.map (X a)).transitionOp f x) → ∃ c, ∀ x, f x = c)
    (μ : Measure S) [IsProbabilityMeasure μ] : (μ.bind P) I = 0 ∨ (μ.bind P) I = 1 := by
  have h𝓕le : ∀ a, 𝓕 a ≤ m := fun a ↦ (le_iSup 𝓕 a).trans h𝓕m.le
  have hPI : Measurable fun x ↦ P x I := P.measurable_coe hI
  obtain ⟨c, hc⟩ := h (fun x ↦ (P x).real I) hPI.ennreal_toReal
    ⟨1, fun x ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩ fun a x ↦ by
      have h1 := hM x a (B := Set.univ) MeasurableSet.univ
      rw [Set.univ_inter, setLIntegral_univ] at h1
      simp only [Kernel.transitionOp, measureReal_def]
      rw [Kernel.map_apply _ (hX a), integral_map (hX a).aemeasurable hPI.ennreal_toReal.aestronglyMeasurable, h1]
      exact (integral_toReal (hPI.comp (hX a)).aemeasurable (ae_of_all _ fun ω ↦ measure_lt_top _ _)).symm
  obtain ⟨x₀⟩ : Nonempty S := nonempty_of_isProbabilityMeasure μ
  have hc' : ∀ x, P x I = P x₀ I := fun x ↦ (measureReal_eq_measureReal_iff).1 ((hc x).trans (hc x₀).symm)
  have hF : ∀ a ⦃B : Set Ω⦄, MeasurableSet[𝓕 a] B → P x₀ (B ∩ I) = P x₀ I * P x₀ B := fun a B hB ↦ by
    rw [hM x₀ a hB]
    simp only [hc', lintegral_const, Measure.restrict_apply_univ]
  have hext : (P x₀).restrict I = P x₀ I • P x₀ := by
    refine ext_of_generate_finite (⋃ a, {B | MeasurableSet[𝓕 a] B}) ?_ ?_ ?_ ?_
    · exact h𝓕m.symm.trans (MeasurableSpace.generateFrom_iUnion_measurableSet 𝓕).symm
    · exact isPiSystem_iUnion_of_monotone _ (fun a ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (𝓕 a)) fun a b hab ↦ h𝓕 hab
    · intro B hB
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hB
      rw [Measure.restrict_apply (h𝓕le a B ha), hF a ha, Measure.smul_apply, smul_eq_mul]
    · simp
  have hsq : P x₀ I = P x₀ I * P x₀ I := by
    have h1 := congrArg (fun Q : Measure Ω ↦ Q I) hext
    simpa [Measure.restrict_apply hI] using h1
  have hμ : (μ.bind P) I = P x₀ I := by
    rw [Measure.bind_apply hI P.aemeasurable]
    simp [hc']
  rw [hμ]
  by_cases h0 : P x₀ I = 0
  · exact Or.inl h0
  · right
    have h1 := hsq.symm
    rwa [ENNReal.mul_eq_left h0 (measure_ne_top _ _)] at h1

/-- Used for [kallenberg2021], Theorem 26.11, in continuous and in discrete time: the four forms of
weak ergodicity are equivalent. The flow `T` has times in `A`, and `π` reads its time on the
half-line, with `π (u + ρ a) = π u + a`. The process satisfies `X 0 (T a ω) = X a ω`, the σ-fields
`𝓕 a` increase and generate the σ-field of the sample space, and `P_x (B ∩ I) = E_x (P_{X_a} I ; B)`
for `B` in `𝓕 a` and `I` invariant. That `X 0 = x` almost surely under `P_x` is not needed. The
transition kernels are `P.map (X a)`. -/
theorem isWeaklyErgodic_comp_tfae [SemilatticeSup A] [IsMarkovKernel P] {𝓕 : A → MeasurableSpace Ω} (hT : IsMeasurableFlow T) (hπ : Measurable π)
    (hρ : ∀ u a, π (u + ρ a) = π u + a) (hX : ∀ a, Measurable (X a)) (hX0 : ∀ a ω, X 0 (T a ω) = X a ω) (h𝓕 : Monotone 𝓕) (h𝓕m : ⨆ a, 𝓕 a = m)
    (hM : ∀ x a ⦃B : Set Ω⦄, MeasurableSet[𝓕 a] B → ∀ ⦃I : Set Ω⦄, MeasurableSet[MeasurableSpace.jointInvariants T] I →
      P x (B ∩ I) = ∫⁻ ω in B, P (X a ω) I ∂P x) :
    List.TFAE [
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (I : Set Ω),
        MeasurableSet[MeasurableSpace.jointInvariants T] I → (μ.bind P) I = 0 ∨ (μ.bind P) I = 1,
      ∀ (μ : Measure S) [IsProbabilityMeasure μ], IsWeaklyShiftMixing (fun u ↦ T (π u)) (μ.bind P),
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → (∀ a x, f x = (P.map (X a)).transitionOp f x) → ∃ c, ∀ x, f x = c,
      IsWeaklyErgodic (fun u ↦ T (π u)) P] := by
  tfae_have 1 ↔ 2 := forall_congr' fun μ ↦ forall_congr' fun _ ↦ (isWeaklyShiftMixing_comp_iff hT hπ hρ (μ.bind P)).symm
  tfae_have 1 → 4 := by
    intro h μ ν _ _
    refine (forall_jointInvariants_eq_iff_tendsto_etvDist hT hπ hρ (μ.bind P) (ν.bind P)).1 fun I hI ↦ ?_
    have hIm : MeasurableSet I := jointInvariants_le T I hI
    let η : Measure S := (2⁻¹ : ℝ≥0∞) • μ + (2⁻¹ : ℝ≥0∞) • ν
    have hη : IsProbabilityMeasure η := ⟨by simp [η, ENNReal.inv_two_add_inv_two]⟩
    have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
    have hμη : μ ≪ η := (Measure.absolutelyContinuous_smul h2).trans (Measure.le_add_right le_rfl).absolutelyContinuous
    have hνη : ν ≪ η := (Measure.absolutelyContinuous_smul h2).trans (Measure.le_add_left le_rfl).absolutelyContinuous
    rcases h η I hI with h0 | h1
    · rw [hμη.comp_right P h0, hνη.comp_right P h0]
    · have h3 := (prob_compl_eq_zero_iff hIm).2 h1
      rw [(prob_compl_eq_zero_iff hIm).1 (hμη.comp_right P h3), (prob_compl_eq_zero_iff hIm).1 (hνη.comp_right P h3)]
  tfae_have 4 → 3 := fun h f hf hbdd hinv ↦ exists_forall_eq_of_isWeaklyErgodic hT hπ hX hX0 h hf hbdd hinv
  tfae_have 3 → 1 := fun h μ _ I hI ↦
    bind_eq_zero_or_one_of_forall_invariant_const hX h𝓕 h𝓕m (jointInvariants_le T I hI) (fun x a _ hB ↦ hM x a hB hI) h μ
  tfae_finish

end Core

/-! ### The Markov property on a space of paths -/

section PathSpace

/-- The supremum of the coordinate filtration on a space of paths is the product σ-field. -/
theorem iSup_filtration_piLE {ι S : Type*} [Preorder ι] [MeasurableSpace S] :
    ⨆ t, Filtration.piLE (X := fun _ : ι ↦ S) t = (inferInstance : MeasurableSpace (ι → S)) := by
  refine le_antisymm (iSup_le fun t ↦ (Filtration.piLE (X := fun _ : ι ↦ S)).le t) ?_
  change (⨆ s, MeasurableSpace.comap (fun x : ι → S ↦ x s) inferInstance) ≤ ⨆ t, Filtration.piLE (X := fun _ : ι ↦ S) t
  refine iSup_le fun s ↦ le_trans ?_ (le_iSup (fun t ↦ Filtration.piLE (X := fun _ : ι ↦ S) t) s)
  change _ ≤ MeasurableSpace.comap (Preorder.restrictLe (π := fun _ : ι ↦ S) s) MeasurableSpace.pi
  rw [← measurable_iff_comap_le]
  exact (measurable_pi_apply (X := fun _ : Set.Iic s ↦ S) ⟨s, Set.mem_Iic.2 le_rfl⟩).comp (comap_measurable _)

variable {ι S : Type*} [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι] [CanonicallyOrderedAdd ι] [OrderBot ι] [Sub ι] [OrderedSub ι]
  [MeasurableSpace S] {μ : ι → Kernel S S} {P : Kernel S (ι → S)}

/-- For path laws `P_x`, the conditional probability of `θ_t⁻¹ B` given the coordinates up to a
fixed time `t` is `P_{X_t} B`. -/
private theorem condProb_shiftPath_of_isPathLaw (hP : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (P x)) (x : S) (t : ι)
    {B : Set (ι → S)} (hB : MeasurableSet B) :
    (P x)⟦shiftPath t ⁻¹' B | Filtration.piLE (X := fun _ : ι ↦ S) t⟧ =ᵐ[P x] fun ω ↦ (P (ω t)).real B := by
  let X : ι → (ι → S) → S := fun t ω ↦ ω t
  let τ : (ι → S) → WithTop ι := fun _ ↦ (t : WithTop ι)
  have : IsProbabilityMeasure (P x) := (hP x).isProbabilityMeasure
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ι ↦ S)) τ := isStoppingTime_const _ t
  have hcount : (Set.range τ).Countable :=
    (Set.countable_singleton ((t : WithTop ι))).mono (by rintro y ⟨x, rfl⟩; simp [τ])
  have hsm : HasStrongMarkovAt X P τ hτ.ambientSpace (P x) :=
    Kallenberg.Internal.Markov.hasStrongMarkovAt_of_countable_range (P := P x) (X := X) (μ := μ) (Q := P) (hP x).hasTransitionKernels hP hτ hcount
  have hcond := (Kallenberg.Internal.Markov.hasStrongMarkovAt_const_iff (X := X) (Q := P) (P := P x) (𝓖 := hτ.ambientSpace) t).1 hsm
  have hamb : hτ.ambientSpace = Filtration.piLE (X := fun _ : ι ↦ S) t := by
    obtain ⟨h, hh⟩ := Kallenberg.ambientSpace_const (Filtration.piLE (X := fun _ : ι ↦ S)) t
    exact hh
  rw [hamb] at hcond
  simpa [X, τ] using hcond B hB

/-- The Markov property at a fixed time `t` for path laws `P_x` on the space of all paths, in
discrete or continuous time: `P_x (B ∩ θ_t⁻¹ D) = E_x (P_{X_t} D ; B)` for every event `B` that
depends on the coordinates up to `t`. -/
theorem measure_inter_preimage_shiftPath_eq (hP : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (P x)) (x : S) (t : ι)
    {B D : Set (ι → S)} (hB : MeasurableSet[Filtration.piLE (X := fun _ : ι ↦ S) t] B) (hD : MeasurableSet D) :
    P x (B ∩ shiftPath t ⁻¹' D) = ∫⁻ ω in B, P (ω t) D ∂P x := by
  have : IsMarkovKernel P := ⟨fun x ↦ (hP x).isProbabilityMeasure⟩
  exact measure_inter_preimage_shift_eq (X := fun t (ω : ι → S) ↦ ω t) (θ := shiftPath) (measurable_pi_apply t) (measurable_shiftPath t)
    (fun x _ hB ↦ condProb_shiftPath_of_isPathLaw hP x t hB) x hB hD

end PathSpace

/-! ### Discrete time -/

section Discrete

variable {S : Type*} [MeasurableSpace S]

/-- The shifts of the space of sequences are a measurable flow. -/
theorem isMeasurableFlow_shiftPath_nat : IsMeasurableFlow (shiftPath : ℕ → (ℕ → S) → ℕ → S) where
  add s t := by
    funext x u
    simp only [shiftPath, Function.comp_apply, add_assoc]
  measurable_uncurry := measurable_from_prod_countable_left fun n ↦ measurable_shiftPath n

/-- A bounded, measurable function with `f = κ f` satisfies `f = κ ^ n f` for every `n`. -/
theorem eq_transitionOp_pow_of_eq_transitionOp {κ : Kernel S S} [IsMarkovKernel κ] {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C)
    (h : ∀ x, f x = κ.transitionOp f x) (n : ℕ) (x : S) : f x = (κ ^ n).transitionOp f x := by
  obtain ⟨C, hC⟩ := hbdd
  have hprob : ∀ n x, IsProbabilityMeasure ((κ ^ n) x) := fun n x ↦ by
    rw [← Kallenberg.Internal.Markov.map_eval_pathKernel κ n x]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply n).aemeasurable).2 inferInstance
  induction n with
  | zero =>
    rw [pow_zero]
    change f x = ∫ y, f y ∂(Kernel.id : Kernel S S) x
    rw [Kernel.id_apply, integral_dirac' _ _ hf.stronglyMeasurable]
  | succ n ih =>
    have := hprob (n + 1) x
    have hint : Integrable f ((κ ^ (n + 1)) x) := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
    rw [pow_succ'] at hint ⊢
    refine ih.trans ?_
    rw [Kernel.transitionOp, Kernel.transitionOp]
    refine Eq.trans ?_ (Kernel.integral_comp (η := κ) (κ := κ ^ n) hint).symm
    exact integral_congr_ae (ae_of_all _ h)

/-- [kallenberg2021], Theorem 26.11, in discrete time: for the Markov chain with one-step kernel
`κ`, on any measurable space, these are equivalent: (i) the invariant σ-field is trivial under
`P_μ`, for every initial distribution `μ`; (ii) `P_μ` is weakly mixing for every `μ`; (iii) every
bounded, measurable, invariant function `f = κ f` is a constant; (iv) the distance in total
variation between `∫_0^1 P_μ ∘ θ_{[st]}⁻¹ ds` and `∫_0^1 P_ν ∘ θ_{[st]}⁻¹ ds` tends to `0` as
`t → ∞`, for all `μ` and `ν`. -/
theorem isWeaklyErgodic_nat_tfae (κ : Kernel S S) [IsMarkovKernel κ] :
    List.TFAE [
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set (ℕ → S)),
        MeasurableSet[MeasurableSpace.jointInvariants (shiftPath : ℕ → (ℕ → S) → ℕ → S)] A →
          (μ.bind κ.pathKernel) A = 0 ∨ (μ.bind κ.pathKernel) A = 1,
      ∀ (μ : Measure S) [IsProbabilityMeasure μ], IsWeaklyShiftMixing (fun s ↦ shiftPath ⌊s⌋₊) (μ.bind κ.pathKernel),
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → (∀ x, f x = κ.transitionOp f x) → ∃ c, ∀ x, f x = c,
      IsWeaklyErgodic (fun s ↦ shiftPath ⌊s⌋₊) κ.pathKernel] := by
  have hcore := isWeaklyErgodic_comp_tfae (T := (shiftPath : ℕ → (ℕ → S) → ℕ → S)) (π := fun u : ℝ≥0 ↦ ⌊u⌋₊) (ρ := fun a : ℕ ↦ (a : ℝ≥0))
    (X := fun (n : ℕ) (ω : ℕ → S) ↦ ω n) (P := κ.pathKernel) (𝓕 := fun n ↦ Filtration.piLE (X := fun _ : ℕ ↦ S) n)
    isMeasurableFlow_shiftPath_nat Nat.measurable_floor (fun _ _ ↦ Nat.floor_add_natCast zero_le _) (fun n ↦ measurable_pi_apply n)
    (fun a ω ↦ by simp only [shiftPath, zero_add]) (fun _ _ h ↦ (Filtration.piLE (X := fun _ : ℕ ↦ S)).mono h) iSup_filtration_piLE
    (fun x n B hB I hI ↦ by
      obtain ⟨hIm, hIinv⟩ := measurableSet_jointInvariants_iff.1 hI
      have h := measure_inter_preimage_shiftPath_eq (μ := fun n ↦ κ ^ n) (Kallenberg.Internal.Markov.isPathLaw_pathKernel κ) x n hB hIm
      rwa [hIinv n] at h)
  have hker : ∀ n : ℕ, κ.pathKernel.map (fun ω : ℕ → S ↦ ω n) = κ ^ n := fun n ↦ Kernel.ext fun x ↦ by
    rw [Kernel.map_apply _ (measurable_pi_apply n), Kallenberg.Internal.Markov.map_eval_pathKernel κ n x]
  simp only [hker] at hcore
  have hiii : (∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → (∀ (n : ℕ) x, f x = (κ ^ n).transitionOp f x) → ∃ c, ∀ x, f x = c) ↔
      ∀ f : S → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → (∀ x, f x = κ.transitionOp f x) → ∃ c, ∀ x, f x = c :=
    ⟨fun h f hf hb hinv ↦ h f hf hb (eq_transitionOp_pow_of_eq_transitionOp hf hb hinv),
      fun h f hf hb hinv ↦ h f hf hb fun x ↦ by simpa only [pow_one] using hinv 1 x⟩
  rwa [hiii] at hcore

end Discrete

end Kallenberg.Internal.ErgodicTheory
