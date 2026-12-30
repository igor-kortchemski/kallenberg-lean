/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.Markov.PathLaws
public import Kallenberg.Internal.Markov.PathKernel

/-! # Auxiliary results: space-time invariance and martingales

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SpaceTimeInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [MeasurableSpace S]

/-- If `X` has the transition kernels `μ s t` under each law `P x` for one filtration `𝓕`, and `P`
is a Markov kernel, then `X` has these kernels under every probability mixture `μ₀.bind P`. -/
theorem hasTransitionKernels_bind {ι Ω : Type*} {m : MeasurableSpace Ω} [Preorder ι]
    {P : Kernel S Ω} [IsMarkovKernel P] {X : ι → Ω → S} {𝓕 : Filtration ι m}
    {μ : ι → ι → Kernel S S} (hP : ∀ x, HasTransitionKernels X 𝓕 μ (P x))
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    HasTransitionKernels X 𝓕 μ (μ₀.bind P) := by
  classical
  have hadapted : Adapted 𝓕 X := by
    intro t
    by_cases hS : Nonempty S
    · exact (hP hS.some).adapted t
    · have : IsEmpty S := not_nonempty_iff.mp hS
      by_cases hΩ : Nonempty Ω
      · exact (hP (X t hΩ.some)).adapted t
      · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
        exact @measurable_of_empty Ω S (𝓕 t) _ _ (X t)
  have hmarkov : ∀ s t, s ≤ t → IsMarkovKernel (μ s t) :=
    fun s t hst ↦ ⟨fun x ↦ ((hP x).isMarkovKernel hst).isProbabilityMeasure x⟩
  refine ⟨hadapted, hmarkov, ?_⟩
  intro s t hst B hB
  have hmarkov_st : IsMarkovKernel (μ s t) := hmarkov s t hst
  have hQprob : IsProbabilityMeasure (μ₀.bind P) :=
    isProbabilityMeasure_bind P.aemeasurable
      (ae_of_all _ fun x ↦ IsMarkovKernel.isProbabilityMeasure x)
  have hQt : Measurable (X t) := (hadapted t).mono (𝓕.le t) le_rfl
  have hQs : Measurable (X s) := (hadapted s).mono (𝓕.le s) le_rfl
  refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (P := μ₀.bind P) (𝓖 := 𝓕 s) (𝓕.le s)
    (ξ := X s) (η := X t) (hadapted s) hQt (μ s t)).2 ?_ (B := B) hB
  intro A hA
  have hAm : MeasurableSet A := 𝓕.le s A hA
  ext C hC
  have hL : ((μ₀.bind P).restrict A).map (X t) C = (μ₀.bind P) (A ∩ X t ⁻¹' C) := by
    rw [Measure.map_apply hQt hC, Measure.restrict_apply (hQt hC), Set.inter_comm]
  have hmeasC : Measurable fun ω ↦ μ s t (X s ω) C :=
    ((μ s t).measurable_coe hC).comp hQs
  have hR : ((μ s t) ∘ₘ (((μ₀.bind P).restrict A).map (X s))) C =
      ∫⁻ ω in A, μ s t (X s ω) C ∂(μ₀.bind P) := by
    rw [Measure.bind_apply hC (μ s t).aemeasurable,
      lintegral_map ((μ s t).measurable_coe hC) hQs]
  rw [hL, hR, Measure.bind_apply (hAm.inter (hQt hC)) P.aemeasurable]
  have hper (x : S) :
      P x (A ∩ X t ⁻¹' C) = ∫⁻ ω in A, μ s t (X s ω) C ∂(P x) := by
    -- conditional probability under `P x`
    have hprob : IsProbabilityMeasure (P x) := IsMarkovKernel.isProbabilityMeasure x
    have hBt : MeasurableSet (X t ⁻¹' C) := hQt hC
    have hmeas' : Measurable fun ω ↦ μ s t (X s ω) C := hmeasC
    have h1 : ∫ ω in A, ((P x)⟦X t ⁻¹' C | 𝓕 s⟧) ω ∂(P x) = (P x).real (A ∩ X t ⁻¹' C) := by
      rw [setIntegral_condExp (𝓕.le s) ((integrable_const (1 : ℝ)).indicator hBt) hA,
        setIntegral_indicator hBt]
      simp
    have h2 : ∫ ω in A, ((P x)⟦X t ⁻¹' C | 𝓕 s⟧) ω ∂(P x) =
        (∫⁻ ω in A, μ s t (X s ω) C ∂(P x)).toReal := by
      rw [integral_congr_ae (ae_restrict_of_ae ((hP x).condProb hst hC))]
      simp only [Measure.real]
      exact integral_toReal hmeas'.aemeasurable
        (Eventually.of_forall fun ω ↦ measure_lt_top _ _)
    have hfin : ∫⁻ ω in A, μ s t (X s ω) C ∂(P x) ≠ ∞ := by
      refine ne_top_of_le_ne_top (measure_ne_top (P x) A) ?_
      calc ∫⁻ ω in A, μ s t (X s ω) C ∂(P x) ≤ ∫⁻ _ in A, 1 ∂(P x) :=
            lintegral_mono fun ω ↦ prob_le_one
        _ = P x A := by simp
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin]
    exact h1.symm.trans h2
  have hmeas_ind : AEMeasurable (A.indicator fun ω ↦ μ s t (X s ω) C) (μ₀.bind P) :=
    (hmeasC.indicator hAm).aemeasurable
  calc ∫⁻ x, P x (A ∩ X t ⁻¹' C) ∂μ₀
      = ∫⁻ x, ∫⁻ ω in A, μ s t (X s ω) C ∂(P x) ∂μ₀ := lintegral_congr hper
    _ = ∫⁻ ω in A, μ s t (X s ω) C ∂(μ₀.bind P) := by
          rw [← lintegral_indicator hAm, Measure.lintegral_bind P.aemeasurable hmeas_ind]
          exact lintegral_congr fun x ↦ (lintegral_indicator hAm _).symm

/-- If `X` has the transition kernels `μ` under `P` and `g : S → ℝ` is bounded and measurable, then
`E[g(X_t) | 𝓕_s] = ∫ g dμ_{s,t}(X_s)` almost surely, for `s ≤ t`. -/
theorem condExp_comp_eq_integral {ι Ω : Type*} {m : MeasurableSpace Ω}
    [Preorder ι] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → S} {𝓕 : Filtration ι m}
    {μ : ι → ι → Kernel S S} (hX : HasTransitionKernels X 𝓕 μ P) {s t : ι} (hst : s ≤ t)
    {g : S → ℝ} (hg : Measurable g) (hb : ∃ C : ℝ, ∀ y, |g y| ≤ C) :
    P[(fun ω ↦ g (X t ω)) | 𝓕 s] =ᵐ[P] fun ω ↦ ∫ y, g y ∂(μ s t (X s ω)) := by
  obtain ⟨C, hC⟩ := hb
  let C' := max C 0
  have hC' : ∀ y, |g y| ≤ C' := fun y ↦ (hC y).trans (le_max_left C 0)
  have hXt : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hXs : Measurable (X s) := (hX.adapted s).mono (𝓕.le s) le_rfl
  have hmarkov_st : IsMarkovKernel (μ s t) := hX.isMarkovKernel hst
  have hG_meas : Measurable fun x : S ↦ ∫ y, g y ∂(μ s t x) :=
    (StronglyMeasurable.integral_kernel hg.stronglyMeasurable).measurable
  have hG : StronglyMeasurable[𝓕 s] (fun ω ↦ ∫ y, g y ∂(μ s t (X s ω))) := by
    have h : Measurable[𝓕 s] (fun ω ↦ ∫ y, g y ∂(μ s t (X s ω))) :=
      hG_meas.comp (hX.adapted s)
    exact h.stronglyMeasurable
  have hG_bound (ω : Ω) : |∫ y, g y ∂(μ s t (X s ω))| ≤ C' := by
    have h := norm_integral_le_of_norm_le_const (μ := μ s t (X s ω)) (f := g) (C := C')
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC' y)
    rwa [probReal_univ, mul_one] at h
  have hgXt_int : Integrable (fun ω ↦ g (X t ω)) P :=
    Integrable.of_bound (hg.comp hXt).aestronglyMeasurable C'
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC' (X t ω))
  have hG_strong : StronglyMeasurable fun ω ↦ ∫ y, g y ∂(μ s t (X s ω)) :=
    hG.mono (𝓕.le s)
  have hG_int : Integrable (fun ω ↦ ∫ y, g y ∂(μ s t (X s ω))) P :=
    Integrable.of_bound hG_strong.aestronglyMeasurable C'
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hG_bound ω)
  have hmap : ∀ A, MeasurableSet[𝓕 s] A →
      (P.restrict A).map (X t) = μ s t ∘ₘ (P.restrict A).map (X s) := by
    intro A hA
    exact (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (P := P) (𝓖 := 𝓕 s) (𝓕.le s)
      (ξ := X s) (η := X t) (hX.adapted s) hXt (μ s t)).1 (hX.condProb hst) A hA
  have hg_eq : ∀ A : Set Ω, MeasurableSet[𝓕 s] A → P A < ∞ →
      ∫ ω in A, (∫ y, g y ∂(μ s t (X s ω))) ∂P = ∫ ω in A, g (X t ω) ∂P := by
    intro A hA _
    have hint_comp : Integrable g ((μ s t ∘ₖ Kernel.const Unit ((P.restrict A).map (X s))) ()) := by
      rw [← Measure.comp_eq_comp_const_apply]
      exact Integrable.of_bound hg.aestronglyMeasurable C'
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC' y)
    have hR : ∫ y, g y ∂((P.restrict A).map (X t)) = ∫ ω in A, g (X t ω) ∂P := by
      rw [integral_map hXt.aemeasurable hg.aestronglyMeasurable]
    calc ∫ ω in A, (∫ y, g y ∂(μ s t (X s ω))) ∂P
        = ∫ ω, (∫ y, g y ∂(μ s t (X s ω))) ∂(P.restrict A) := rfl
      _ = ∫ x, (∫ y, g y ∂(μ s t x)) ∂((P.restrict A).map (X s)) := by
            rw [integral_map hXs.aemeasurable hG_meas.aestronglyMeasurable]
      _ = ∫ y, g y ∂(μ s t ∘ₘ (P.restrict A).map (X s)) := by
            rw [Measure.comp_eq_comp_const_apply]
            exact (Kernel.integral_comp (κ := Kernel.const Unit ((P.restrict A).map (X s)))
              (η := μ s t) (a := ()) hint_comp).symm
      _ = ∫ y, g y ∂((P.restrict A).map (X t)) := by rw [← hmap A hA]
      _ = ∫ ω in A, g (X t ω) ∂P := hR
  exact (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) hgXt_int
    (fun A _ _ ↦ hG_int.integrableOn) (fun A hA hAf ↦ hg_eq A hA hAf)
    hG.aestronglyMeasurable).symm

/-- The space-time invariance characterization for a general ordered time set, with transition
kernels `κ (t - s)` that need not form a semigroup. -/
private theorem isSpaceTimeInvariant_iff_forall_martingale_of_canonicallyOrderedAdd {ι : Type*} [AddCommMonoid ι]
    [LinearOrder ι] [IsOrderedCancelAddMonoid ι] [CanonicallyOrderedAdd ι] [Sub ι] [OrderedSub ι]
    [MeasurableSpace ι] {Ω : Type*} {m : MeasurableSpace Ω} {X : ι → Ω → S} {𝓕 : Filtration ι m}
    {P : Kernel S Ω} [IsMarkovKernel P] {κ : ι → Kernel S S}
    (h0 : ∀ x, (P x).map (X 0) = Measure.dirac x)
    (hP : ∀ x, HasTransitionKernels X 𝓕 (fun s t ↦ κ (t - s)) (P x))
    {f : S × ι → ℝ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ p, |f p| ≤ C) :
    IsSpaceTimeInvariant κ f ↔
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (s : ι),
        Martingale (fun t ω ↦ f (X t ω, s + t)) 𝓕 (μ.bind P) := by
  constructor
  · intro hf_inv μ _ s
    have hXμ : HasTransitionKernels X 𝓕 (fun s t ↦ κ (t - s)) (μ.bind P) :=
      hasTransitionKernels_bind hP μ
    have : IsProbabilityMeasure (μ.bind P) :=
      isProbabilityMeasure_bind P.aemeasurable
        (ae_of_all _ fun x ↦ IsMarkovKernel.isProbabilityMeasure x)
    refine ⟨?_, ?_⟩
    · intro t
      have hXt : Measurable[𝓕 t] (X t) := hXμ.adapted t
      have hft : Measurable fun y : S ↦ f (y, s + t) :=
        hf.comp (measurable_id.prodMk measurable_const)
      exact hft.stronglyMeasurable.comp_measurable hXt
    · intro i j hij
      have hg_meas : Measurable fun y : S ↦ f (y, s + j) :=
        hf.comp (measurable_id.prodMk measurable_const)
      have hb' : ∃ C : ℝ, ∀ y : S, |f (y, s + j)| ≤ C := by
        obtain ⟨C, hC⟩ := hb
        exact ⟨C, fun y ↦ hC (y, s + j)⟩
      have hstep := condExp_comp_eq_integral (hX := hXμ) hij hg_meas hb'
      refine hstep.trans ?_
      filter_upwards with ω
      have hi := hf_inv.eq_integral (X i ω) (s + i) (j - i)
      have hs : s + i + (j - i) = s + j := by
        rw [add_assoc, add_tsub_cancel_of_le hij]
      rw [hi, hs]
  · intro hmart
    refine ⟨hf, hb, ?_⟩
    intro x s t
    have hprob : IsProbabilityMeasure (P x) := IsMarkovKernel.isProbabilityMeasure x
    have hX0 : Measurable (X 0) := (hP x).adapted 0 |>.mono (𝓕.le 0) le_rfl
    have hXt : Measurable (X t) := (hP x).adapted t |>.mono (𝓕.le t) le_rfl
    have hfs : Measurable fun y : S ↦ f (y, s) :=
      hf.comp (measurable_id.prodMk measurable_const)
    have hft : Measurable fun y : S ↦ f (y, s + t) :=
      hf.comp (measurable_id.prodMk measurable_const)
    have ha : ∫ ω, f (X 0 ω, s + 0) ∂(P x) = f (x, s) := by
      have h := integral_map (μ := P x) (φ := X 0) (f := fun y ↦ f (y, s))
        hX0.aemeasurable hfs.aestronglyMeasurable
      rw [h0 x] at h
      rw [integral_dirac' (fun y ↦ f (y, s)) x hfs.stronglyMeasurable] at h
      simpa [add_zero] using h.symm
    have hmap : (P x).map (X t) = κ t x := by
      have h := Kallenberg.Internal.Markov.map_eq_bind_initial (μ := κ) (hP x) t
      rw [h0 x, Measure.dirac_bind (Kernel.measurable (κ t)) x] at h
      exact h
    have hb' : ∫ ω, f (X t ω, s + t) ∂(P x) = ∫ y, f (y, s + t) ∂(κ t x) := by
      have h := integral_map (μ := P x) (φ := X t) (f := fun y ↦ f (y, s + t))
        hXt.aemeasurable hft.aestronglyMeasurable
      rw [hmap] at h
      exact h.symm
    have hM := hmart (Measure.dirac x) s
    have hPx : (Measure.dirac x).bind P = P x := Measure.dirac_bind (Kernel.measurable P) x
    have hcond := hM.2 0 t zero_le
    have h_int_eq : ∫ ω, f (X 0 ω, s + 0) ∂((Measure.dirac x).bind P) =
        ∫ ω, f (X t ω, s + t) ∂((Measure.dirac x).bind P) := by
      have : IsProbabilityMeasure ((Measure.dirac x).bind P) := by rw [hPx]; exact hprob
      calc ∫ ω, f (X 0 ω, s + 0) ∂((Measure.dirac x).bind P)
          = ∫ ω, (((Measure.dirac x).bind P)[(fun ω ↦ f (X t ω, s + t)) | 𝓕 0]) ω
              ∂((Measure.dirac x).bind P) := by
                refine integral_congr_ae ?_
                filter_upwards [hcond.symm] with ω hω
                exact hω
        _ = ∫ ω, f (X t ω, s + t) ∂((Measure.dirac x).bind P) :=
              integral_condExp (μ := (Measure.dirac x).bind P) (m := 𝓕 0) (𝓕.le 0)
                (f := fun ω ↦ f (X t ω, s + t))
    calc f (x, s) = ∫ ω, f (X 0 ω, s + 0) ∂(P x) := ha.symm
      _ = ∫ ω, f (X t ω, s + t) ∂(P x) := by
            rw [← hPx]
            exact h_int_eq
      _ = ∫ y, f (y, s + t) ∂(κ t x) := hb'

/-- [kallenberg2021], Lemma 26.9: for a continuous-time Markov process and a bounded, measurable
function `f` on `S × ℝ₊`, these are equivalent: (i) `f` is space-time invariant; (ii) for every
initial distribution `μ` and every `s ≥ 0`, the process `f(X_t, s + t)` is a martingale under `P_μ`.
The state space is any measurable space, and the sample space and the filtration are any ones for
which the Markov property holds, with the transition kernels `κ` and the initial law `δ_x` under
`P_x`. The book also assumes that `κ` is a transition semigroup; it is not needed. The points of the
state space need not be separated by measurable sets, so only the law of `X_0` is given. -/
theorem isSpaceTimeInvariant_iff_forall_martingale {Ω : Type*} {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m}
    {P : Kernel S Ω} [IsMarkovKernel P] {κ : ℝ≥0 → Kernel S S}
    (h0 : ∀ x, (P x).map (X 0) = Measure.dirac x) (hP : ∀ x, HasTransitionKernels X 𝓕 (fun s t ↦ κ (t - s)) (P x))
    {f : S × ℝ≥0 → ℝ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ p, |f p| ≤ C) :
    IsSpaceTimeInvariant κ f ↔
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (s : ℝ≥0), Martingale (fun t ω ↦ f (X t ω, s + t)) 𝓕 (μ.bind P) := by
  exact isSpaceTimeInvariant_iff_forall_martingale_of_canonicallyOrderedAdd h0 hP hf hb

/-- [kallenberg2021], Lemma 26.9, in discrete time: the same equivalence for the Markov chain with
one-step kernel `κ`. The book states the lemma in continuous time only. -/
theorem isSpaceTimeInvariant_iff_forall_martingale_nat {κ : Kernel S S} [IsMarkovKernel κ] {f : S × ℕ → ℝ} (hf : Measurable f)
    (hb : ∃ C, ∀ p, |f p| ≤ C) :
    IsSpaceTimeInvariant (fun n ↦ κ ^ n) f ↔
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (s : ℕ),
        Martingale (fun n (x : ℕ → S) ↦ f (x n, s + n)) Filtration.piLE (μ.bind κ.pathKernel) := by
  have hmarkov_path : IsMarkovKernel κ.pathKernel :=
    ⟨fun x ↦ (Kallenberg.Internal.Markov.isPathLaw_pathKernel κ x).isProbabilityMeasure⟩
  have h0 : ∀ x : S, (κ.pathKernel x).map ((fun n (w : ℕ → S) ↦ w n) 0) = Measure.dirac x := by
    intro x
    have h := (Kallenberg.Internal.Markov.isPathLaw_pathKernel κ x).map_bot
    simpa using h
  have hP : ∀ x : S, HasTransitionKernels (fun n (w : ℕ → S) ↦ w n) Filtration.piLE
      (fun s t ↦ (fun n : ℕ ↦ κ ^ n) (t - s)) (κ.pathKernel x) := by
    intro x
    exact (Kallenberg.Internal.Markov.isPathLaw_pathKernel κ x).hasTransitionKernels
  exact isSpaceTimeInvariant_iff_forall_martingale_of_canonicallyOrderedAdd h0 hP hf hb

end Kallenberg.Internal.ErgodicTheory
