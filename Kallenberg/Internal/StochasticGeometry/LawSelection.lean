/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.Internal.StochasticGeometry.RationalPast
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Kallenberg.Internal.StochasticEquations.SolutionKernelMixtures
-- `import all` for the private `integral_bind_eq_of_bounded`, `measurable_integral_probabilityMeasure`
import all Kallenberg.Internal.StochasticEquations.SolutionKernelMixtures

/-! # Auxiliary results: Borel selection and arbitrary mixtures

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RateProblemLaws`.

If the local martingale problem `D` has exactly one solution from each deterministic starting point,
these solutions form a Markov kernel, and the solutions with an arbitrary initial law `μ` are
exactly the mixture of the kernel by `μ`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticGeometry

open StoppedTests

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-! ### The countable conditions for a deterministic starting point -/

/-- For a deterministic starting point, the indicators of the initial events in the tests are
superfluous. -/
private lemma LawSelection.law_iff_of_map_eq_dirac {D : Spec Z} {H : ℕ → C(ℝ≥0, Z) → ℝ}
    (hH : ∀ Q : Measure C(ℝ≥0, Z), IsProbabilityMeasure Q → (IsLaw D Q ↔ (∀ᵐ p ∂Q, IsOK D p) ∧
      ∀ i (A : Set Z), MeasurableSet A → ∫ p in {p : C(ℝ≥0, Z) | p 0 ∈ A}, H i p ∂Q = 0))
    {Q : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure Q] {z : Z} (hz : Q.map (fun p ↦ p 0) = Measure.dirac z) :
    IsLaw D Q ↔ (∀ᵐ p ∂Q, IsOK D p) ∧ ∀ i, ∫ p, H i p ∂Q = 0 := by
  have h0 : Measurable fun p : C(ℝ≥0, Z) ↦ p 0 := measurable_eval 0
  have hae : ∀ᵐ p ∂Q, p 0 = z := by
    have h : ∀ᵐ y ∂(Q.map fun p ↦ p 0), y = z := by
      rw [hz]
      exact (ae_dirac_iff (measurableSet_singleton z)).2 rfl
    exact ae_of_ae_map h0.aemeasurable h
  rw [hH Q inferInstance]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨fun h ↦ by simpa using h Set.univ .univ, fun h A hA ↦ ?_⟩
  by_cases hzA : z ∈ A
  · have hu : {p : C(ℝ≥0, Z) | p 0 ∈ A} =ᵐ[Q] Set.univ := eventuallyEqSet_univ.2 (hae.mono fun p hp ↦ by
      simpa [hp] using hzA)
    rw [setIntegral_congr_set hu, setIntegral_univ, h]
  · have hu : {p : C(ℝ≥0, Z) | p 0 ∈ A} =ᵐ[Q] (∅ : Set C(ℝ≥0, Z)) := eventuallyEqSet_empty.2 (hae.mono fun p hp ↦ by
      simpa [hp] using hzA)
    rw [setIntegral_congr_set hu, setIntegral_empty]

/-- The set of the starting points paired with the solutions from them is measurable. -/
private lemma LawSelection.measurableSet_graph (D : Spec Z) :
    MeasurableSet {x : Z × ProbabilityMeasure C(ℝ≥0, Z) | IsLaw D (x.2 : Measure C(ℝ≥0, Z)) ∧
      (x.2 : Measure C(ℝ≥0, Z)).map (fun p ↦ p 0) = Measure.dirac x.1} := by
  obtain ⟨H, hHb, hH⟩ := exists_isLaw_iff_countable_rationalPast_tests D
  have h0 : Measurable fun p : C(ℝ≥0, Z) ↦ p 0 := measurable_eval 0
  let _ := Kallenberg.Internal.StochasticEquations.standardBorelSpace_probabilityMeasure (S := Z)
  let F : Z × ProbabilityMeasure C(ℝ≥0, Z) → ProbabilityMeasure Z := fun x ↦
    ⟨(x.2 : Measure C(ℝ≥0, Z)).map (fun p ↦ p 0), (Measure.isProbabilityMeasure_map_iff h0.aemeasurable).2 inferInstance⟩
  let G : Z × ProbabilityMeasure C(ℝ≥0, Z) → ProbabilityMeasure Z := fun x ↦ ⟨Measure.dirac x.1, inferInstance⟩
  have hF : Measurable F :=
    ((Measure.measurable_map _ h0).comp (measurable_subtype_coe.comp measurable_snd)).subtype_mk
  have hG : Measurable G := (Measure.measurable_dirac.comp measurable_fst).subtype_mk
  have h1 : MeasurableSet {x : Z × ProbabilityMeasure C(ℝ≥0, Z) | (x.2 : Measure C(ℝ≥0, Z)) {p | IsOK D p}ᶜ = 0} :=
    ((Measure.measurable_coe (measurableSet_ok D).compl).comp (measurable_subtype_coe.comp measurable_snd))
      (measurableSet_singleton 0)
  have h2 (i : ℕ) : MeasurableSet {x : Z × ProbabilityMeasure C(ℝ≥0, Z) | ∫ p, H i p ∂(x.2 : Measure C(ℝ≥0, Z)) = 0} :=
    ((Kallenberg.Internal.StochasticEquations.measurable_integral_probabilityMeasure (hHb i).1 (K := 1) (hHb i).2).comp
      measurable_snd) (measurableSet_singleton 0)
  convert (measurableSet_eq_fun hF hG).inter (h1.inter (MeasurableSet.iInter h2)) using 1
  ext x
  have hx : F x = G x ↔ (x.2 : Measure C(ℝ≥0, Z)).map (fun p ↦ p 0) = Measure.dirac x.1 := Subtype.ext_iff
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, hx]
  rw [and_comm]
  exact and_congr_right fun h ↦ LawSelection.law_iff_of_map_eq_dirac hH h

/-- If every starting point has exactly one solution, the solutions depend measurably on the
starting point. -/
private lemma LawSelection.exists_measurable (D : Spec Z)
    (h : ∀ z, ∃! Q, IsLaw D Q ∧ Q.map (fun p ↦ p 0) = Measure.dirac z) :
    ∃ s : Z → ProbabilityMeasure C(ℝ≥0, Z), Measurable s ∧ ∀ z, IsLaw D (s z : Measure C(ℝ≥0, Z)) ∧
      (s z : Measure C(ℝ≥0, Z)).map (fun p ↦ p 0) = Measure.dirac z := by
  have hS : StandardBorelSpace C(ℝ≥0, Z) := Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_continuousMap
  let _ := Kallenberg.Internal.StochasticEquations.standardBorelSpace_probabilityMeasure (S := C(ℝ≥0, Z))
  let R : Set (Z × ProbabilityMeasure C(ℝ≥0, Z)) := {x | IsLaw D (x.2 : Measure C(ℝ≥0, Z)) ∧
    (x.2 : Measure C(ℝ≥0, Z)).map (fun p ↦ p 0) = Measure.dirac x.1}
  let _ : StandardBorelSpace R := (LawSelection.measurableSet_graph D).standardBorel
  let f : R → Z := fun x ↦ x.1.1
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · have hxy' : x.1.1 = y.1.1 := hxy
      refine Subtype.ext (Prod.ext hxy' (Subtype.ext ((h x.1.1).unique x.2 ?_)))
      rw [hxy']
      exact y.2
    · obtain ⟨Q, hQ, -⟩ := h z
      exact ⟨⟨(z, ⟨Q, hQ.1.1⟩), hQ⟩, rfl⟩
  have hs := Kallenberg.measurable_inverse_of_bijective_standardBorel f (measurable_fst.comp measurable_subtype_coe) hf
  refine ⟨fun z ↦ ((Equiv.ofBijective f hf).symm z).1.2, measurable_snd.comp (measurable_subtype_coe.comp hs), fun z ↦ ?_⟩
  have hz : ((Equiv.ofBijective f hf).symm z).1.1 = z := (Equiv.ofBijective f hf).apply_symm_apply z
  have h2 := ((Equiv.ofBijective f hf).symm z).2
  exact ⟨h2.1, h2.2.trans (by rw [hz])⟩

/-! ### Mixtures and disintegrations -/

/-- A mixture of solutions with deterministic starting points is a solution, whose initial law is
the mixing measure. -/
theorem LawSelection.law_bind (D : Spec Z) (k : Kernel Z C(ℝ≥0, Z)) [IsMarkovKernel k]
    (hk : ∀ z, IsLaw D (k z) ∧ (k z).map (fun p ↦ p 0) = Measure.dirac z) (μ : Measure Z) [IsProbabilityMeasure μ] :
    IsLaw D (μ.bind k) ∧ (μ.bind k).map (fun p ↦ p 0) = μ := by
  obtain ⟨H, hHb, hH⟩ := exists_isLaw_iff_countable_rationalPast_tests D
  have h0 : Measurable fun p : C(ℝ≥0, Z) ↦ p 0 := measurable_eval 0
  have hP : IsProbabilityMeasure (μ.bind k) := inferInstanceAs (IsProbabilityMeasure (k ∘ₘ μ))
  refine ⟨(hH _ hP).2 ⟨?_, fun i A hA ↦ ?_⟩, ?_⟩
  · change (μ.bind k) {p | IsOK D p}ᶜ = 0
    rw [Measure.bind_apply (measurableSet_ok D).compl k.aemeasurable, lintegral_eq_zero_iff
      (k.measurable_coe (measurableSet_ok D).compl)]
    exact ae_of_all _ fun z ↦ ae_iff.1 (((hH _ inferInstance).1 (hk z).1).1)
  · have hA' : MeasurableSet {p : C(ℝ≥0, Z) | p 0 ∈ A} := h0 hA
    rw [← integral_indicator hA', Kallenberg.Internal.StochasticEquations.integral_bind_eq_of_bounded ((hHb i).1.indicator hA')
      (K := 1) fun p ↦ (norm_indicator_le_norm_self _ _).trans ((hHb i).2 p)]
    simp only [integral_indicator hA', ((hH _ inferInstance).1 (hk _).1).2 i A hA, integral_zero]
  · calc (μ.bind k).map (fun p ↦ p 0) = μ.bind fun z ↦ (k z).map (fun p ↦ p 0) :=
        Measure.map_bind k.aemeasurable h0.aemeasurable
      _ = μ.bind fun z ↦ Measure.dirac z := Measure.bind_congr_right (ae_of_all _ fun z ↦ (hk z).2)
      _ = μ := Measure.bind_dirac

/-- Every solution is the mixture, by its initial law, of a Markov kernel whose values are almost
everywhere solutions with a deterministic starting point. -/
theorem LawSelection.exists_disintegration (D : Spec Z) {Q : Measure C(ℝ≥0, Z)} (hQ : IsLaw D Q) {μ : Measure Z}
    (hμ : Q.map (fun p ↦ p 0) = μ) :
    ∃ κ : Kernel Z C(ℝ≥0, Z), IsMarkovKernel κ ∧ Q = μ.bind κ ∧
      ∀ᵐ z ∂μ, IsLaw D (κ z) ∧ (κ z).map (fun p ↦ p 0) = Measure.dirac z := by
  obtain ⟨H, hHb, hH⟩ := exists_isLaw_iff_countable_rationalPast_tests D
  have h0 : Measurable fun p : C(ℝ≥0, Z) ↦ p 0 := measurable_eval 0
  have hP : IsProbabilityMeasure Q := hQ.1
  have hS : StandardBorelSpace C(ℝ≥0, Z) := Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_continuousMap
  have hne : Nonempty C(ℝ≥0, Z) := nonempty_of_isProbabilityMeasure Q
  have hPμ : IsProbabilityMeasure μ := hμ ▸ (Measure.isProbabilityMeasure_map_iff h0.aemeasurable).2 hP
  obtain ⟨hok, hzero⟩ := (hH Q hP).1 hQ
  let κ : Kernel Z C(ℝ≥0, Z) := condDistrib (id : C(ℝ≥0, Z) → C(ℝ≥0, Z)) (fun p ↦ p 0) Q
  have hdis : μ ⊗ₘ κ = Q.map fun p ↦ (p 0, p) := by
    have h := compProd_map_condDistrib (μ := Q) (X := fun p : C(ℝ≥0, Z) ↦ p 0) (Y := (id : C(ℝ≥0, Z) → C(ℝ≥0, Z)))
      h0.aemeasurable measurable_id.aemeasurable
    rwa [hμ] at h
  have hpair : Measurable fun p : C(ℝ≥0, Z) ↦ (p 0, p) := h0.prodMk measurable_id
  have hbind : Q = μ.bind κ := by
    rw [← Measure.snd_compProd μ κ, hdis]
    simpa using (Measure.snd_map_prodMk (μ := Q) (X := fun p : C(ℝ≥0, Z) ↦ p 0)
      (Y := (id : C(ℝ≥0, Z) → C(ℝ≥0, Z))) h0 measurable_id).symm
  refine ⟨κ, inferInstance, hbind, ?_⟩
  -- the conditional laws are carried by the admissible paths
  have h1 : ∀ᵐ z ∂μ, ∀ᵐ p ∂κ z, IsOK D p := by
    refine Measure.ae_ae_of_ae_compProd (p := fun x : Z × C(ℝ≥0, Z) ↦ IsOK D x.2) ?_
    rw [hdis]
    exact (ae_map_iff hpair.aemeasurable (measurable_snd (measurableSet_ok D))).2 hok
  -- the conditional laws are carried by the paths with the given starting point
  have h2 : ∀ᵐ z ∂μ, ∀ᵐ p ∂κ z, p 0 = z := by
    refine Measure.ae_ae_of_ae_compProd (p := fun x : Z × C(ℝ≥0, Z) ↦ x.2 0 = x.1) ?_
    rw [hdis]
    exact (ae_map_iff hpair.aemeasurable (measurableSet_eq_fun (h0.comp measurable_snd) measurable_fst)).2
      (ae_of_all _ fun _ ↦ rfl)
  -- the tests vanish under the conditional laws
  have h3 : ∀ᵐ z ∂μ, ∀ i, ∫ p, H i p ∂κ z = 0 := by
    refine ae_all_iff.2 fun i ↦ ?_
    have hint : Integrable (fun x : Z × C(ℝ≥0, Z) ↦ H i x.2) (μ ⊗ₘ κ) :=
      Integrable.of_bound ((hHb i).1.comp measurable_snd).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ (hHb i).2 x.2)
    have hint' : Integrable (fun z ↦ ∫ p, H i p ∂κ z) μ :=
      Integrable.of_bound (hHb i).1.stronglyMeasurable.integral_kernel.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
        simpa using norm_integral_le_of_norm_le_const (μ := κ z) (f := H i) (C := 1) (ae_of_all _ (hHb i).2))
    refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hint' fun A hA _ ↦ ?_
    have h4 := Measure.setIntegral_compProd (f := fun x : Z × C(ℝ≥0, Z) ↦ H i x.2) hA MeasurableSet.univ hint.integrableOn
    simp only [setIntegral_univ] at h4
    rw [← h4, hdis, setIntegral_map (f := fun x : Z × C(ℝ≥0, Z) ↦ H i x.2) (hA.prod .univ)
      ((hHb i).1.comp measurable_snd).aestronglyMeasurable hpair.aemeasurable]
    simpa [Set.preimage, Set.mem_prod] using hzero i A hA
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  have hz : (κ z).map (fun p ↦ p 0) = Measure.dirac z := by
    rw [Measure.map_congr hz2, Measure.map_const, measure_univ, one_smul]
  exact ⟨(LawSelection.law_iff_of_map_eq_dirac hH hz).2 ⟨hz1, hz3⟩, hz⟩

/-! ### The kernel of the solutions -/

/-- If the local martingale problem `D` has exactly one solution from each deterministic starting
point, these solutions form a Markov kernel `k`, and for every initial law `μ` the mixture
`μ.bind k` is the only solution with initial law `μ`. -/
theorem LawSelection.select (D : Spec Z) (h : ∀ z, ∃! Q, IsLaw D Q ∧ Q.map (fun p ↦ p 0) = Measure.dirac z) :
    ∃ k : Kernel Z C(ℝ≥0, Z), IsMarkovKernel k ∧
      (∀ z, IsLaw D (k z) ∧ (k z).map (fun p ↦ p 0) = Measure.dirac z) ∧
      ∀ μ : Measure Z, IsProbabilityMeasure μ → ∀ Q, (IsLaw D Q ∧ Q.map (fun p ↦ p 0) = μ) ↔ Q = μ.bind k := by
  obtain ⟨s, hs, hsol⟩ := LawSelection.exists_measurable D h
  let k : Kernel Z C(ℝ≥0, Z) := ⟨fun z ↦ (s z : Measure C(ℝ≥0, Z)), measurable_subtype_coe.comp hs⟩
  have hk : IsMarkovKernel k := ⟨fun z ↦ (s z).2⟩
  refine ⟨k, hk, hsol, fun μ hμ Q ↦ ⟨fun ⟨hQ, hQμ⟩ ↦ ?_, ?_⟩⟩
  · obtain ⟨κ, -, hκ, hae⟩ := LawSelection.exists_disintegration D hQ hQμ
    rw [hκ]
    exact Measure.bind_congr_right (hae.mono fun z hz ↦ (h z).unique hz (hsol z))
  · rintro rfl
    exact LawSelection.law_bind D k hsol μ

end Kallenberg.Internal.StochasticGeometry
