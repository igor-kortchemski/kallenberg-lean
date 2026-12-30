/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Conditioning.Extension
public import Kallenberg.Internal.Supplements.BrownianBridge
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Laws of the Gaussian drivers, and transfer of a representation

Checks of `IsStandardGaussianSequence`, `IsBrownianRealOnUnitInterval` and
`IsBrownianVecOnUnitInterval` by the laws of the sequences and of the paths, and the transfer of a
representation of a process to an extension of the probability space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

local notation "I" => unitInterval

universe u

namespace Kallenberg.Internal.Exchangeability

/-! ### Transfer of a representation -/

/-- Transfer of a representation from a sequence of times to all times, by [kallenberg2021],
Corollary 8.18. Let `X` be a process on `T`, and let the maps `Φ t` be measurable on a standard
Borel space `V`. Suppose that the sequence `X (D n)` has the law of the sequence `Φ (D n) ∘ V₀`, and
that for every `t` there are indices `n k` such that `X (D (n k))` and `Φ (D (n k)) ∘ V₀` converge
in measure to `X t` and to `Φ t ∘ V₀`. Then some extension of the probability space carries a random
element `V'` with the law of `V₀` such that `X t = Φ t ∘ V'` almost surely, for every `t`. -/
theorem exists_extension_eq_comp_of_tendstoInMeasure
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T E : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : T → Ω → E} (hXm : ∀ t, Measurable (X t)) {D : ℕ → T}
    {V : Type*} [MeasurableSpace V] [StandardBorelSpace V]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {V₀ : Ω₀ → V} (hV₀ : Measurable V₀)
    {Φ : T → V → E} (hΦm : ∀ t, Measurable (Φ t))
    (hident : IdentDistrib (fun ω n ↦ X (D n) ω) (fun ω n ↦ Φ (D n) (V₀ ω)) P P₀)
    (hcont : ∀ t, ∃ n : ℕ → ℕ,
      TendstoInMeasure P (fun k ω ↦ X (D (n k)) ω) atTop (fun ω ↦ X t ω) ∧
      TendstoInMeasure P₀ (fun k ω ↦ Φ (D (n k)) (V₀ ω)) atTop (fun ω ↦ Φ t (V₀ ω))) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (V' : Ω' → V),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        Measurable V' ∧ IdentDistrib V' V₀ P' P₀ ∧
        ∀ t, ∀ᵐ ω ∂P', X t (π ω) = Φ t (V' ω) := by
  let ξ : Ω → ℕ → E := fun ω n ↦ X (D n) ω
  let f : V → ℕ → E := fun v n ↦ Φ (D n) v
  have hξ : Measurable ξ := measurable_pi_iff.2 fun n ↦ hXm (D n)
  have hf : Measurable f := measurable_pi_iff.2 fun n ↦ hΦm (D n)
  have hident' : IdentDistrib ξ (f ∘ V₀) P P₀ := by
    simpa [ξ, f, Function.comp_def] using hident
  obtain ⟨Ω', mΩ', P', π, V', hP', hMP, hsurj, hV'm, hV'law, heq⟩ :=
    Kallenberg.Internal.Conditioning.exists_extension_eq_comp (P := P) (P₀ := P₀)
      (ξ := ξ) (η := V₀) hξ hV₀ hf hident'
  refine ⟨Ω', mΩ', P', π, V', hP', hMP, hsurj, hV'm, hV'law, ?_⟩
  intro t
  obtain ⟨n, hXn, hΦn⟩ := hcont t
  have hπconv : TendstoInMeasure P' (fun k ω ↦ X (D (n k)) (π ω)) atTop
      (fun ω ↦ X t (π ω)) := by
    intro ε hε
    have hset : ∀ k, MeasurableSet {ω : Ω | ε ≤ edist (X (D (n k)) ω) (X t ω)} := fun k ↦
      measurableSet_le measurable_const ((hXm (D (n k))).edist (hXm t))
    have hfun : (fun k ↦ P' {ω | ε ≤ edist (X (D (n k)) (π ω)) (X t (π ω))}) =
        (fun k ↦ P {ω | ε ≤ edist (X (D (n k)) ω) (X t ω)}) := by
      funext k
      rw [← hMP.map_eq, Measure.map_apply_of_aemeasurable hMP.aemeasurable (hset k)]
      rfl
    rw [hfun]
    exact hXn ε hε
  have hΦconv' : TendstoInMeasure P' (fun k ω ↦ Φ (D (n k)) (V' ω)) atTop
      (fun ω ↦ Φ t (V' ω)) := by
    intro ε hε
    have hseq : ∀ k, P' {ω | ε ≤ edist (Φ (D (n k)) (V' ω)) (Φ t (V' ω))} =
        P₀ {ω | ε ≤ edist (Φ (D (n k)) (V₀ ω)) (Φ t (V₀ ω))} := by
      intro k
      let pairMap : V → E × E := fun v ↦ (Φ (D (n k)) v, Φ t v)
      have hpair : Measurable pairMap := (hΦm (D (n k))).prodMk (hΦm t)
      have hI : IdentDistrib (pairMap ∘ V') (pairMap ∘ V₀) P' P₀ := hV'law.comp hpair
      have hset : MeasurableSet {p : E × E | ε ≤ edist p.1 p.2} :=
        measurableSet_le measurable_const (measurable_fst.edist measurable_snd)
      simpa [pairMap, Function.comp_def] using hI.measure_mem_eq hset
    exact (hΦn ε hε).congr' (Filter.Eventually.of_forall fun k ↦ (hseq k).symm)
  have heq_n : ∀ n, ∀ᵐ ω ∂P', X (D n) (π ω) = Φ (D n) (V' ω) := by
    intro n
    filter_upwards [heq] with ω hω
    exact congrFun hω n
  have hseq_eq : ∀ k, (fun ω ↦ X (D (n k)) (π ω)) =ᵐ[P']
      (fun ω ↦ Φ (D (n k)) (V' ω)) := fun k ↦ heq_n (n k)
  have hseqToPhi : TendstoInMeasure P' (fun k ω ↦ X (D (n k)) (π ω)) atTop
      (fun ω ↦ Φ t (V' ω)) :=
    hΦconv'.congr_left fun k ↦ (hseq_eq k).symm
  exact tendstoInMeasure_ae_unique hπconv hseqToPhi

/-! ### Standard Gaussian sequences -/

private lemma infinitePi_gaussianReal_map_vec (d : ℕ) :
    (Measure.infinitePi (fun _ : ℕ × Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map
        (fun x (n : ℕ) ↦
          (WithLp.toLp 2 (fun k : Fin d ↦ x (n, k)) : EuclideanSpace ℝ (Fin d))) =
      Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  classical
  let eLp : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  let e₁ : (ℕ × Fin d → ℝ) ≃ᵐ (ℕ → Fin d → ℝ) := MeasurableEquiv.curry ℕ (Fin d) ℝ
  let e₂ : (ℕ → Fin d → ℝ) ≃ᵐ (ℕ → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEquiv.piCongrRight fun _ : ℕ ↦ eLp
  have hmap : (fun x : ℕ × Fin d → ℝ ↦
      fun n : ℕ ↦ (WithLp.toLp 2 (fun k : Fin d ↦ x (n, k)) : EuclideanSpace ℝ (Fin d))) =
      e₂ ∘ e₁ := by
    funext x n
    rfl
  have hcurry : (Measure.infinitePi (fun _ : ℕ × Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map e₁ =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    simpa [e₁, Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin d) ↦ (gaussianReal 0 1 : Measure ℝ)))
  have hpi : (Measure.infinitePi (fun _ : ℕ ↦ Measure.pi fun _ : Fin d ↦
        (gaussianReal 0 1 : Measure ℝ))).map e₂ =
      Measure.infinitePi (fun _ : ℕ ↦
        (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)).map eLp) := by
    change Measure.map (fun x (i : ℕ) ↦ eLp (x i))
      (Measure.infinitePi (fun _ : ℕ ↦
        Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))) = _
    exact Measure.infinitePi_map_pi (fun _ : ℕ ↦
      Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))
      (fun _ : ℕ ↦ eLp.measurable)
  rw [hmap]
  calc
    (Measure.infinitePi (fun _ : ℕ × Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map (e₂ ∘ e₁)
        = ((Measure.infinitePi (fun _ : ℕ × Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map e₁).map e₂ := by
          rw [Measure.map_map e₂.measurable e₁.measurable]
    _ = (Measure.infinitePi (fun _ : ℕ ↦ Measure.pi fun _ : Fin d ↦
            (gaussianReal 0 1 : Measure ℝ))).map e₂ := by
          rw [hcurry]
    _ = Measure.infinitePi (fun _ : ℕ ↦
            (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)).map eLp) := by
          rw [hpi]
    _ = Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
          congr 1
          funext _
          exact map_pi_eq_stdGaussian

private lemma stdGaussian_map_coord {d : ℕ} (k : Fin d) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ x k) = gaussianReal 0 1 := by
  classical
  let eLp : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmapPi : (Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map eLp =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    change (Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map (WithLp.toLp 2) = _
    exact map_pi_eq_stdGaussian
  have hproj : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) := by fun_prop
  calc
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ x k)
        = ((Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map eLp).map
            (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) := by
          rw [hmapPi]
    _ = (Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map
          ((fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ∘ eLp) := by
          rw [Measure.map_map hproj eLp.measurable]
    _ = (Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map (fun y : Fin d → ℝ ↦ y k) := by
          rfl
    _ = gaussianReal 0 1 := by
          simpa using Measure.pi_map_eval (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) k

private lemma infinitePi_stdGaussian_map_coord {d : ℕ} :
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun x (p : ℕ × Fin d) ↦ x p.1 p.2) =
      Measure.infinitePi (fun _ : ℕ × Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  classical
  let eLp : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  let e₁ : (ℕ → EuclideanSpace ℝ (Fin d)) ≃ᵐ (ℕ → Fin d → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ : ℕ ↦ eLp.symm
  let e₂ : (ℕ → Fin d → ℝ) ≃ᵐ (ℕ × Fin d → ℝ) :=
    (MeasurableEquiv.curry ℕ (Fin d) ℝ).symm
  have hmap : (fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦
      fun p : ℕ × Fin d ↦ x p.1 p.2) = e₂ ∘ e₁ := by
    funext x p
    rfl
  rw [hmap]
  have hmapPi : (Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map eLp =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    change (Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map (WithLp.toLp 2) = _
    exact map_pi_eq_stdGaussian
  have hEval : (stdGaussian (EuclideanSpace ℝ (Fin d))).map eLp.symm =
      Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ) := by
    calc
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map eLp.symm
          = ((Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map eLp).map eLp.symm := by
            rw [hmapPi]
      _ = (Measure.pi (fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map (eLp.symm ∘ eLp) := by
            rw [Measure.map_map eLp.symm.measurable eLp.measurable]
      _ = Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ) := by
            have hcomp : eLp.symm ∘ eLp = id := by ext x; simp
            rw [hcomp, Measure.map_id]
  have hpi : (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).map e₁ =
      Measure.infinitePi (fun _ : ℕ ↦
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map eLp.symm) := by
    change Measure.map (fun x (i : ℕ) ↦ eLp.symm (x i))
      (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) = _
    exact Measure.infinitePi_map_pi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
      (fun _ : ℕ ↦ eLp.symm.measurable)
  have hnorm : Measure.infinitePi (fun _ : ℕ ↦
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map eLp.symm) =
      Measure.infinitePi (fun _ : ℕ ↦
        Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    congr 1
    funext _
    exact hEval
  have hcurry : (Measure.infinitePi (fun _ : ℕ ↦
        Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map e₂ =
      Measure.infinitePi (fun _ : ℕ × Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
    simpa [e₂, MeasurableEquiv.curry, Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry_symm
        (fun (_ : ℕ) (_ : Fin d) ↦ (gaussianReal 0 1 : Measure ℝ)))
  calc
    (Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).map (e₂ ∘ e₁)
        = ((Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))).map e₁).map e₂ := by
          rw [Measure.map_map e₂.measurable e₁.measurable]
    _ = (Measure.infinitePi (fun _ : ℕ ↦
          (stdGaussian (EuclideanSpace ℝ (Fin d))).map eLp.symm)).map e₂ := by
          rw [hpi]
    _ = (Measure.infinitePi (fun _ : ℕ ↦ Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ))).map e₂ := by
          rw [hnorm]
    _ = Measure.infinitePi (fun _ : ℕ × Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
          rw [hcurry]

private lemma aemeasurable_stdGaussian_coord {d : ℕ} (k : Fin d) :
    AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (show Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x k by fun_prop).aemeasurable

private lemma covariance_eq_of_identDistrib
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    {X Y : Ω → ℝ} {X' Y' : Ω' → ℝ}
    (h : IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (X' ω, Y' ω)) P P') :
    cov[X, Y; P] = cov[X', Y'; P'] := by
  have hcov1 : cov[Prod.fst, Prod.snd; P.map (fun ω ↦ (X ω, Y ω))] = cov[X, Y; P] := by
    simpa [Function.comp_def] using covariance_map
      (μ := P) (Z := fun ω ↦ (X ω, Y ω))
      (continuous_fst.aestronglyMeasurable) (continuous_snd.aestronglyMeasurable) h.aemeasurable_fst
  have hcov2 : cov[Prod.fst, Prod.snd; P'.map (fun ω ↦ (X' ω, Y' ω))] = cov[X', Y'; P'] := by
    simpa [Function.comp_def] using covariance_map
      (μ := P') (Z := fun ω ↦ (X' ω, Y' ω))
      (continuous_fst.aestronglyMeasurable) (continuous_snd.aestronglyMeasurable) h.aemeasurable_snd
  calc
    cov[X, Y; P] = cov[Prod.fst, Prod.snd; P.map (fun ω ↦ (X ω, Y ω))] := hcov1.symm
    _ = cov[Prod.fst, Prod.snd; P'.map (fun ω ↦ (X' ω, Y' ω))] := by rw [h.map_eq]
    _ = cov[X', Y'; P'] := hcov2

private noncomputable def coordPathEquiv (ι : Type*) :
    (ι → I → ℝ) ≃ᵐ (I → EuclideanSpace ℝ ι) :=
  let e₁ : (ι → I → ℝ) ≃ᵐ (ι × I → ℝ) := (MeasurableEquiv.curry ι I ℝ).symm
  let e₂ : (ι × I → ℝ) ≃ᵐ (I × ι → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : I × ι ↦ ℝ) (Equiv.prodComm ι I)
  let e₃ : (I × ι → ℝ) ≃ᵐ (I → ι → ℝ) := MeasurableEquiv.curry I ι ℝ
  let e₄ : (I → ι → ℝ) ≃ᵐ (I → EuclideanSpace ℝ ι) :=
    MeasurableEquiv.piCongrRight fun _ : I ↦ MeasurableEquiv.toLp 2 (ι → ℝ)
  e₁.trans (e₂.trans (e₃.trans e₄))

private lemma coordPathEquiv_apply (ι : Type*) (f : ι → I → ℝ) (t : I) :
    coordPathEquiv ι f t = WithLp.toLp 2 (fun i ↦ f i t) := rfl

private lemma aemeasurable_vector_path_of_coord {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ι : Type*} [Finite ι] {B : I → Ω → EuclideanSpace ℝ ι}
    (hcoord : ∀ i, AEMeasurable (fun ω (t : I) ↦ B t ω i) P) :
    AEMeasurable (fun ω (t : I) ↦ B t ω) P := by
  classical
  have hseq : AEMeasurable (fun ω (i : ι) ↦ fun t : I ↦ B t ω i) P :=
    aemeasurable_pi_iff.2 hcoord
  have hcomp := (coordPathEquiv ι).measurable.comp_aemeasurable hseq
  have heq : (coordPathEquiv ι) ∘ (fun ω (i : ι) (t : I) ↦ B t ω i) = fun ω (t : I) ↦ B t ω := by
    funext ω t
    change coordPathEquiv ι (fun i ↦ fun t : I ↦ B t ω i) t = B t ω
    rw [coordPathEquiv_apply]
  rwa [heq] at hcomp

/-- Check of `IsBrownianRealOnUnitInterval`: the paths are almost surely continuous, and the law is
that of the restriction to `[0, 1]` of a Brownian motion on `ℝ≥0`. -/
private theorem isBrownianRealOnUnitInterval_iff_identDistrib
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') {X : I → Ω → ℝ} :
    IsBrownianRealOnUnitInterval X P ↔
      (∀ᵐ ω ∂P, Continuous (X · ω)) ∧
        IdentDistrib (fun ω (t : I) ↦ X t ω)
          (fun ω (t : I) ↦ W (unitInterval.toNNReal t) ω) P P' := by
  classical
  let Y : I → Ω' → ℝ := fun t ω ↦ W (unitInterval.toNNReal t) ω
  have hP'prob : IsProbabilityMeasure P' := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hWpre : IsPreBrownianReal W P' := hW.toIsPreBrownianReal
  have hYG : IsGaussianProcess Y P' := hWpre.isGaussianProcess.comp_right unitInterval.toNNReal
  have hY0 : ∀ t : I, ∫ ω, Y t ω ∂P' = 0 := fun t ↦ hWpre.integral_eval (unitInterval.toNNReal t)
  have hYcov : ∀ s t : I, cov[Y s, Y t; P'] = min (s : ℝ) t := by
    intro s t
    rw [hWpre.covariance_eval]
    simp [unitInterval.coe_toNNReal]
  have hYcont : ∀ᵐ ω ∂P', Continuous (fun t : I ↦ Y t ω) := by
    filter_upwards [hW.cont] with ω hω
    exact hω.comp unitInterval.toNNReal_continuous
  constructor
  · intro hX
    refine ⟨hX.cont, ?_⟩
    have hXae : AEMeasurable (fun ω (t : I) ↦ X t ω) P :=
      Kallenberg.Internal.Supplements.aemeasurable_path_of_ae_continuous hX.isGaussianProcess.aemeasurable hX.cont
    have hYae : AEMeasurable (fun ω (t : I) ↦ Y t ω) P' :=
      Kallenberg.Internal.Supplements.aemeasurable_path_of_ae_continuous (fun t ↦ hYG.aemeasurable t) hYcont
    have hfin : ∀ J : Finset I, IdentDistrib (fun ω (t : J) ↦ X t ω)
        (fun ω (t : J) ↦ Y t ω) P P' := by
      intro J
      refine Kallenberg.Internal.Supplements.identDistrib_restrict_of_covariance_eq
        hX.isGaussianProcess hYG hX.integral_eval hY0 ?_ J
      intro s t
      rw [hX.covariance_eval s t, hYcov s t]
    have hpath : IdentDistrib (fun ω (t : I) ↦ X t ω) (fun ω (t : I) ↦ Y t ω) P P' :=
      Kallenberg.Internal.Supplements.identDistrib_path_of_forall_finset hXae hYae hfin
    simpa [Y] using hpath
  · rintro ⟨hcont, hident⟩
    have hidentY : IdentDistrib (fun ω (t : I) ↦ X t ω) (fun ω (t : I) ↦ Y t ω) P P' := by
      simpa [Y] using hident
    refine ⟨?_, ?_, ?_, hcont⟩
    · refine ⟨fun J ↦ ?_⟩
      have hres : IdentDistrib (fun ω (t : J) ↦ X t ω) (fun ω (t : J) ↦ Y t ω) P P' :=
        hidentY.comp (Finset.measurable_restrict J)
      refine ⟨hres.aemeasurable_fst, ?_⟩
      have hmap : P.map (fun ω (t : J) ↦ X (↑t) ω) =
          P'.map (fun ω (t : J) ↦ Y (↑t) ω) := hres.map_eq
      change IsGaussian (P.map (fun ω (t : J) ↦ X (↑t) ω))
      rw [hmap]
      exact (hYG.hasGaussianLaw J).isGaussian_map
    · intro t
      have heval : IdentDistrib (fun ω ↦ X t ω) (fun ω ↦ Y t ω) P P' := by
        simpa [Function.comp_def] using hidentY.comp (measurable_pi_apply t)
      exact heval.integral_eq.trans (hY0 t)
    · intro s t
      have hpair : IdentDistrib (fun ω ↦ (X s ω, X t ω)) (fun ω ↦ (Y s ω, Y t ω)) P P' := by
        have hpm : Measurable (fun f : I → ℝ ↦ (f s, f t)) :=
          (measurable_pi_apply s).prodMk (measurable_pi_apply t)
        simpa [Function.comp_def] using hidentY.comp hpm
      exact (covariance_eq_of_identDistrib hpair).trans (hYcov s t)

section DriverChecks

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}

/-- Check of `IsStandardGaussianSequence`: the vectors `ζ n` are independent, and each has the
standard Gaussian law of `ℝᵈ`. -/
theorem isStandardGaussianSequence_iff_stdGaussian {d : ℕ} {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsStandardGaussianSequence ζ P ↔ iIndepFun ζ P ∧ ∀ n, HasLaw (ζ n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P := by
  classical
  constructor
  · intro hζ
    have hprobP : IsProbabilityMeasure P := hζ.iIndepFun.isProbabilityMeasure
    have hcoord_ae (p : ℕ × Fin d) : AEMeasurable (fun ω ↦ ζ p.1 ω p.2) P :=
      (hζ.hasLaw p.1 p.2).aemeasurable
    have hcoord_ae_fun : AEMeasurable (fun ω (p : ℕ × Fin d) ↦ ζ p.1 ω p.2) P :=
      aemeasurable_pi_iff.2 hcoord_ae
    have hmap_coord : P.map (fun ω (p : ℕ × Fin d) ↦ ζ p.1 ω p.2) =
        Measure.infinitePi (fun _ : ℕ × Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) := by
      rw [hζ.iIndepFun.map_fun_eq_infinitePi_map₀' hcoord_ae]
      congr 1
      funext p
      exact (hζ.hasLaw p.1 p.2).map_eq
    let eLp : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
    have hzeta_ae (n : ℕ) : AEMeasurable (ζ n) P := by
      have hc : AEMeasurable (fun ω (k : Fin d) ↦ ζ n ω k) P :=
        aemeasurable_pi_iff.2 fun k ↦ hcoord_ae (n, k)
      have heq : (eLp ∘ fun ω (k : Fin d) ↦ ζ n ω k) = ζ n := by
        funext ω
        change eLp (fun k ↦ ζ n ω k) = ζ n ω
        change WithLp.toLp 2 (WithLp.ofLp (ζ n ω)) = ζ n ω
        rw [WithLp.toLp_ofLp]
      rw [← heq]
      exact eLp.measurable.comp_aemeasurable hc
    have hvec_ae : AEMeasurable (fun ω (n : ℕ) ↦ ζ n ω) P :=
      aemeasurable_pi_iff.2 hzeta_ae
    have hmap_vec : P.map (fun ω (n : ℕ) ↦ ζ n ω) =
        Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      have hcomp : (fun ω (n : ℕ) ↦ ζ n ω) =
          (fun x : ℕ × Fin d → ℝ ↦
            fun n : ℕ ↦ (WithLp.toLp 2 (fun k : Fin d ↦ x (n, k)) : EuclideanSpace ℝ (Fin d))) ∘
          (fun ω (p : ℕ × Fin d) ↦ ζ p.1 ω p.2) := by
        funext ω n
        change ζ n ω = WithLp.toLp 2 (fun k ↦ ζ n ω k)
        change WithLp.toLp 2 (WithLp.ofLp (ζ n ω)) = ζ n ω
        rw [WithLp.toLp_ofLp]
      have hmeas : Measurable (fun x : ℕ × Fin d → ℝ ↦
          fun n : ℕ ↦ (WithLp.toLp 2 (fun k : Fin d ↦ x (n, k)) : EuclideanSpace ℝ (Fin d))) := by
        refine measurable_pi_iff.2 fun n ↦ ?_
        exact eLp.measurable.comp (measurable_pi_iff.2 fun k ↦ measurable_pi_apply (n, k))
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hcoord_ae_fun]
      rw [hmap_coord]
      exact infinitePi_gaussianReal_map_vec d
    have hlaw (n : ℕ) : HasLaw (ζ n) (stdGaussian (EuclideanSpace ℝ (Fin d))) P := by
      refine ⟨hzeta_ae n, ?_⟩
      have h1 : (P.map (fun ω (n : ℕ) ↦ ζ n ω)).map
          (fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦ x n) =
          stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        rw [hmap_vec, Measure.infinitePi_map_eval]
      have hcomp : (fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦ x n) ∘
          (fun ω (m : ℕ) ↦ ζ m ω) = ζ n := by
        funext ω
        rfl
      have hmeas : Measurable (fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦ x n) :=
        measurable_pi_apply n
      rw [AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hvec_ae, hcomp] at h1
      exact h1
    have hindep : iIndepFun ζ P := by
      rw [@iIndepFun_iff_map_fun_eq_infinitePi_map₀' _ _ _ _ _ _ _ hprobP _ hzeta_ae]
      rw [hmap_vec]
      congr 1
      funext n
      exact (hlaw n).map_eq.symm
    exact ⟨hindep, hlaw⟩
  · rintro ⟨hindep, hlaw⟩
    have hprobP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
    have hcoord_law (n : ℕ) (k : Fin d) : HasLaw (fun ω ↦ ζ n ω k) (gaussianReal 0 1) P := by
      have hproj : HasLaw (fun x : EuclideanSpace ℝ (Fin d) ↦ x k)
          ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ x k))
          (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        hasLaw_map (aemeasurable_stdGaussian_coord k)
      have hcomp := hproj.comp (hlaw n)
      rwa [stdGaussian_map_coord k] at hcomp
    have hzeta_ae (n : ℕ) : AEMeasurable (ζ n) P := (hlaw n).aemeasurable
    have hvec_ae : AEMeasurable (fun ω (n : ℕ) ↦ ζ n ω) P :=
      aemeasurable_pi_iff.2 hzeta_ae
    have hindep_coord : iIndepFun (fun (p : ℕ × Fin d) ω ↦ ζ p.1 ω p.2) P := by
      have hcoord_ae (p : ℕ × Fin d) : AEMeasurable (fun ω ↦ ζ p.1 ω p.2) P :=
        (hcoord_law p.1 p.2).aemeasurable
      rw [@iIndepFun_iff_map_fun_eq_infinitePi_map₀' _ _ _ _ _ _ _ hprobP _ hcoord_ae]
      have hmap_vec : P.map (fun ω (n : ℕ) ↦ ζ n ω) =
          Measure.infinitePi (fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
        rw [hindep.map_fun_eq_infinitePi_map₀' hzeta_ae]
        congr 1
        funext n
        exact (hlaw n).map_eq
      let eLp : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
      have hcomp : (fun ω (p : ℕ × Fin d) ↦ ζ p.1 ω p.2) =
          (fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦ fun p : ℕ × Fin d ↦ x p.1 p.2) ∘
          (fun ω (n : ℕ) ↦ ζ n ω) := by
        funext ω p
        rfl
      have hmeas : Measurable (fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦
          fun p : ℕ × Fin d ↦ x p.1 p.2) := by
        refine measurable_pi_iff.2 fun p ↦ ?_
        exact ((show Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x p.2 by fun_prop).comp
          (measurable_pi_apply p.1))
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hvec_ae]
      rw [hmap_vec, infinitePi_stdGaussian_map_coord (d := d)]
      congr 1
      funext p
      exact (hcoord_law p.1 p.2).map_eq.symm
    exact ⟨hcoord_law, hindep_coord⟩

/-- Check of `IsBrownianVecOnUnitInterval`: the paths are almost surely continuous, and the law is
that of the restriction to `[0, 1]` of a Brownian motion on `ℝ≥0`. -/
theorem isBrownianVecOnUnitInterval_iff_identDistrib {ι : Type*} [Finite ι]
    {W : ℝ≥0 → Ω' → EuclideanSpace ℝ ι} (hW : IsBrownianVec W P')
    {B : I → Ω → EuclideanSpace ℝ ι} :
    IsBrownianVecOnUnitInterval B P ↔ (∀ᵐ ω ∂P, Continuous (B · ω)) ∧
      IdentDistrib (fun ω t ↦ B t ω) (fun ω (t : I) ↦ W (unitInterval.toNNReal t) ω) P P' := by
  classical
  let Y : I → Ω' → EuclideanSpace ℝ ι := fun t ω ↦ W (unitInterval.toNNReal t) ω
  let XB : ι → Ω → (I → ℝ) := fun i ω t ↦ B t ω i
  let XW : ι → Ω' → (I → ℝ) := fun i ω t ↦ W (unitInterval.toNNReal t) ω i
  have hW_indep_I : iIndepFun XW P' := by
    have hg : ∀ i : ι, Measurable (fun f : ℝ≥0 → ℝ ↦ fun t : I ↦ f (unitInterval.toNNReal t)) := by
      intro i
      exact measurable_pi_iff.2 fun t ↦ measurable_pi_apply (unitInterval.toNNReal t)
    have hcomp := hW.iIndepFun.comp
      (fun _ : ι ↦ fun f : ℝ≥0 → ℝ ↦ fun t : I ↦ f (unitInterval.toNNReal t)) hg
    simpa [Function.comp_def, XW] using hcomp
  constructor
  · intro hB
    have hreal := fun i ↦ ((isBrownianRealOnUnitInterval_iff_identDistrib (hW.isBrownianReal i)).1
      (hB.isBrownianReal i))
    have hcoor_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t : I ↦ B t ω i) := fun i ↦ (hreal i).1
    have hcoor_id : ∀ i, IdentDistrib (XB i) (XW i) P P' := fun i ↦ (hreal i).2
    have hB_cont : ∀ᵐ ω ∂P, Continuous (fun t : I ↦ B t ω) := by
      filter_upwards [ae_all_iff.2 hcoor_cont] with ω hω
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hω)
    have hB_path_ae : AEMeasurable (fun ω (t : I) ↦ B t ω) P :=
      aemeasurable_vector_path_of_coord fun i ↦ (hcoor_id i).aemeasurable_fst
    have hW_path_ae : AEMeasurable (fun ω (t : I) ↦ Y t ω) P' :=
      aemeasurable_vector_path_of_coord fun i ↦ (hcoor_id i).aemeasurable_snd
    have hB_coor_ae : ∀ i, AEMeasurable (XB i) P := fun i ↦ (hcoor_id i).aemeasurable_fst
    have hW_coor_ae : ∀ i, AEMeasurable (XW i) P' := fun i ↦ (hcoor_id i).aemeasurable_snd
    have hmapB : P.map (fun ω (i : ι) ↦ XB i ω) =
        Measure.infinitePi (fun i ↦ P.map (XB i)) :=
      hB.iIndepFun.map_fun_eq_infinitePi_map₀' hB_coor_ae
    have hmapW : P'.map (fun ω (i : ι) ↦ XW i ω) =
        Measure.infinitePi (fun i ↦ P'.map (XW i)) :=
      hW_indep_I.map_fun_eq_infinitePi_map₀' hW_coor_ae
    have hcoord_law : P.map (fun ω (i : ι) ↦ XB i ω) = P'.map (fun ω (i : ι) ↦ XW i ω) := by
      rw [hmapB, hmapW]
      congr 1
      funext i
      exact (hcoor_id i).map_eq
    have hcoordB_ae : AEMeasurable (fun ω (i : ι) ↦ XB i ω) P :=
      aemeasurable_pi_iff.2 hB_coor_ae
    have hcoordW_ae : AEMeasurable (fun ω (i : ι) ↦ XW i ω) P' :=
      aemeasurable_pi_iff.2 hW_coor_ae
    have hcompB : (P.map (fun ω (i : ι) ↦ XB i ω)).map (coordPathEquiv ι) =
        P.map (fun ω (t : I) ↦ B t ω) := by
      rw [AEMeasurable.map_map_of_aemeasurable (coordPathEquiv ι).measurable.aemeasurable hcoordB_ae]
      rfl
    have hcompW : (P'.map (fun ω (i : ι) ↦ XW i ω)).map (coordPathEquiv ι) =
        P'.map (fun ω (t : I) ↦ Y t ω) := by
      rw [AEMeasurable.map_map_of_aemeasurable (coordPathEquiv ι).measurable.aemeasurable hcoordW_ae]
      rfl
    have hmap_vec_eq : P.map (fun ω (t : I) ↦ B t ω) =
        P'.map (fun ω (t : I) ↦ W (unitInterval.toNNReal t) ω) := by
      rw [← hcompB, ← hcompW, hcoord_law]
    exact ⟨hB_cont, ⟨hB_path_ae, hW_path_ae, hmap_vec_eq⟩⟩
  · rintro ⟨hB_cont, hident⟩
    have hidentY : IdentDistrib (fun ω (t : I) ↦ B t ω) (fun ω (t : I) ↦ Y t ω) P P' := by
      simpa [Y] using hident
    have hprobP' : IsProbabilityMeasure P' := hW.iIndepFun.isProbabilityMeasure
    have hprobMapP' : IsProbabilityMeasure (P'.map (fun ω (t : I) ↦ Y t ω)) :=
      (Measure.isProbabilityMeasure_map_iff hidentY.aemeasurable_snd).2 hprobP'
    have hprobMapP : IsProbabilityMeasure (P.map (fun ω (t : I) ↦ B t ω)) := by
      rw [hidentY.map_eq]
      exact hprobMapP'
    have hprobP : IsProbabilityMeasure P :=
      Measure.isProbabilityMeasure_of_map hidentY.aemeasurable_fst
    have hcoor_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t : I ↦ B t ω i) := by
      intro i
      filter_upwards [hB_cont] with ω hω
      exact (show Continuous fun x : EuclideanSpace ℝ ι ↦ x i by fun_prop).comp hω
    have hcoor_id : ∀ i, IdentDistrib (XB i) (XW i) P P' := by
      intro i
      have hmap_i : Measurable (fun x : I → EuclideanSpace ℝ ι ↦ fun t : I ↦ x t i) := by
        refine measurable_pi_iff.2 fun t ↦ ?_
        exact (show Measurable fun y : EuclideanSpace ℝ ι ↦ y i by fun_prop).comp
          (measurable_pi_apply t)
      have hcomp := hidentY.comp hmap_i
      simpa [XB, XW, Y, Function.comp_def] using hcomp
    have hBrownian : ∀ i, IsBrownianRealOnUnitInterval (fun t ω ↦ B t ω i) P := by
      intro i
      exact (isBrownianRealOnUnitInterval_iff_identDistrib (hW.isBrownianReal i)).2
        ⟨hcoor_cont i, hcoor_id i⟩
    have hXB_ae : ∀ i, AEMeasurable (XB i) P := fun i ↦ (hcoor_id i).aemeasurable_fst
    have hXW_ae : ∀ i, AEMeasurable (XW i) P' := fun i ↦ (hcoor_id i).aemeasurable_snd
    have hsymmB : (P.map (fun ω (t : I) ↦ B t ω)).map (coordPathEquiv ι).symm =
        P.map (fun ω (i : ι) ↦ XB i ω) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (coordPathEquiv ι).symm.measurable.aemeasurable hidentY.aemeasurable_fst]
      rfl
    have hsymmW : (P'.map (fun ω (t : I) ↦ Y t ω)).map (coordPathEquiv ι).symm =
        P'.map (fun ω (i : ι) ↦ XW i ω) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (coordPathEquiv ι).symm.measurable.aemeasurable hidentY.aemeasurable_snd]
      rfl
    have hcoord_law : P.map (fun ω (i : ι) ↦ XB i ω) = P'.map (fun ω (i : ι) ↦ XW i ω) := by
      rw [← hsymmB, ← hsymmW, hidentY.map_eq]
    have hmapW : P'.map (fun ω (i : ι) ↦ XW i ω) =
        Measure.infinitePi (fun i ↦ P'.map (XW i)) :=
      hW_indep_I.map_fun_eq_infinitePi_map₀' hXW_ae
    have hmapB : P.map (fun ω (i : ι) ↦ XB i ω) =
        Measure.infinitePi (fun i ↦ P.map (XB i)) := by
      calc
        P.map (fun ω (i : ι) ↦ XB i ω) = P'.map (fun ω (i : ι) ↦ XW i ω) := hcoord_law
        _ = Measure.infinitePi (fun i ↦ P'.map (XW i)) := hmapW
        _ = Measure.infinitePi (fun i ↦ P.map (XB i)) := by
              congr 1
              funext i
              exact (hcoor_id i).map_eq.symm
    have h_indep_B : iIndepFun XB P := by
      rw [@iIndepFun_iff_map_fun_eq_infinitePi_map₀' _ _ _ _ _ _ _ hprobP _ hXB_ae]
      exact hmapB
    exact ⟨hBrownian, h_indep_B⟩

end DriverChecks

end Kallenberg.Internal.Exchangeability
