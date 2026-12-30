/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.Internal.StochasticGeometry.MeasurableProblem
public import Kallenberg.Internal.StochasticGeometry.MarkovTransfer
public import Kallenberg.Internal.StochasticGeometry.LawReduction
-- `import all` for the private `avoid`, `coe_pointDec`, `measurable_pointDec`, `pointDec`, `pointDec_coe`, `problem`
import all Kallenberg.Internal.StochasticGeometry.MeasurableProblem
-- `import all` for the private `adapted_of_ae_eq`, `eq_of_map_coe_eq`, `measurable_coe_path`
import all Kallenberg.Internal.StochasticGeometry.MarkovTransfer
-- `import all` for the private `isStronglyProgressive_ite_mem`
import all Kallenberg.Internal.StochasticGeometry.LawReduction

/-! # Auxiliary results: Well-posed global problems

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RateProblemLaws`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

universe u w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

open StoppedTests

/-! ### Coercions and decoders between `S` and `OnePoint S` -/

section Coercions

variable {S : Type*} [TopologicalSpace S]

/-- The coercion of continuous paths to all functions. -/
private abbrev coePath (Z : Type*) [TopologicalSpace Z] : C(ℝ≥0, Z) → (ℝ≥0 → Z) :=
  fun p t ↦ p t

/-- The pointwise coercion of functions to `OnePoint`. -/
private abbrev coeFun (S : Type*) : (ℝ≥0 → S) → (ℝ≥0 → OnePoint S) :=
  fun y t ↦ (y t : OnePoint S)

private lemma measurable_coeFun (S : Type*) [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] : Measurable (coeFun S) := by
  rw [measurable_pi_iff]
  intro t
  exact OnePoint.continuous_coe.measurable.comp (measurable_pi_apply t)

/-- The pointwise decoder of `OnePoint`, on all functions. -/
private noncomputable def decodeFun (x₀ : S) (f : ℝ≥0 → OnePoint S) : ℝ≥0 → S :=
  fun t ↦ pointDec x₀ (f t)

private lemma measurable_decodeFun [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)]
    [BorelSpace (OnePoint S)] (x₀ : S) : Measurable (decodeFun x₀) := by
  rw [measurable_pi_iff]
  intro t
  exact (measurable_pointDec x₀).comp (measurable_pi_apply t)

/-- The pointwise decoder of `OnePoint`, on continuous paths. -/
private noncomputable def decodePath (x₀ : S) (p : C(ℝ≥0, OnePoint S)) : ℝ≥0 → S :=
  decodeFun x₀ (coePath (OnePoint S) p)

private lemma measurable_decodePath [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)]
    [BorelSpace (OnePoint S)] (x₀ : S) : Measurable (decodePath x₀) :=
  (measurable_decodeFun x₀).comp (measurable_coe_path (Z := OnePoint S))

omit [TopologicalSpace S] in
private lemma decodeFun_coeFun (x₀ : S) (y : ℝ≥0 → S) :
    decodeFun x₀ (coeFun S y) = y := by
  funext t
  exact pointDec_coe x₀ (y t)

private lemma coeFun_decodePath_of_neq_infty (x₀ : S) (p : C(ℝ≥0, OnePoint S))
    (hp : ∀ t, p t ≠ OnePoint.infty) :
    coeFun S (decodePath x₀ p) = coePath (OnePoint S) p := by
  funext t
  exact coe_pointDec x₀ (hp t)

end Coercions

/-! ### Elementary measure helpers -/

section Helpers

variable {S : Type*} [TopologicalSpace S] [T1Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [T1Space S] in
/-- A measure on the solution space of a countable problem is carried by its admissible paths. -/
private lemma ae_ok_of_law {D : Spec (OnePoint S)} {Q : Measure C(ℝ≥0, OnePoint S)} (hQ : IsLaw D Q) :
    ∀ᵐ p ∂Q, IsOK D p :=
  Kallenberg.Internal.BrownianCalculus.ae_completion_iff.1 hQ.2.2.1

/-- If the zeroth evaluation has law a Dirac mass, the path starts there almost surely. -/
private lemma ae_eval_zero_eq_of_map {Q : Measure C(ℝ≥0, OnePoint S)} {z : OnePoint S}
    (h : Q.map (fun p : C(ℝ≥0, OnePoint S) ↦ p 0) = Measure.dirac z) :
    ∀ᵐ p ∂Q, p 0 = z := by
  have h1 : ∀ᵐ y ∂Measure.map (fun p : C(ℝ≥0, OnePoint S) ↦ p 0) Q, y = z := by
    rw [h]
    exact (ae_dirac_iff (measurableSet_singleton z)).2 rfl
  exact ae_of_ae_map (ContinuousMap.measurable_eval 0).aemeasurable h1

/-- A probability measure almost everywhere equal to a point is the Dirac mass at that point. -/
private lemma eq_dirac_of_ae_eq_singleton {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {a : α} (h : ∀ᵐ x ∂μ, x = a) :
    μ = Measure.dirac a := by
  calc
    μ = μ.map id := Measure.map_id.symm
    _ = μ.map (fun _ ↦ a) := Measure.map_congr h
    _ = μ Set.univ • Measure.dirac a := Measure.map_const μ a
    _ = Measure.dirac a := by simp

omit [T1Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- A Feller path that starts at `∞` is constantly `∞`. -/
private lemma const_infty_of_mem_good {p : C(ℝ≥0, OnePoint S)} (hf : IsFellerPath p)
    (h0 : p 0 = OnePoint.infty) :
    p = ContinuousMap.const ℝ≥0 OnePoint.infty := by
  ext t
  exact hf.absorbing 0 (Or.inl h0) t zero_le

end Helpers

/-! ### Unique laws from every starting point -/

section DiracLaws

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [FiniteDimensional ℝ E] [T2Space S] [SecondCountableTopology S] in
/-- The law of the decoded solution from a measure on continuous paths that avoids `∞`. -/
private lemma isRateProblemLaw_map_decodePath (D : HessianConnection I S) {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {d : Spec (OnePoint S)}
    (hdgood : ∀ p ∈ d.good, IsFellerPath p ∧ (p 0 ≠ OnePoint.infty → ∀ t, p t ≠ OnePoint.infty) ∧
      ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, OnePoint S)) ∈ d.good)
    (hdlift : ∀ Q : Measure (ℝ≥0 → S), IsRateProblemLaw D a c Q ↔
      ∃ R : Measure C(ℝ≥0, OnePoint S), IsLaw d R ∧ (∀ᵐ p ∂R, p 0 ≠ OnePoint.infty) ∧
        R.map (fun p t ↦ p t) = Q.map (fun y t ↦ (y t : OnePoint S)) ∧ IsProbabilityMeasure Q)
    {R : Measure C(ℝ≥0, OnePoint S)} (hR : IsLaw d R) (hRavoid : ∀ᵐ p ∂R, p 0 ≠ OnePoint.infty)
    (x₀ : S) : IsRateProblemLaw D a c (R.map (decodePath x₀)) := by
  have hRall : ∀ᵐ p ∂R, ∀ t, p t ≠ OnePoint.infty := by
    filter_upwards [ae_ok_of_law hR, hRavoid] with p hp hp0
    exact (hdgood p hp.1).2.1 hp0
  have hprob : IsProbabilityMeasure (R.map (decodePath x₀)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_decodePath x₀).aemeasurable).2 hR.1
  refine (hdlift _).2 ⟨R, hR, hRavoid, ?_, hprob⟩
  rw [Measure.map_map (measurable_coeFun S) (measurable_decodePath x₀)]
  exact Measure.map_congr (hRall.mono fun p hp ↦ (coeFun_decodePath_of_neq_infty x₀ p hp).symm)

/-- The local martingale problem on `S ∪ {∞}` has a unique solution from every starting point. -/
private lemma exists_unique_law_of_dirac (D : HessianConnection I S) {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (h : ∀ x, IsRateProblemWellPosed D a c (Measure.dirac x))
    {d : Spec (OnePoint S)}
    (hdgood : ∀ p ∈ d.good, IsFellerPath p ∧ (p 0 ≠ OnePoint.infty → ∀ t, p t ≠ OnePoint.infty) ∧
      ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, OnePoint S)) ∈ d.good)
    (hdinfty : IsLaw d (Measure.dirac (ContinuousMap.const ℝ≥0 OnePoint.infty)))
    (hdlift : ∀ Q : Measure (ℝ≥0 → S), IsRateProblemLaw D a c Q ↔
      ∃ R : Measure C(ℝ≥0, OnePoint S), IsLaw d R ∧ (∀ᵐ p ∂R, p 0 ≠ OnePoint.infty) ∧
        R.map (fun p t ↦ p t) = Q.map (fun y t ↦ (y t : OnePoint S)) ∧ IsProbabilityMeasure Q) :
    ∀ z : OnePoint S, ∃! Q : Measure C(ℝ≥0, OnePoint S),
      IsLaw d Q ∧ Q.map (fun p ↦ p 0) = Measure.dirac z := by
  let _ : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  let _ : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  intro z
  by_cases hz : z = OnePoint.infty
  · subst hz
    refine ⟨Measure.dirac (ContinuousMap.const ℝ≥0 OnePoint.infty), ⟨hdinfty, ?_⟩, ?_⟩
    · rw [Measure.map_dirac]
      rfl
    · intro Q hQ
      have hQprob : IsProbabilityMeasure Q := hQ.1.1
      have hQgood : ∀ᵐ p ∂Q, p ∈ d.good := (ae_ok_of_law hQ.1).mono fun p hp ↦ hp.1
      have hQ0 : ∀ᵐ p ∂Q, p 0 = OnePoint.infty := ae_eval_zero_eq_of_map hQ.2
      have hQconst : ∀ᵐ p ∂Q, p = ContinuousMap.const ℝ≥0 OnePoint.infty := by
        filter_upwards [hQgood, hQ0] with p hp hp0
        exact const_infty_of_mem_good (hdgood p hp).1 hp0
      exact eq_dirac_of_ae_eq_singleton hQconst
  · obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hz
    obtain ⟨Qz, hQz, hQzuniq⟩ := h x
    obtain ⟨Rz, hRzlaw, hRzavoid, hRzmap, -⟩ := (hdlift Qz).1 hQz.1
    have hRz0 : Rz.map (fun p : C(ℝ≥0, OnePoint S) ↦ p 0) = Measure.dirac (x : OnePoint S) := by
      calc
        Rz.map (fun p : C(ℝ≥0, OnePoint S) ↦ p 0)
            = (Rz.map (fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t)).map (fun y : ℝ≥0 → OnePoint S ↦ y 0) := by
                rw [Measure.map_map (measurable_pi_apply 0) (measurable_coe_path (Z := OnePoint S))]
                rfl
        _ = (Qz.map (fun (y : ℝ≥0 → S) (t : ℝ≥0) ↦ (y t : OnePoint S))).map (fun y : ℝ≥0 → OnePoint S ↦ y 0) := by rw [hRzmap]
        _ = Qz.map ((fun y : ℝ≥0 → OnePoint S ↦ y 0) ∘ (fun (y : ℝ≥0 → S) (t : ℝ≥0) ↦ (y t : OnePoint S))) := by
              rw [Measure.map_map (measurable_pi_apply 0) (measurable_coeFun S)]
        _ = Qz.map ((fun x : S ↦ (x : OnePoint S)) ∘ (fun y : ℝ≥0 → S ↦ y 0)) := rfl
        _ = (Qz.map (fun y : ℝ≥0 → S ↦ y 0)).map (fun x : S ↦ (x : OnePoint S)) := by
              have hm : Measurable (fun y : ℝ≥0 → S ↦ y 0) := measurable_pi_apply 0
              have hc : Measurable (fun x : S ↦ (x : OnePoint S)) := OnePoint.continuous_coe.measurable
              exact (Measure.map_map hc hm).symm
        _ = (Measure.dirac x).map (fun x : S ↦ (x : OnePoint S)) := by rw [hQz.2]
        _ = Measure.dirac (x : OnePoint S) := Measure.map_dirac x
    refine ⟨Rz, ⟨hRzlaw, hRz0⟩, ?_⟩
    intro Q hQ
    obtain ⟨hQlaw, hQ0⟩ := hQ
    have hQprob : IsProbabilityMeasure Q := hQlaw.1
    have hQavoid : ∀ᵐ p ∂Q, p 0 ≠ OnePoint.infty := by
      filter_upwards [ae_eval_zero_eq_of_map hQ0] with p hp
      rw [hp]
      exact OnePoint.coe_ne_infty x
    have hQall : ∀ᵐ p ∂Q, ∀ t, p t ≠ OnePoint.infty := by
      filter_upwards [ae_ok_of_law hQlaw, hQavoid] with p hp hp0
      exact (hdgood p hp.1).2.1 hp0
    let Q' : Measure (ℝ≥0 → S) := Q.map (decodePath x)
    have hQ'law : IsRateProblemLaw D a c Q' := by
      have hprob : IsProbabilityMeasure Q' :=
        (Measure.isProbabilityMeasure_map_iff (measurable_decodePath x).aemeasurable).2 hQlaw.1
      refine (hdlift Q').2 ⟨Q, hQlaw, hQavoid, ?_, hprob⟩
      rw [Measure.map_map (measurable_coeFun S) (measurable_decodePath x)]
      exact Measure.map_congr (hQall.mono fun p hp ↦ (coeFun_decodePath_of_neq_infty x p hp).symm)
    have hQ'0 : Q'.map (fun y : ℝ≥0 → S ↦ y 0) = Measure.dirac x := by
      have h1 : Q'.map (fun y : ℝ≥0 → S ↦ y 0) = Q.map (fun p : C(ℝ≥0, OnePoint S) ↦ pointDec x (p 0)) := by
        rw [Measure.map_map (measurable_pi_apply 0) (measurable_decodePath x)]
        rfl
      have h2 : (fun p : C(ℝ≥0, OnePoint S) ↦ pointDec x (p 0)) =ᵐ[Q] (fun _ ↦ x) := by
        filter_upwards [ae_eval_zero_eq_of_map hQ0] with p hp
        rw [hp]
        exact pointDec_coe x x
      rw [h1, Measure.map_congr h2, Measure.map_const, measure_univ, one_smul]
    have hQ'eq : Q' = Qz := hQzuniq Q' ⟨hQ'law, hQ'0⟩
    have hQmap1 : Q.map (fun p : C(ℝ≥0, OnePoint S) ↦ (fun t : ℝ≥0 ↦ p t)) =
        Q'.map (fun y : ℝ≥0 → S ↦ (fun t : ℝ≥0 ↦ (y t : OnePoint S))) := by
      rw [Measure.map_map (measurable_coeFun S) (measurable_decodePath x)]
      exact Measure.map_congr (hQall.mono fun p hp ↦ (coeFun_decodePath_of_neq_infty x p hp).symm)
    have hQmap2 : Q'.map (fun y : ℝ≥0 → S ↦ (fun t : ℝ≥0 ↦ (y t : OnePoint S))) =
        Rz.map (fun p : C(ℝ≥0, OnePoint S) ↦ (fun t : ℝ≥0 ↦ p t)) := by
      rw [hQ'eq, ← hRzmap]
    exact eq_of_map_coe_eq (hQmap1.trans hQmap2)

end DiracLaws

/-- The set of functions that avoid `∞` at all nonnegative rational times is measurable. -/
private lemma measurableSet_forall_rat_ne_infty {S : Type*}
    [MeasurableSpace (OnePoint S)] [MeasurableSingletonClass (OnePoint S)] :
    MeasurableSet {f : ℝ≥0 → OnePoint S | ∀ q : ℚ≥0, f (q : ℝ≥0) ≠ OnePoint.infty} := by
  have h : {f : ℝ≥0 → OnePoint S | ∀ q : ℚ≥0, f (q : ℝ≥0) ≠ OnePoint.infty} =
      ⋂ q : ℚ≥0, (fun f : ℝ≥0 → OnePoint S ↦ f (q : ℝ≥0)) ⁻¹' {OnePoint.infty}ᶜ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff]
  rw [h]
  exact MeasurableSet.iInter fun q ↦
    (measurable_pi_apply (q : ℝ≥0)) (measurableSet_singleton OnePoint.infty).compl

/-- A Feller path that avoids `∞` at all nonnegative rational times avoids `∞` everywhere. -/
private lemma fellerPath_forall_ne_infty_of_rat {S : Type*} [TopologicalSpace S]
    {x : ℝ≥0 → OnePoint S} (hx : IsFellerPath x)
    (h : ∀ q : ℚ≥0, x (q : ℝ≥0) ≠ OnePoint.infty) :
    ∀ t : ℝ≥0, x t ≠ OnePoint.infty := by
  intro t ht
  have hle : ∀ u : ℝ≥0, t ≤ u → x u = OnePoint.infty := hx.absorbing t (Or.inl ht)
  obtain ⟨q, hq0, htq, -⟩ := (NNReal.lt_iff_exists_rat_btwn t (t + 1)).1 (lt_add_one t)
  lift q to ℚ≥0 using hq0
  have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    have hc : ((q : ℚ) : ℝ) = ((q : ℝ≥0) : ℝ) := Rat.cast_nnratCast q
    rw [hc, Real.toNNReal_coe]
  rw [hq] at htq
  exact h q (hle (q : ℝ≥0) (le_of_lt htq))

/-! ### Properties of the kernels -/

section KernelProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] in
/-- The mixture description of the kernel on the path space, seen on the space of all functions,
agrees with the kernel on `FellerPath`. -/
private lemma map_kernel_eq_map_subtype {d : Spec (OnePoint S)} {κ : Kernel (OnePoint S) (FellerPath S)}
    {k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S)}
    (hκlaw : ∀ μ : Measure (OnePoint S), IsProbabilityMeasure μ → ∀ Q : Measure C(ℝ≥0, OnePoint S),
      (IsLaw d Q ∧ Q.map (fun p ↦ p 0) = μ) ↔
        IsProbabilityMeasure Q ∧ Q.map (fun p t ↦ p t) = (μ.bind κ).map Subtype.val)
    (hklaw : ∀ z, IsLaw d (k z) ∧ (k z).map (fun p ↦ p 0) = Measure.dirac z) :
    ∀ z : OnePoint S, (k z).map (fun p t ↦ p t) = (κ z).map Subtype.val := by
  intro z
  have hdirac : (Measure.dirac z).bind κ = κ z := by
    exact Measure.dirac_bind κ.measurable z
  have h := (hκlaw (Measure.dirac z) inferInstance (k z)).1 (hklaw z)
  simpa [hdirac] using h.2

omit [FiniteDimensional ℝ E] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] in
/-- For a finite starting point, the law of the diffusion never hits `∞`. -/
private lemma kernel_avoids_infty {d : Spec (OnePoint S)} {κ : Kernel (OnePoint S) (FellerPath S)}
    {k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S)}
    (hdgood : ∀ p ∈ d.good, IsFellerPath p ∧ (p 0 ≠ OnePoint.infty → ∀ t, p t ≠ OnePoint.infty) ∧
      ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, OnePoint S)) ∈ d.good)
    (hklaw : ∀ z, IsLaw d (k z) ∧ (k z).map (fun p ↦ p 0) = Measure.dirac z)
    (hkmix : ∀ z, (k z).map (fun p t ↦ p t) = (κ z).map Subtype.val)
    (x : S) :
    ∀ᵐ y ∂κ x, ∀ t, y.1 t ≠ OnePoint.infty := by
  have hkx_all : ∀ᵐ p : C(ℝ≥0, OnePoint S) ∂k x, ∀ t : ℝ≥0, p t ≠ OnePoint.infty := by
    filter_upwards [ae_ok_of_law (hklaw x).1, ae_eval_zero_eq_of_map (hklaw x).2] with p hp hp0
    exact (hdgood p hp.1).2.1 (by rw [hp0]; exact OnePoint.coe_ne_infty x)
  have hkx_rat : ∀ᵐ p : C(ℝ≥0, OnePoint S) ∂k x, ∀ q : ℚ≥0, p (q : ℝ≥0) ≠ OnePoint.infty :=
    hkx_all.mono fun p hp q ↦ hp (q : ℝ≥0)
  have hval_rat : ∀ᵐ f : ℝ≥0 → OnePoint S ∂(k x).map (fun p t ↦ p t),
      ∀ q : ℚ≥0, f (q : ℝ≥0) ≠ OnePoint.infty :=
    (ae_map_iff (measurable_coe_path (Z := OnePoint S)).aemeasurable measurableSet_forall_rat_ne_infty).2 hkx_rat
  have hκ_rat : ∀ᵐ f : ℝ≥0 → OnePoint S ∂(κ x).map Subtype.val,
      ∀ q : ℚ≥0, f (q : ℝ≥0) ≠ OnePoint.infty := by
    rw [← hkmix x]
    exact hval_rat
  have hκ_rat' : ∀ᵐ y ∂κ x, ∀ q : ℚ≥0, y.1 (q : ℝ≥0) ≠ OnePoint.infty :=
    ae_of_ae_map measurable_subtype_coe.aemeasurable hκ_rat
  filter_upwards [hκ_rat'] with y hy
  exact fellerPath_forall_ne_infty_of_rat y.2 hy

omit [FiniteDimensional ℝ E] [SecondCountableTopology S] in
/-- The local martingale problem is well-posed from every probability initial law on `S`. -/
private lemma isRateProblemWellPosed_of_probability (D : HessianConnection I S) {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {d : Spec (OnePoint S)}
    (hdgood : ∀ p ∈ d.good, IsFellerPath p ∧ (p 0 ≠ OnePoint.infty → ∀ t, p t ≠ OnePoint.infty) ∧
      ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, OnePoint S)) ∈ d.good)
    (hdlift : ∀ Q : Measure (ℝ≥0 → S), IsRateProblemLaw D a c Q ↔
      ∃ R : Measure C(ℝ≥0, OnePoint S), IsLaw d R ∧ (∀ᵐ p ∂R, p 0 ≠ OnePoint.infty) ∧
        R.map (fun p t ↦ p t) = Q.map (fun y t ↦ (y t : OnePoint S)) ∧ IsProbabilityMeasure Q)
    {k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S)}
    (hk_mix : ∀ μ : Measure (OnePoint S), IsProbabilityMeasure μ → ∀ Q : Measure C(ℝ≥0, OnePoint S),
      (IsLaw d Q ∧ Q.map (fun p ↦ p 0) = μ) ↔ Q = μ.bind k)
    (x₀ : S) (μ : Measure S) (hμ : IsProbabilityMeasure μ) :
    IsRateProblemWellPosed D a c μ := by
  let μ' : Measure (OnePoint S) := μ.map (fun x : S ↦ (x : OnePoint S))
  have hμ' : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff (OnePoint.continuous_coe.measurable).aemeasurable).2 hμ
  let Q₀ : Measure C(ℝ≥0, OnePoint S) := μ'.bind k
  have hQ₀_law : IsLaw d Q₀ := ((hk_mix μ' hμ' Q₀).2 rfl).1
  have hQ₀_0 : Q₀.map (fun p ↦ p 0) = μ' := ((hk_mix μ' hμ' Q₀).2 rfl).2
  have hμ'_infty : μ' {OnePoint.infty} = 0 := by
    rw [Measure.map_apply OnePoint.continuous_coe.measurable (measurableSet_singleton _)]
    have hempty : (fun x : S ↦ (x : OnePoint S)) ⁻¹' {OnePoint.infty} = ∅ := by
      ext x
      simp
    rw [hempty, measure_empty]
  have hμ'_ne : ∀ᵐ z ∂μ', z ≠ OnePoint.infty := by
    rw [ae_iff]
    simpa using hμ'_infty
  have hQ₀_avoid : ∀ᵐ p ∂Q₀, p 0 ≠ OnePoint.infty := by
    have h1 : ∀ᵐ y ∂Q₀.map (fun p : C(ℝ≥0, OnePoint S) ↦ p 0), y ≠ OnePoint.infty := by
      rw [hQ₀_0]
      exact hμ'_ne
    exact ae_of_ae_map (ContinuousMap.measurable_eval 0).aemeasurable h1
  have hQ₀_all : ∀ᵐ p ∂Q₀, ∀ t, p t ≠ OnePoint.infty := by
    filter_upwards [ae_ok_of_law hQ₀_law, hQ₀_avoid] with p hp hp0
    exact (hdgood p hp.1).2.1 hp0
  let Q : Measure (ℝ≥0 → S) := Q₀.map (decodePath x₀)
  have hQ_law : IsRateProblemLaw D a c Q :=
    isRateProblemLaw_map_decodePath D hdgood hdlift hQ₀_law hQ₀_avoid x₀
  have hQ_0 : Q.map (fun y : ℝ≥0 → S ↦ y 0) = μ := by
    have h1 : Q.map (fun y : ℝ≥0 → S ↦ y 0) =
        Q₀.map (fun p : C(ℝ≥0, OnePoint S) ↦ pointDec x₀ (p 0)) := by
      rw [Measure.map_map (measurable_pi_apply 0) (measurable_decodePath x₀)]
      rfl
    have h3 : Q₀.map (fun p : C(ℝ≥0, OnePoint S) ↦ pointDec x₀ (p 0)) =
        (Q₀.map (fun p : C(ℝ≥0, OnePoint S) ↦ p 0)).map (pointDec x₀) := by
      have hm : Measurable (pointDec x₀) := measurable_pointDec x₀
      have he : Measurable (fun p : C(ℝ≥0, OnePoint S) ↦ p 0) := ContinuousMap.measurable_eval 0
      exact (Measure.map_map hm he).symm
    have hdec : (pointDec x₀) ∘ (fun x : S ↦ (x : OnePoint S)) = id := by
      funext x
      exact pointDec_coe x₀ x
    calc
      Q.map (fun y : ℝ≥0 → S ↦ y 0)
          = Q₀.map (fun p : C(ℝ≥0, OnePoint S) ↦ pointDec x₀ (p 0)) := h1
      _ = (Q₀.map (fun p : C(ℝ≥0, OnePoint S) ↦ p 0)).map (pointDec x₀) := h3
      _ = μ'.map (pointDec x₀) := by rw [hQ₀_0]
      _ = (μ.map (fun x : S ↦ (x : OnePoint S))).map (pointDec x₀) := rfl
      _ = μ.map ((pointDec x₀) ∘ (fun x : S ↦ (x : OnePoint S))) := by
            rw [Measure.map_map (measurable_pointDec x₀) OnePoint.continuous_coe.measurable]
      _ = μ.map id := by rw [hdec]
      _ = μ := Measure.map_id
  refine ⟨Q, ⟨hQ_law, hQ_0⟩, ?_⟩
  intro Q' hQ'
  obtain ⟨hQ'law, hQ'0⟩ := hQ'
  obtain ⟨R, hRlaw, hRavoid, hRmap, hQ'prob⟩ := (hdlift Q').1 hQ'law
  have hR0 : R.map (fun p : C(ℝ≥0, OnePoint S) ↦ p 0) = μ' := by
    have h1 : R.map (fun p : C(ℝ≥0, OnePoint S) ↦ p 0) =
        (R.map (fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t)).map (fun f : ℝ≥0 → OnePoint S ↦ f 0) := by
      have hm : Measurable (fun f : ℝ≥0 → OnePoint S ↦ f 0) := measurable_pi_apply 0
      have hc : Measurable (fun (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0) ↦ p t) := measurable_coe_path (Z := OnePoint S)
      exact (Measure.map_map hm hc).symm
    have h2 : (Q'.map (fun (y : ℝ≥0 → S) (t : ℝ≥0) ↦ (y t : OnePoint S))).map (fun f : ℝ≥0 → OnePoint S ↦ f 0) =
        (Q'.map (fun y : ℝ≥0 → S ↦ y 0)).map (fun x : S ↦ (x : OnePoint S)) := by
      have hm : Measurable (fun f : ℝ≥0 → OnePoint S ↦ f 0) := measurable_pi_apply 0
      have hc : Measurable (fun (y : ℝ≥0 → S) (t : ℝ≥0) ↦ (y t : OnePoint S)) := measurable_coeFun S
      have h3 : ((fun f : ℝ≥0 → OnePoint S ↦ f 0) ∘ (fun (y : ℝ≥0 → S) (t : ℝ≥0) ↦ (y t : OnePoint S))) =
          ((fun x : S ↦ (x : OnePoint S)) ∘ (fun y : ℝ≥0 → S ↦ y 0)) := rfl
      calc
        (Q'.map (fun (y : ℝ≥0 → S) (t : ℝ≥0) ↦ (y t : OnePoint S))).map (fun f : ℝ≥0 → OnePoint S ↦ f 0)
            = Q'.map ((fun f : ℝ≥0 → OnePoint S ↦ f 0) ∘ (fun (y : ℝ≥0 → S) (t : ℝ≥0) ↦ (y t : OnePoint S))) := by
                rw [Measure.map_map hm hc]
        _ = Q'.map ((fun x : S ↦ (x : OnePoint S)) ∘ (fun y : ℝ≥0 → S ↦ y 0)) := by rw [h3]
        _ = (Q'.map (fun y : ℝ≥0 → S ↦ y 0)).map (fun x : S ↦ (x : OnePoint S)) := by
              have hm' : Measurable (fun y : ℝ≥0 → S ↦ y 0) := measurable_pi_apply 0
              have hc' : Measurable (fun x : S ↦ (x : OnePoint S)) := OnePoint.continuous_coe.measurable
              exact (Measure.map_map hc' hm').symm
    rw [h1, hRmap, h2, hQ'0]
  have hR_eq : R = Q₀ := (hk_mix μ' hμ' R).1 ⟨hRlaw, hR0⟩
  have hQ'map : Q'.map (fun y : ℝ≥0 → S ↦ (fun t : ℝ≥0 ↦ (y t : OnePoint S))) =
      Q.map (fun y : ℝ≥0 → S ↦ (fun t : ℝ≥0 ↦ (y t : OnePoint S))) := by
    have hQmap : Q.map (fun y : ℝ≥0 → S ↦ (fun t : ℝ≥0 ↦ (y t : OnePoint S))) =
        Q₀.map (fun p : C(ℝ≥0, OnePoint S) ↦ (fun t : ℝ≥0 ↦ p t)) := by
      rw [Measure.map_map (measurable_coeFun S) (measurable_decodePath x₀)]
      exact Measure.map_congr (hQ₀_all.mono fun p hp ↦ coeFun_decodePath_of_neq_infty x₀ p hp)
    rw [hQmap, ← hR_eq]
    exact hRmap.symm
  have hdec : decodeFun x₀ ∘ coeFun S = id := by
    funext y
    exact decodeFun_coeFun x₀ y
  calc
    Q' = Q'.map id := Measure.map_id.symm
    _ = Q'.map (decodeFun x₀ ∘ coeFun S) := by rw [hdec]
    _ = (Q'.map (coeFun S)).map (decodeFun x₀) := by
          rw [Measure.map_map (measurable_decodeFun x₀) (measurable_coeFun S)]
    _ = (Q.map (coeFun S)).map (decodeFun x₀) := by rw [hQ'map]
    _ = Q.map (decodeFun x₀ ∘ coeFun S) := by
          rw [Measure.map_map (measurable_decodeFun x₀) (measurable_coeFun S)]
    _ = Q.map id := by rw [hdec]
    _ = Q := Measure.map_id

end KernelProperties

/-! ### Invariance of the diffusion property under null-set modifications -/

section DiffusionCongr

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace (OnePoint S)]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The diffusion property is invariant under modification of the process on a null set when the
filtration is complete. -/
private lemma isDiffusion_congr_ae {κ : Kernel (OnePoint S) (FellerPath S)}
    (h𝓕 : 𝓕.IsCompleteFor P) {Y Z : ℝ≥0 → Ω → OnePoint S}
    (hY : IsDiffusion κ 𝓕 P Y) (hae : ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω) :
    IsDiffusion κ 𝓕 P Z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact adapted_of_ae_eq h𝓕 hY.adapted fun t ↦ hae.mono fun ω hω ↦ (hω t).symm
  · filter_upwards [hY.continuous, hae] with ω hc hω
    have hfun : (fun t ↦ Z t ω) = fun t ↦ Y t ω := funext fun t ↦ (hω t).symm
    rw [hfun]
    exact hc
  · filter_upwards [hY.isFellerPath, hae] with ω hf hω
    have hfun : (fun t ↦ Z t ω) = fun t ↦ Y t ω := funext fun t ↦ (hω t).symm
    rw [hfun]
    exact hf
  · intro τ hτ σ A hA hσ
    have hYstm := hY.hasStrongMarkovAt τ hτ σ (A := A) hA hσ
    have hind : Set.indicator {ω | shiftPath (σ ω) (fun t ↦ Z t ω) ∈ A ∧ τ ω ≠ ⊤} (fun _ : Ω ↦ (1 : ℝ)) =ᵐ[P]
        Set.indicator {ω | shiftPath (σ ω) (fun t ↦ Y t ω) ∈ A ∧ τ ω ≠ ⊤} (fun _ : Ω ↦ (1 : ℝ)) := by
      filter_upwards [hae] with ω hω
      have hpaths : shiftPath (σ ω) (fun t ↦ Z t ω) = shiftPath (σ ω) (fun t ↦ Y t ω) := by
        funext t
        change Z (t + σ ω) ω = Y (t + σ ω) ω
        exact (hω (t + σ ω)).symm
      by_cases hm : (shiftPath (σ ω) (fun t ↦ Y t ω) ∈ A ∧ τ ω ≠ ⊤)
      · have hmZ : (shiftPath (σ ω) (fun t ↦ Z t ω) ∈ A ∧ τ ω ≠ ⊤) := by
          simpa [hpaths] using hm
        simp [hm, hmZ]
      · have hmZ : ¬ (shiftPath (σ ω) (fun t ↦ Z t ω) ∈ A ∧ τ ω ≠ ⊤) := by
          simpa [hpaths] using hm
        simp [hm, hmZ]
    have hcond := MeasureTheory.condExp_congr_ae (μ := P) (m := hτ.ambientSpace) hind
    filter_upwards [hYstm, hcond, hae] with ω hYω hcondω hω
    intro hτne
    rw [hcondω, hYω hτne]
    have hval : Y (σ ω) ω = Z (σ ω) ω := hω (σ ω)
    simp [hval]

end DiffusionCongr

/-! ### Symmetry of the diffusion tensor -/

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [MeasurableSpace S] [BorelSpace S] [T2Space S]

/-- The symmetry of the tensor `c`, which is implicit in the well-posedness of the local martingale
problem from every starting point. -/
private lemma symm_of_wellPosed (D : HessianConnection I S) {a : ∀ x : S, TangentSpace I x}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (h : ∀ x, IsRateProblemWellPosed D a c (Measure.dirac x)) :
    ∀ x (b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
      (∀ u v, b' u v = b v u) → c x b' = c x b := by
  intro x b b' hb
  obtain ⟨Q, ⟨⟨Ω, m, P, 𝓕, X, hP, hrc, hcomp, hsol, hmeas, hmap⟩, hQ0⟩, -⟩ := h x
  have h0 : ∀ᵐ ω ∂P, X 0 ω = x := by
    have hmap0 : P.map (fun ω ↦ X 0 ω) = Measure.dirac x := by
      have h1 : P.map (fun ω ↦ X 0 ω) = (P.map (fun ω t ↦ X t ω)).map (fun y : ℝ≥0 → S ↦ y 0) := by
        rw [Measure.map_map (measurable_pi_apply 0) hmeas]
        rfl
      rw [h1, hmap, hQ0]
    have h2 : ∀ᵐ y ∂P.map (fun ω ↦ X 0 ω), y = x := by
      rw [hmap0]
      exact (ae_dirac_iff (measurableSet_singleton x)).2 rfl
    exact ae_of_ae_map ((measurable_pi_apply 0).comp hmeas).aemeasurable h2
  have hne : {ω | X 0 ω = x}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hzero : P {ω | ¬ X 0 ω = x} = 0 := ae_iff.1 h0
    have huniv : {ω | ¬ X 0 ω = x} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have : ω ∉ ({ω | X 0 ω = x} : Set Ω) := by rw [hne]; exact Set.notMem_empty ω
      simpa using this
    rw [huniv, measure_univ] at hzero
    exact one_ne_zero hzero
  obtain ⟨ω, hω⟩ := hne
  have hω' : X 0 ω = x := by simpa using hω
  have hsymm := hsol.symm 0 ω b b' hb
  rw [hω'] at hsymm
  exact hsymm

end Symmetry

/-! ### The main theorem -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- [kallenberg2021], Corollary 35.18 (i): let `a` and `c` be measurable fields, such that the local
martingale problem (10) with the autonomous rates `A_t = a(X_t)` and `C_t = c(X_t)` has a solution
for all times that is unique in law, from every starting point. Then it defines a diffusion in `S`:
there are laws `P_x`, on the paths that stay in `S` if `x ∈ S`, which form a diffusion, and every
solution, on any filtered probability space and with any initial law, is a diffusion with these
laws. In particular the problem is well-posed for every initial law. -/
theorem exists_isDiffusionFamily_of_isRateProblemWellPosed [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (D : HessianConnection I S) {a : ∀ x : S, TangentSpace I x} (ha : IsMeasurableVectorField I a)
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} (hc : IsMeasurableTensorField I c)
    (h : ∀ x, IsRateProblemWellPosed D a c (Measure.dirac x)) :
    ∃ κ : Kernel (OnePoint S) (FellerPath S), IsDiffusionFamily κ ∧ (∀ x : S, ∀ᵐ y ∂κ x, ∀ t, y.1 t ≠ OnePoint.infty) ∧
      (∀ μ : Measure S, IsProbabilityMeasure μ → IsRateProblemWellPosed D a c μ) ∧
        ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
          ∀ X : ℝ≥0 → Ω → S, IsRateMartingaleProblemSolution D 𝓕 P X (fun t ω ↦ a (X t ω)) (fun t ω ↦ c (X t ω)) →
            IsDiffusion κ 𝓕 P fun t ω ↦ (X t ω : OnePoint S) := by
  classical
  let _ : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  let _ : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  have hs := symm_of_wellPosed D h
  obtain ⟨d, hdgood, hdinfty, hdlift, hdruns⟩ := MeasurableProblem.lift D a c ha hc hs
  have hstable : ∀ p ∈ d.good, ∀ t : ℝ≥0,
      (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, OnePoint S)) ∈ d.good :=
    fun p hp t ↦ (hdgood p hp).2.2 t
  have habsorb : ∀ p ∈ d.good, IsFellerPath p :=
    fun p hp ↦ (hdgood p hp).1
  have h_d := exists_unique_law_of_dirac D h hdgood hdinfty hdlift
  obtain ⟨κ, hκfam, hκlaw, hκruns⟩ := MarkovTransfer.family d hstable habsorb h_d
  obtain ⟨k, hkmarkov, hklaw, hk_mix⟩ := LawSelection.select d h_d
  have hkmix := map_kernel_eq_map_subtype hκlaw hklaw
  have hκavoid : ∀ x : S, ∀ᵐ y ∂κ x, ∀ t, y.1 t ≠ OnePoint.infty :=
    fun x ↦ kernel_avoids_infty hdgood hklaw hkmix x
  have hμwell : ∀ μ : Measure S, IsProbabilityMeasure μ → IsRateProblemWellPosed D a c μ := by
    rcases isEmpty_or_nonempty S with hS | hne
    · intro μ hμ
      exfalso
      have h1 : μ Set.univ = 1 := measure_univ
      have huniv : (Set.univ : Set S) = ∅ := by
        ext x
        exact isEmptyElim x
      rw [huniv, measure_empty] at h1
      exact zero_ne_one h1
    · obtain ⟨x₀⟩ := hne
      exact fun μ hμ ↦ isRateProblemWellPosed_of_probability D hdgood hdlift hk_mix x₀ μ hμ
  refine ⟨κ, hκfam, hκavoid, hμwell, ?_⟩
  intro Ω m P hP 𝓕 hrc hcomp X hX
  let G : Set Ω := {ω | Continuous fun t ↦ X t ω}
  let Y : Ω → C(ℝ≥0, S) := fun ω ↦
    if hω : ω ∈ G then ⟨fun t ↦ X t ω, hω⟩ else ⟨fun _ ↦ X 0 ω, continuous_const⟩
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
    simpa [G] using hX.isManifoldSemimartingale.continuous
  have hG_m (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    have h0 : MeasurableSet[𝓕 t] Gᶜ := hcomp.measurableSet_of_null t Gᶜ (ae_iff.1 hG_ae)
    simpa using h0.compl
  have hY_val (t : ℝ≥0) (ω : Ω) : Y ω t = if ω ∈ G then X t ω else X 0 ω := by
    by_cases hω : ω ∈ G
    · have hYω : Y ω = ⟨fun t ↦ X t ω, hω⟩ := by
        dsimp only [Y]
        exact dite_eq_left hω
      rw [hYω]
      change X t ω = (if ω ∈ G then X t ω else X 0 ω)
      rw [ite_eq_left hω]
    · have hYω : Y ω = ⟨fun _ ↦ X 0 ω, continuous_const⟩ := by
        dsimp only [Y]
        exact dite_eq_right hω
      rw [hYω]
      change X 0 ω = (if ω ∈ G then X t ω else X 0 ω)
      rw [ite_eq_right hω]
  have hsymmY : ∀ (t : ℝ≥0) (ω : Ω) (b b' : TangentSpace I (Y ω t) →L[ℝ] TangentSpace I (Y ω t) →L[ℝ] ℝ),
      (∀ u v, b' u v = b v u) → c (Y ω t) b' = c (Y ω t) b := by
    intro t ω b b' hb
    by_cases hω : ω ∈ G
    · have hYt : Y ω t = X t ω := by simp [hY_val, hω]
      rw [hYt]
      exact hX.symm t ω b b' hb
    · have hYt : Y ω t = X 0 ω := by simp [hY_val, hω]
      rw [hYt]
      exact hX.symm 0 ω b b' hb
  have hYsol : IsRateMartingaleProblemSolution D 𝓕 P (fun t ω ↦ Y ω t) (fun t ω ↦ a (Y ω t))
      (fun t ω ↦ c (Y ω t)) := by
    refine ⟨?_, hsymmY, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · exact Filter.Eventually.of_forall fun ω ↦ (Y ω).continuous
      · intro f
        obtain ⟨M, A, hdec⟩ := hX.isManifoldSemimartingale.isContinuousSemimartingale f
        have hind : Indistinguishable P (fun t ω ↦ f (X t ω)) (fun t ω ↦ f (Y ω t)) := by
          filter_upwards [hG_ae] with ω hω t
          simp [Y, hω]
        exact ⟨M, A, Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.congr hcomp hdec hind
          (Indistinguishable.refl P M) (Indistinguishable.refl P A)⟩
    · intro f
      let u : ℝ≥0 → Ω → ℝ := fun t ω ↦ mvfderiv I f (X t ω) (a (X t ω))
      have hu : IsStronglyProgressive 𝓕 u := hX.isStronglyProgressive_drift f
      have hfun : (fun t ω ↦ mvfderiv I f (Y ω t) (a (Y ω t))) =
          fun t ω ↦ if ω ∈ G then u t ω else u 0 ω := by
        funext t ω
        by_cases hω : ω ∈ G
        · have hYt : Y ω t = X t ω := by simp [hY_val, hω]
          rw [hYt]
          simp [u, hω]
        · have hYt : Y ω t = X 0 ω := by simp [hY_val, hω]
          rw [hYt]
          simp [u, hω]
      rw [hfun]
      exact isStronglyProgressive_ite_mem hG_m hu
    · intro b
      let u : ℝ≥0 → Ω → ℝ := fun t ω ↦ c (X t ω) (b (X t ω))
      have hu : IsStronglyProgressive 𝓕 u := hX.isStronglyProgressive_diffusion b
      have hfun : (fun t ω ↦ c (Y ω t) (b (Y ω t))) =
          fun t ω ↦ if ω ∈ G then u t ω else u 0 ω := by
        funext t ω
        by_cases hω : ω ∈ G
        · have hYt : Y ω t = X t ω := by simp [hY_val, hω]
          rw [hYt]
          simp [u, hω]
        · have hYt : Y ω t = X 0 ω := by simp [hY_val, hω]
          rw [hYt]
          simp [u, hω]
      rw [hfun]
      exact isStronglyProgressive_ite_mem hG_m hu
    · intro f
      filter_upwards [hX.lintegral_drift_lt_top f, hG_ae] with ω hω hGω t
      have hcongr : ∀ s : ℝ≥0, mvfderiv I f (Y ω s) (a (Y ω s)) =
          mvfderiv I f (X s ω) (a (X s ω)) := by
        intro s
        have hYs : Y ω s = X s ω := by simp [hY_val, hGω]
        rw [hYs]
      have hnorm : (fun s : ℝ≥0 ↦ ‖mvfderiv I f (Y ω s) (a (Y ω s))‖ₑ) =
          fun s : ℝ≥0 ↦ ‖mvfderiv I f (X s ω) (a (X s ω))‖ₑ := by
        funext s
        rw [hcongr s]
      rw [hnorm]
      exact hω t
    · intro b
      filter_upwards [hX.lintegral_diffusion_lt_top b, hG_ae] with ω hω hGω t
      have hcongr : ∀ s : ℝ≥0, c (Y ω s) (b (Y ω s)) = c (X s ω) (b (X s ω)) := by
        intro s
        have hYs : Y ω s = X s ω := by simp [hY_val, hGω]
        rw [hYs]
      have hnorm : (fun s : ℝ≥0 ↦ ‖c (Y ω s) (b (Y ω s))‖ₑ) =
          fun s : ℝ≥0 ↦ ‖c (X s ω) (b (X s ω))‖ₑ := by
        funext s
        rw [hcongr s]
      rw [hnorm]
      exact hω t
    · intro f
      have hind : Indistinguishable P
          (fun t ω ↦ f (X t ω) - ∫ s in Set.Ioc 0 t,
            (1 / 2 * c (X s ω) (D.hessian f (X s ω)) + mvfderiv I f (X s ω) (a (X s ω))) ∂lebesgueNNReal)
          (fun t ω ↦ f (Y ω t) - ∫ s in Set.Ioc 0 t,
            (1 / 2 * c (Y ω s) (D.hessian f (Y ω s)) + mvfderiv I f (Y ω s) (a (Y ω s))) ∂lebesgueNNReal) := by
        filter_upwards [hG_ae] with ω hGω t
        have hfun : (fun s : ℝ≥0 ↦
            (1 / 2 * c (Y ω s) (D.hessian f (Y ω s)) + mvfderiv I f (Y ω s) (a (Y ω s)))) =
            fun s : ℝ≥0 ↦
            (1 / 2 * c (X s ω) (D.hessian f (X s ω)) + mvfderiv I f (X s ω) (a (X s ω))) := by
          funext s
          have hYs : Y ω s = X s ω := by simp [hY_val, hGω]
          rw [hYs]
        have hYt : Y ω t = X t ω := by simp [hY_val, hGω]
        rw [hfun, hYt]
      exact Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr hcomp (hX.isContinuousLocalMartingale f) hind
  have hYruns : IsRuns d 𝓕 P (fun ω ↦ (⟨fun t ↦ (Y ω t : OnePoint S), by fun_prop⟩ : C(ℝ≥0, OnePoint S))) :=
    hdruns Ω m P 𝓕 hcomp Y hYsol
  have hYdiff : IsDiffusion κ 𝓕 P (fun t ω ↦ (Y ω t : OnePoint S)) := by
    have h := hκruns Ω m P 𝓕 hcomp
      (fun ω ↦ (⟨fun t ↦ (Y ω t : OnePoint S), by fun_prop⟩ : C(ℝ≥0, OnePoint S))) hYruns
    simpa using h
  have hXY : ∀ᵐ ω ∂P, ∀ t, (Y ω t : OnePoint S) = (X t ω : OnePoint S) := by
    filter_upwards [hG_ae] with ω hω t
    have hYt : Y ω t = X t ω := by simp [hY_val, hω]
    rw [hYt]
  exact isDiffusion_congr_ae hcomp hYdiff hXY

end Main

end Kallenberg.Internal.StochasticGeometry
