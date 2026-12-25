/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

-- Modules of the statements below and of the Mathlib results that cover the other items of
-- Chapter 4.
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Probability.ProductMeasure
-- For 4.20 (`Real.digits`) and 4.24
-- (`Measurable.exists_eq_measurable_comp`).
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # Random elements, independence and zero–one laws

[kallenberg2021], Chapter 4.

Statements that follow from Mathlib by a short argument. Several items of the chapter are theorems
of Mathlib, for instance `ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map` for 4.10,
`ProbabilityTheory.IndepFun.map_mul_eq_map_mconv_map` for 4.12,
`ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop` for 4.13 and
`ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval` for 4.22; this module makes them
available. -/

public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal symmDiff Topology unitInterval

namespace Kallenberg

/-- [kallenberg2021], Lemma 4.1. The trace σ-field on a path set is the subtype σ-field. -/
theorem measurable_process_iff_measurable_coordinates {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {U : Set (T → S)} (X : Ω → U) :
    Measurable X ↔ ∀ t : T, Measurable fun ω => (X ω).1 t := by
  constructor
  · intro h t
    exact (measurable_pi_apply t).comp h.subtype_coe
  · intro h
    exact (measurable_pi_iff.2 h).subtype_mk

/-- [kallenberg2021], Proposition 4.2, in the special case of two processes on one common
probability space. A process is encoded by its subtype-valued path map, and its finite-dimensional
laws use finite restrictions of the ambient path map. -/
theorem process_map_eq_iff_forall_finset_map_eq {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {U : Set (T → S)} (P : Measure Ω) [IsFiniteMeasure P] {X Y : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) :
    P.map X = P.map Y ↔ ∀ J : Finset T,
      P.map (fun ω => fun i : J => (X ω).1 i) = P.map (fun ω => fun i : J => (Y ω).1 i) := by
  have hXa : AEMeasurable (fun ω => (X ω).1) P := hX.subtype_coe.aemeasurable
  have hYa : AEMeasurable (fun ω => (Y ω).1) P := hY.subtype_coe.aemeasurable
  have hbase := ProbabilityTheory.map_eq_iff_forall_finset_map_restrict_eq
    (X := fun t ω => (X ω).1 t) (Y := fun t ω => (Y ω).1 t) hXa hYa
  constructor
  · intro h J
    apply hbase.mp _ J
    have h' := congrArg (Measure.map (Subtype.val : U → (T → S))) h
    simpa only [Measure.map_map measurable_subtype_coe hX,
      Measure.map_map measurable_subtype_coe hY, Function.comp_def] using h'
  · intro h
    have ha : P.map (fun ω => (X ω).1) = P.map (fun ω => (Y ω).1) := hbase.mpr h
    ext A hA
    rcases hA with ⟨B, hB, rfl⟩
    calc
      P.map X (Subtype.val ⁻¹' B) = P.map (fun ω => (X ω).1) B := by
        rw [Measure.map_apply hX.subtype_coe hB, Measure.map_apply hX (measurable_subtype_coe hB)]
        rfl
      _ = P.map (fun ω => (Y ω).1) B := congrArg (fun ν : Measure (T → S) => ν B) ha
      _ = P.map Y (Subtype.val ⁻¹' B) := by
        rw [Measure.map_apply hY.subtype_coe hB, Measure.map_apply hY (measurable_subtype_coe hB)]
        rfl

/-- [kallenberg2021], Lemma 4.4. The extended-real integral encodes the expectation
of a nonnegative random variable, allowing infinite values on both sides. -/
theorem expectation_rpow_eq_tail_integrals {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ξ : Ω → ℝ} (hξ0 : 0 ≤ᵐ[P] ξ) (hξ : AEMeasurable ξ P) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, ENNReal.ofReal (ξ ω ^ p) ∂P) =
        ENNReal.ofReal p * ∫⁻ t in Ioi 0, P {ω | t < ξ ω} * ENNReal.ofReal (t ^ (p - 1)) ∧
      (∫⁻ ω, ENNReal.ofReal (ξ ω ^ p) ∂P) =
        ENNReal.ofReal p * ∫⁻ t in Ioi 0, P {ω | t ≤ ξ ω} * ENNReal.ofReal (t ^ (p - 1)) := by
  exact ⟨MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul P hξ0 hξ hp,
    MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul P hξ0 hξ hp⟩

/-- [kallenberg2021], Lemma 4.6. Independence of classes is Mathlib's finite-selection
independence `iIndepSets`; each generating π-system consists of ambient measurable sets. -/
theorem iIndep_generateFrom_of_iIndepSets {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : T → Set (Set Ω)) (hC : ∀ t s, s ∈ C t → MeasurableSet s)
    (hπ : ∀ t, IsPiSystem (C t)) (h : ProbabilityTheory.iIndepSets C P) :
    ProbabilityTheory.iIndep (fun t => generateFrom (C t)) P := by
  exact ProbabilityTheory.iIndepSets.iIndep (m := fun t => generateFrom (C t))
    (fun t => generateFrom_le (hC t)) C hπ (fun _ => rfl) h

/-- [kallenberg2021], Lemma 4.9, the implication (i) → (ii). Every pair of events
in a trivial sub-σ-field is independent. -/
theorem indep_self_of_trivial {Ω : Type*} {m m0 : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (hm : m ≤ m0) :
    (∀ {s : Set Ω}, MeasurableSet[m] s → P s = 0 ∨ P s = 1) →
      ProbabilityTheory.Indep m m P := by
  intro h
  refine (ProbabilityTheory.Indep_iff m m P).2 ?_
  intro s t hs ht
  rcases h hs with hs0 | hs1
  · rw [measure_inter_null_of_null_left t hs0, hs0, zero_mul]
  rcases h ht with ht0 | ht1
  · rw [measure_inter_null_of_null_right s ht0, ht0, mul_zero]
  have hsP : NullMeasurableSet s P := (hm _ hs).nullMeasurableSet
  have htP : NullMeasurableSet t P := (hm _ ht).nullMeasurableSet
  have hsa : s =ᵐ[P] Set.univ := (ae_eq_univ_iff_measure_eq hsP).2
    (hs1.trans (measure_univ (μ := P)).symm)
  have hta : t =ᵐ[P] Set.univ := (ae_eq_univ_iff_measure_eq htP).2
    (ht1.trans (measure_univ (μ := P)).symm)
  calc
    P (s ∩ t) = P Set.univ := measure_congr (by simpa using hsa.inter hta)
    _ = 1 := measure_univ
    _ = P s * P t := by rw [hs1, ht1, mul_one]

/-- [kallenberg2021], Lemma 4.9 (i) ↔ (ii). The ambient measurability-space
inequality encodes that the given σ-field is a sub-σ-field; part (iii) is not included. -/
theorem trivial_iff_indep_self {Ω : Type*} {m m0 : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (hm : m ≤ m0) :
    (∀ {s : Set Ω}, MeasurableSet[m] s → P s = 0 ∨ P s = 1) ↔
      ProbabilityTheory.Indep m m P := by
  refine ⟨indep_self_of_trivial P hm, ?_⟩
  intro h s hs
  exact ProbabilityTheory.measure_eq_zero_or_one_of_indep_self h hs

/-- [kallenberg2021], Lemma 4.11. The finite iterated absolute expectation is
represented by integrability on the product of the two laws, which is equivalent by Tonelli's
theorem for the measurable function in the statement. -/
theorem iterated_expectation_of_indepFun
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → S} {η : Ω → T}
    (hξ : Measurable ξ) (hη : Measurable η) (hξη : IndepFun ξ η P)
    {f : S × T → ℝ} (hf : Measurable f)
    (hf_int : Integrable f ((P.map ξ).prod (P.map η))) :
    ∫ ω, f (ξ ω, η ω) ∂P = ∫ s, ∫ t, f (s, t) ∂(P.map η) ∂(P.map ξ) := by
  have hmap := hξη.map_prod_eq_prod_map_map hξ.aemeasurable hη.aemeasurable
  calc
    ∫ ω, f (ξ ω, η ω) ∂P = ∫ z, f z ∂(P.map (fun ω ↦ (ξ ω, η ω))) :=
      (integral_map (hξ.prodMk hη).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ z, f z ∂((P.map ξ).prod (P.map η)) := by rw [hmap]
    _ = ∫ s, ∫ t, f (s, t) ∂(P.map η) ∂(P.map ξ) := integral_prod f hf_int

/-- [kallenberg2021], Lemma 4.16. The algebra used in the density theorem is the union of
the increasing sequence of sub-σ-fields, and probabilities of symmetric differences converge in
`ℝ≥0∞`. -/
theorem filtration_approximation
    {Ω : Type*} {F : ℕ → MeasurableSpace Ω} (hF : Monotone F)
    (P : @Measure Ω (⨆ n, F n)) [@IsProbabilityMeasure Ω (⨆ n, F n) P]
    {A : Set Ω} (hA : @MeasurableSet Ω (⨆ n, F n) A) :
    ∃ a : ℕ → Set Ω, (∀ n, ∃ k, MeasurableSet[F k] (a n)) ∧
      Tendsto (fun n ↦ P (A ∆ a n)) atTop (𝓝 0) := by
  let C : Set (Set Ω) := {s | ∃ n, MeasurableSet[F n] s}
  have hgen : (⨆ n, F n) = generateFrom C := measurableSpace_iSup_eq F
  have hC : IsSetAlgebra C := by
    refine { empty_mem := ?_, compl_mem := ?_, union_mem := ?_ }
    · exact ⟨0, @MeasurableSet.empty Ω (F 0)⟩
    · rintro s ⟨n, hn⟩
      exact ⟨n, hn.compl⟩
    · rintro s t ⟨i, hi⟩ ⟨j, hj⟩
      exact ⟨max i j, (hF (le_max_left i j) _ hi).union (hF (le_max_right i j) _ hj)⟩
  have hdense : @Measure.MeasureDense Ω (⨆ n, F n) P C :=
    @Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite Ω (⨆ n, F n) P C inferInstance hC
      hgen
  choose a haC ha using fun n : ℕ ↦ @Measure.MeasureDense.approx Ω (⨆ n, F n) P C hdense A hA
    (@measure_ne_top Ω (⨆ n, F n) P inferInstance A) (1 / (n + 1 : ℝ)) (by positivity)
  have htop : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨a, haC, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun n ↦ bot_le) (fun n ↦ (ha n).le)⟩

/-- [kallenberg2021], Theorem 4.18. Infinitely often is `Filter.limsup A atTop`; the
second implication is stated as an equivalence under independence, together with the unrestricted
first implication. -/
theorem borel_cantelli {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) :
    ((∑' n, P (A n)) ≠ ∞ → P (limsup A atTop) = 0) ∧
      (iIndepSet A P → (P (limsup A atTop) = 0 ↔ (∑' n, P (A n)) ≠ ∞)) := by
  have hfirst : (∑' n, P (A n)) ≠ ∞ → P (limsup A atTop) = 0 :=
    measure_limsup_atTop_eq_zero
  refine ⟨hfirst, fun hindep ↦ ⟨fun hzero ↦ ?_, hfirst⟩⟩
  by_contra hsum
  have hone := measure_limsup_eq_one hA hindep hsum
  rw [hzero] at hone
  exact zero_ne_one hone

/-- [kallenberg2021], Theorem 4.19. The book's Borel spaces are translated
as `StandardBorelSpace`, the randomization space is `unitInterval` with Lebesgue measure, and
independence is `iIndepFun`; the proof represents the whole product law on the unit interval. -/
theorem exists_independent_with_laws_on_unitInterval
    {S : ℕ → Type*} {mS : ∀ n, MeasurableSpace (S n)}
    [∀ n, StandardBorelSpace (S n)] (μ : ∀ n, Measure (S n))
    [∀ n, IsProbabilityMeasure (μ n)] :
    ∃ ξ : ∀ n, I → S n, (∀ n, Measurable (ξ n)) ∧
      (∀ n, HasLaw (ξ n) (μ n) volume) ∧ iIndepFun ξ volume := by
  have (n : ℕ) : Nonempty (S n) := nonempty_of_isProbabilityMeasure (μ n)
  obtain ⟨f, hf, hfμ⟩ := (Measure.infinitePi μ).exists_measurable_map_eq
  have hξ (n : ℕ) : Measurable (fun x : I ↦ f x n) := measurable_pi_iff.mp hf n
  have hlaws (n : ℕ) : HasLaw (fun x : I ↦ f x n) (μ n) volume :=
    ((measurePreserving_eval_infinitePi μ n).comp
      (show MeasurePreserving f volume (Measure.infinitePi μ) from ⟨hf, hfμ⟩)).hasLaw
  refine ⟨fun n x ↦ f x n, hξ, hlaws, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hξ]
  change volume.map f = Measure.infinitePi (fun n ↦ volume.map (fun x : I ↦ f x n))
  rw [hfμ]
  apply congrArg Measure.infinitePi
  funext n
  exact (hlaws n).map_eq.symm

/-- [kallenberg2021], Lemma 4.21. Uniform distribution on `[0,1]` is translated
by `HasLaw ξ volume P`; the same measurable functions work on every probability space. -/
theorem exists_uniform_replication :
    ∃ f : ℕ → I → I, (∀ n, Measurable (f n)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : Ω → I), Measurable ξ → HasLaw ξ volume P →
        (∀ n, HasLaw (fun ω ↦ f n (ξ ω)) volume P) ∧
          iIndepFun (fun n ω ↦ f n (ξ ω)) P := by
  obtain ⟨f, hf, hlaws, hind⟩ := exists_independent_with_laws_on_unitInterval
    (fun _ : ℕ ↦ (volume : Measure I))
  refine ⟨f, hf, fun P _ ξ hξm hξ ↦ ?_⟩
  have hcomp (n : ℕ) : HasLaw (fun ω ↦ f n (ξ ω)) volume P := (hlaws n).comp hξ
  refine ⟨hcomp, ?_⟩
  have hm (n : ℕ) : Measurable (fun ω ↦ f n (ξ ω)) := (hf n).comp hξm
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have hident : IdentDistrib (fun x : I ↦ fun n ↦ f n x) (fun ω ↦ fun n ↦ f n (ξ ω)) volume P :=
    (HasLaw.identDistrib HasLaw.id hξ).comp (measurable_pi_iff.mpr hf)
  calc
    P.map (fun ω n ↦ f n (ξ ω)) = volume.map (fun x : I ↦ fun n ↦ f n x) := hident.map_eq.symm
    _ = Measure.infinitePi (fun n ↦ volume.map (f n)) := hind.map_fun_eq_infinitePi_map hf
    _ = Measure.infinitePi (fun n ↦ P.map (fun ω ↦ f n (ξ ω))) := by
      apply congrArg Measure.infinitePi
      funext n
      exact (hlaws n).map_eq.trans (hcomp n).map_eq.symm

end Kallenberg
