/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.LevyRepresentationExistence
public import Kallenberg.Internal.LevyProcesses.LevyRepresentationCharacteristics
public import Kallenberg.Internal.LevyProcesses.InfiniteDivisibility
public import Kallenberg.Internal.LevyProcesses.CadlagRegularization
public import Kallenberg.Conditioning.Disintegration
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Kallenberg.Internal.LevyProcesses.PoissonProcesses
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.JumpProcess.Points

/-! # The Lévy–Itô representation

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.LevyItoRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-! ### General path and convergence helpers -/

/-- The compensated jump integral of a Poisson process with Lévy intensity is almost surely, at
all times, equal to the measurable càdlàg version. -/
private lemma ae_all_eq_isCompensatedJumpIntegral_levy {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η (levyIntensity ν) P)
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hZ : IsCompensatedJumpIntegral Z η P)
    {Z₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hZ₀ : IsCompensatedJumpIntegral Z₀ η P)
    (hZ₀c : ∀ ω, IsCadlag fun t ↦ Z₀ t ω) :
    ∀ᵐ ω ∂P, ∀ t, Z t ω = Z₀ t ω := by
  let E := EuclideanSpace ℝ (Fin d)
  have hbind : P.bind η = levyIntensity ν := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hη
  have hfix : (P.bind η).fixedSites = ∅ := by
    rw [hbind]
    exact (isJumpIntensity_levyIntensity hν).1
  have hZ1 := (isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix).1 hZ
  have hZ₀1 := (isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix).1 hZ₀
  have hZeq_t : ∀ t : ℝ≥0, Z t =ᵐ[P] Z₀ t := fun t =>
    tendstoInMeasure_ae_unique (hZ1.2 t) (hZ₀1.2 t)
  have hZeq_rat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, Z (q : ℝ≥0) ω = Z₀ (q : ℝ≥0) ω :=
    ae_all_iff.2 fun q => hZeq_t (q : ℝ≥0)
  filter_upwards [hZeq_rat, hZ1.1] with ω hrat hZcad
  have hfun : (fun t ↦ Z t ω) = fun t ↦ Z₀ t ω :=
    eq_of_isRightContinuous_of_eq_on_nnrat hZcad.isRightContinuous
      (hZ₀c ω).isRightContinuous hrat
  intro t
  exact congrFun hfun t

/-! ### Elementary compensated jump sums with a fixed truncation radius -/

/-- Almost surely, the jumps above any level up to any time are integrable for a Poisson process
with Lévy intensity. -/
private lemma ae_forall_integrableOn_jumpsAbove {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η (levyIntensity ν) P) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ t : ℝ≥0,
      IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
        (jumpsAbove (EuclideanSpace ℝ (Fin d)) r ∩ {p | p.1 ∈ Set.Ioc 0 t}) (η ω) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hμbf : (levyIntensity ν).IsBoundedlyFinite := (isJumpIntensity_levyIntensity hν).2.1
  have h : ∀ n : ℕ, ∀ᵐ ω ∂P, IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val)
      (jumpsAbove E (1 / ((n : ℝ) + 1)) ∩ {p | p.1 ∈ Set.Ioc 0 (n : ℝ≥0)}) (η ω) := fun n ↦ by
    have hAmeas : MeasurableSet (jumpsAbove E (1 / ((n : ℝ) + 1)) ∩
        {p : ℝ≥0 × JumpVector E | p.1 ∈ Set.Ioc 0 (n : ℝ≥0)}) :=
      (measurableSet_jumpsAbove E _).inter (measurable_fst measurableSet_Ioc)
    have hbdd : Bornology.IsBounded (jumpsAbove E (1 / ((n : ℝ) + 1)) ∩
        {p : ℝ≥0 × JumpVector E | p.1 ∈ Set.Ioc 0 (n : ℝ≥0)}) :=
      isBounded_jumpsAbove_inter_Ioc (by positivity) (n : ℝ≥0)
    have hfin : levyIntensity ν (jumpsAbove E (1 / ((n : ℝ) + 1)) ∩
        {p : ℝ≥0 × JumpVector E | p.1 ∈ Set.Ioc 0 (n : ℝ≥0)}) ≠ ∞ :=
      (hμbf.measure_lt_top_of_isBounded hbdd).ne
    exact (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson (k := d) hη hAmeas hfin
      (measurable_jump_val (E := E)) 0).2.1
  filter_upwards [ae_all_iff.2 h] with ω hω r hr t
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  obtain ⟨l, hl⟩ := exists_nat_ge t
  let n : ℕ := max k l
  refine (hω n).mono_set ?_
  intro p hp
  have hn1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (k : ℝ) ≤ n := by exact_mod_cast le_max_left k l
    linarith
  have hnt : t ≤ (n : ℝ≥0) := hl.trans (by exact_mod_cast le_max_right k l)
  refine ⟨(hn1.trans_lt hk).trans hp.1, ?_⟩
  exact ⟨hp.2.1, hp.2.2.trans hnt⟩

/-! ### Increment decomposition of elementary compensated sums -/

/-- The shell `{r < |x| ≤ 1}` of jumps over the time interval `(s, t]`. -/
private def jumpShellIoc (E : Type*) [NormedAddCommGroup E] (r : ℝ) (s t : ℝ≥0) :
    Set (ℝ≥0 × JumpVector E) :=
  {p | p.1 ∈ Set.Ioc s t ∧ r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1}

private lemma measurableSet_jumpShellIoc (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (r : ℝ) (s t : ℝ≥0) :
    MeasurableSet (jumpShellIoc E r s t) := by
  have hEq : jumpShellIoc E r s t =
      Set.Ioc s t ×ˢ {x : JumpVector E | r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1} := by
    ext p; simp [jumpShellIoc]
  rw [hEq]
  exact measurableSet_Ioc.prod (measurableSet_setOf_lt_norm_and_norm_le_one E r)

/-- The increment of the elementary compensated jump sum over `(s, t]` as a function of the marks
in the strip `(s, t]`. -/
private noncomputable def jumpIncrementFun {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (r : ℝ) (h : ℝ≥0) (ρ : Measure (JumpVector (EuclideanSpace ℝ (Fin d)))) :
    EuclideanSpace ℝ (Fin d) :=
  (∫ x in {x : JumpVector (EuclideanSpace ℝ (Fin d)) | r < ‖x.val‖}, x.val ∂ρ) -
    (h : ℝ) • ∫ x in {x : JumpVector (EuclideanSpace ℝ (Fin d)) | r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1},
      x.val ∂(ν.comap JumpVector.val)

private lemma measurable_jumpIncrementFun {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (r : ℝ) (h : ℝ≥0) :
    Measurable (jumpIncrementFun (ν := ν) r h) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hset : MeasurableSet {x : JumpVector E | r < ‖x.val‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp JumpVector.measurable_val)
  have hf : Measurable fun x : JumpVector E =>
      ({x : JumpVector E | r < ‖x.val‖}.indicator (fun y : JumpVector E ↦ y.val)) x :=
    JumpVector.measurable_val.indicator hset
  have h1 : Measurable fun ρ : Measure (JumpVector E) ↦
      ∫ x in {x : JumpVector E | r < ‖x.val‖}, x.val ∂ρ := by
    have heq : (fun ρ : Measure (JumpVector E) ↦
        ∫ x in {x : JumpVector E | r < ‖x.val‖}, x.val ∂ρ) =
        fun ρ => ∫ x, ({x : JumpVector E | r < ‖x.val‖}.indicator
          (fun y : JumpVector E ↦ y.val)) x ∂ρ := by
      funext ρ
      exact (integral_indicator (μ := ρ) (f := fun y : JumpVector E ↦ y.val) hset).symm
    rw [heq]
    exact Kallenberg.Internal.InfinitelyDivisible.measurable_integral_measure hf
  have h2 : Measurable fun ρ : Measure (JumpVector E) ↦
      ((∫ x in {x : JumpVector E | r < ‖x.val‖}, x.val ∂ρ) -
        (h : ℝ) • ∫ x in {x : JumpVector E | r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1},
          x.val ∂(ν.comap JumpVector.val)) :=
    h1.sub measurable_const
  exact h2

/-- The increment of an elementary compensated jump sum over `(s, t]` is the corresponding function
of the marks of the Poisson process in the strip `(s, t]`. -/
private lemma increment_compensatedJumpSum_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η (levyIntensity ν) P) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P,
      compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t -
        compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) s =
      jumpIncrementFun (ν := ν) r (t - s)
        (((η ω).restrict (Set.Ioc s t ×ˢ Set.univ)).map Prod.snd) := by
  let E := EuclideanSpace ℝ (Fin d)
  let f : ℝ≥0 × JumpVector E → E := fun p ↦ p.2.val
  let μ := levyIntensity ν
  have hσ : SigmaFinite (ν.comap JumpVector.val) := by
    have := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_isLevyMeasure hν
    exact sigmaFinite_comap_jumpVector_val ν
  let As : Set (ℝ≥0 × JumpVector E) := jumpsAbove E r ∩ {p | p.1 ∈ Set.Ioc 0 s}
  let At : Set (ℝ≥0 × JumpVector E) := jumpsAbove E r ∩ {p | p.1 ∈ Set.Ioc 0 t}
  let Ast : Set (ℝ≥0 × JumpVector E) := jumpsAbove E r ∩ {p | p.1 ∈ Set.Ioc s t}
  let Js : Set (ℝ≥0 × JumpVector E) := jumpShell E r s
  let Jt : Set (ℝ≥0 × JumpVector E) := jumpShell E r t
  let Jst : Set (ℝ≥0 × JumpVector E) := jumpShellIoc E r s t
  have hAst_meas : MeasurableSet Ast :=
    (measurableSet_jumpsAbove E r).inter (measurable_fst measurableSet_Ioc)
  have hAs_meas : MeasurableSet As :=
    (measurableSet_jumpsAbove E r).inter (measurable_fst measurableSet_Ioc)
  have hAt_meas : MeasurableSet At :=
    (measurableSet_jumpsAbove E r).inter (measurable_fst measurableSet_Ioc)
  have hJs_meas : MeasurableSet Js := measurableSet_jumpShell E r s
  have hJt_meas : MeasurableSet Jt := measurableSet_jumpShell E r t
  have hJst_meas : MeasurableSet Jst := measurableSet_jumpShellIoc E r s t
  filter_upwards [ae_forall_integrableOn_jumpsAbove hν hη] with ω hω
  have hintAt : IntegrableOn f At (η ω) := hω r hr0 t
  have hintAs : IntegrableOn f As (η ω) := hω r hr0 s
  have hintAst : IntegrableOn f Ast (η ω) :=
    hintAt.mono_set (by
      intro p hp
      exact ⟨hp.1, ⟨lt_of_le_of_lt (zero_le (a := s)) hp.2.1, hp.2.2⟩⟩)
  have hintJt : IntegrableOn f Jt μ := integrableOn_jumpShell_levyIntensity hν hr0 t
  have hintJs : IntegrableOn f Js μ := integrableOn_jumpShell_levyIntensity hν hr0 s
  have hintJst : IntegrableOn f Jst μ :=
    hintJt.mono_set (by
      intro p hp
      exact ⟨⟨lt_of_le_of_lt (zero_le (a := s)) hp.1.1, hp.1.2⟩, hp.2.1, hp.2.2⟩)
  have hSt := compensatedJumpSum_eq_integral_sub_shell (η ω) μ hr1 t hintAt
  have hSs := compensatedJumpSum_eq_integral_sub_shell (η ω) μ hr1 s hintAs
  have hAt_eq : At = As ∪ Ast := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨hbig, hp0⟩
      rcases hp0 with ⟨h0, ht⟩
      rcases le_or_gt p.1 s with hle | hgt
      · exact Or.inl ⟨hbig, h0, hle⟩
      · exact Or.inr ⟨hbig, hgt, ht⟩
    · intro hp
      rcases hp with (⟨hbig, h0, hs⟩ | ⟨hbig, hs, ht⟩)
      · exact ⟨hbig, h0, hs.trans hst⟩
      · exact ⟨hbig, lt_of_le_of_lt (zero_le (a := s)) hs, ht⟩
  have hAt_disj : Disjoint As Ast := by
    rw [Set.disjoint_left]
    rintro p ⟨-, h1⟩ ⟨-, h2⟩
    exact not_lt_of_ge h1.2 h2.1
  have hintAst' : IntegrableOn f Ast (η ω) := hintAst
  have hIt_split : ∫ p in At, f p ∂η ω = (∫ p in As, f p ∂η ω) + ∫ p in Ast, f p ∂η ω := by
    rw [hAt_eq]
    exact setIntegral_union hAt_disj hAst_meas hintAs hintAst
  have hJt_eq : Jt = Js ∪ Jst := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨hp0, hbig, hsmall⟩
      rcases hp0 with ⟨h0, ht⟩
      rcases le_or_gt p.1 s with hle | hgt
      · exact Or.inl ⟨⟨h0, hle⟩, hbig, hsmall⟩
      · exact Or.inr ⟨⟨hgt, ht⟩, hbig, hsmall⟩
    · intro hp
      rcases hp with (⟨⟨h0, hs⟩, hbig, hsmall⟩ | ⟨⟨hs, ht⟩, hbig, hsmall⟩)
      · exact ⟨⟨h0, hs.trans hst⟩, hbig, hsmall⟩
      · exact ⟨⟨lt_of_le_of_lt (zero_le (a := s)) hs, ht⟩, hbig, hsmall⟩
  have hJt_disj : Disjoint Js Jst := by
    rw [Set.disjoint_left]
    rintro p ⟨h1, -⟩ ⟨h2, -⟩
    exact not_lt_of_ge h1.2 h2.1
  have hJt_split : ∫ p in Jt, f p ∂μ = (∫ p in Js, f p ∂μ) + ∫ p in Jst, f p ∂μ := by
    rw [hJt_eq]
    exact setIntegral_union hJt_disj hJst_meas hintJs hintJst
  -- the integral of `η` over `Ast` is the integral over the marks in the strip
  have hI_rho :
      ∫ p in Ast, f p ∂η ω =
        ∫ x in {x : JumpVector E | r < ‖x.val‖}, x.val ∂
          (((η ω).restrict (Set.Ioc s t ×ˢ Set.univ)).map Prod.snd) := by
    let A0 : Set (JumpVector E) := {x | r < ‖x.val‖}
    let strip : Set (ℝ≥0 × JumpVector E) := Set.Ioc s t ×ˢ Set.univ
    have hA0 : MeasurableSet A0 :=
      measurableSet_lt measurable_const (continuous_norm.measurable.comp JumpVector.measurable_val)
    have hstrip : MeasurableSet strip := measurableSet_Ioc.prod MeasurableSet.univ
    have hg : Measurable (fun p : ℝ≥0 × JumpVector E ↦ p.2) := measurable_snd
    have hcomp : Measurable fun p : ℝ≥0 × JumpVector E ↦
        (A0.indicator (fun x : JumpVector E ↦ x.val)) p.2 :=
      (JumpVector.measurable_val.indicator hA0).comp hg
    have hg_eq_on : ∀ p ∈ strip,
        (A0.indicator (fun x : JumpVector E ↦ x.val)) p.2 = Ast.indicator f p := by
      intro p hp
      have hiff : p ∈ Ast ↔ p.2 ∈ A0 := by
        constructor
        · intro h; exact h.1
        · intro h; exact ⟨h, hp.1⟩
      by_cases hmem : p.2 ∈ A0
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mpr hmem)]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (fun h => hmem (hiff.mp h))]
    have hAst_sub : Ast ⊆ strip := fun p hp => ⟨hp.2, trivial⟩
    calc
      ∫ p in Ast, f p ∂η ω
          = ∫ p in strip, Ast.indicator f p ∂η ω := by
            rw [setIntegral_indicator hAst_meas, Set.inter_eq_right.mpr hAst_sub]
      _ = ∫ p in strip, (A0.indicator (fun x : JumpVector E ↦ x.val)) p.2 ∂η ω := by
            exact setIntegral_congr_fun hstrip (fun p hp => (hg_eq_on p hp).symm)
      _ = ∫ p, (A0.indicator (fun x : JumpVector E ↦ x.val)) p.2
            ∂((η ω).restrict strip) := rfl
      _ = ∫ x, (A0.indicator (fun y : JumpVector E ↦ y.val)) x
            ∂(((η ω).restrict strip).map Prod.snd) := by
            exact (integral_map (μ := (η ω).restrict strip) (φ := Prod.snd)
              measurable_snd.aemeasurable
              (f := fun x : JumpVector E => (A0.indicator (fun y : JumpVector E ↦ y.val)) x)
              (JumpVector.measurable_val.indicator hA0).aestronglyMeasurable).symm
      _ = ∫ x in A0, x.val ∂(((η ω).restrict strip).map Prod.snd) := by
            exact integral_indicator hA0
  -- the compensator integral over `Jst`
  have hJ_rho :
      ∫ p in Jst, f p ∂μ =
        ((t - s : ℝ≥0) : ℝ) • ∫ x in {x : JumpVector E | r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1},
          x.val ∂(ν.comap JumpVector.val) := by
    have hJst_eq : Jst = Set.Ioc s t ×ˢ ({x : JumpVector E | r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1}) := by
      ext p
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [hJst_eq]
    exact setIntegral_Ioc_prod_lebesgueNNReal s t _ (fun x : JumpVector E ↦ x.val)
  -- assemble
  have hdiff : (∫ p in At, f p ∂η ω) - (∫ p in As, f p ∂η ω) =
      ∫ p in Ast, f p ∂η ω := by
    rw [hIt_split, add_sub_cancel_left]
  have hdiffJ : (∫ p in Jt, f p ∂μ) - (∫ p in Js, f p ∂μ) =
      ∫ p in Jst, f p ∂μ := by
    rw [hJt_split, add_sub_cancel_left]
  change compensatedJumpSum (η ω) μ (jumpsAbove E r) t -
      compensatedJumpSum (η ω) μ (jumpsAbove E r) s =
    jumpIncrementFun (ν := ν) r (t - s)
      (((η ω).restrict (Set.Ioc s t ×ˢ Set.univ)).map Prod.snd)
  rw [hSt, hSs]
  simp only [jumpIncrementFun]
  rw [show (∫ p in At, f p ∂η ω) - ∫ p in Jt, f p ∂μ -
      ((∫ p in As, f p ∂η ω) - ∫ p in Js, f p ∂μ) =
      ((∫ p in At, f p ∂η ω) - (∫ p in As, f p ∂η ω)) -
        ((∫ p in Jt, f p ∂μ) - (∫ p in Js, f p ∂μ)) by abel]
  rw [hdiff, hdiffJ, hI_rho, hJ_rho]

/-- For a fixed truncation radius `r ∈ (0, 1]`, the elementary compensated jump sum has independent
increments. -/
private lemma hasIndepIncrements_compensatedJumpSum_fixed {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η (levyIntensity ν) P) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    HasIndepIncrements (fun (t : ℝ≥0) (ω : Ω) ↦
      compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t) P := by
  let E := EuclideanSpace ℝ (Fin d)
  let : (levyIntensity ν).IsBoundedlyFinite := (isJumpIntensity_levyIntensity hν).2.1
  intro n t ht
  let B : Fin n → Set ℝ≥0 := fun i ↦ Set.Ioc (t i.castSucc : ℝ≥0) (t i.succ : ℝ≥0)
  have hBmeas : ∀ i, MeasurableSet (B i) := fun _ ↦ measurableSet_Ioc
  have hBdisj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (t i.succ : ℝ≥0) ≤ t j.castSucc := ht (Fin.succ_le_castSucc_iff.mpr hlt)
      rw [Function.onFun, Set.disjoint_left]
      intro s hs1 hs2
      exact not_lt_of_ge (hs1.2.trans hle) hs2.1
    · have hle : (t j.succ : ℝ≥0) ≤ t i.castSucc := ht (Fin.succ_le_castSucc_iff.mpr hgt)
      rw [Function.onFun, Set.disjoint_left]
      intro s hs1 hs2
      exact not_lt_of_ge (hs2.2.trans hle) hs1.1
  have hη_ind : HasIndepMarkedMasses η P :=
    Kallenberg.hasIndepMarkedMasses_of_isPoissonProcess hη
  have hη_rm : IsRandomMeasure η P :=
    (Kallenberg.isPointProcess_of_isPoissonProcess hη).toIsRandomMeasure
  have hZrest := Kallenberg.Internal.PointProcesses.iIndepFun_restrict_of_hasIndepMarkedMasses
    hη_rm hη_ind hBmeas hBdisj
  let ρ : Fin n → Ω → Measure (JumpVector E) :=
    fun i ω ↦ ((η ω).restrict (B i ×ˢ Set.univ)).map Prod.snd
  have hρ : iIndepFun ρ P :=
    hZrest.comp (fun _ (ρ : Measure (ℝ≥0 × JumpVector E)) ↦ ρ.map Prod.snd)
      (fun _ ↦ Measure.measurable_map Prod.snd measurable_snd)
  let Ψ : Fin n → Measure (JumpVector E) → E :=
    fun i ρ ↦ jumpIncrementFun (ν := ν) r (t i.succ - t i.castSucc) ρ
  have hΨ : ∀ i, Measurable (Ψ i) := fun i ↦
    measurable_jumpIncrementFun (ν := ν) r (t i.succ - t i.castSucc)
  have hΨρ : iIndepFun (fun i ω ↦ Ψ i (ρ i ω)) P := hρ.comp Ψ hΨ
  refine (iIndepFun_congr (f := fun i ω ↦ Ψ i (ρ i ω)) ?_).1 hΨρ
  intro i
  have hle : (t i.castSucc : ℝ≥0) ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  filter_upwards [increment_compensatedJumpSum_eq hν hη hr0 hr1 hle] with ω hω
  exact hω.symm

/-- For a fixed truncation radius `r ∈ (0, 1]`, the elementary compensated jump sum has stationary
increments. -/
private lemma hasStationaryIncrements_compensatedJumpSum_fixed {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η (levyIntensity ν) P) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    HasStationaryIncrements (fun (t : ℝ≥0) (ω : Ω) ↦
      compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t) P := by
  let E := EuclideanSpace ℝ (Fin d)
  let X : ℝ≥0 → Ω → E := fun t ω ↦
    compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove E r) t
  intro s t h
  let ρ : ℝ≥0 → Ω → Measure (JumpVector E) := fun u ω ↦
    ((η ω).restrict (Set.Ioc u (u + h) ×ˢ Set.univ)).map Prod.snd
  have hρs : IsPoissonProcess (ρ s) (h • (ν.comap JumpVector.val)) P := by
    have hs := isPoissonProcess_map_snd_restrict_Ioc hν hη s (s + h)
    rwa [add_tsub_cancel_left] at hs
  have hρt : IsPoissonProcess (ρ t) (h • (ν.comap JumpVector.val)) P := by
    have ht' := isPoissonProcess_map_snd_restrict_Ioc hν hη t (t + h)
    rwa [add_tsub_cancel_left] at ht'
  have hidρ : IdentDistrib (ρ s) (ρ t) P P :=
    Kallenberg.identDistrib_of_isPoissonProcess hρs hρt
  have hΨ := measurable_jumpIncrementFun (ν := ν) r h
  have hidΨ : IdentDistrib (fun ω ↦ jumpIncrementFun (ν := ν) r h (ρ s ω))
      (fun ω ↦ jumpIncrementFun (ν := ν) r h (ρ t ω)) P P :=
    hidρ.comp (u := jumpIncrementFun (ν := ν) r h) hΨ
  have heqs : (fun ω ↦ X (s + h) ω - X s ω) =ᵐ[P]
      fun ω ↦ jumpIncrementFun (ν := ν) r h (ρ s ω) := by
    filter_upwards [increment_compensatedJumpSum_eq hν hη hr0 hr1 (le_add_right le_rfl)] with ω hω
    simpa [ρ, X, add_tsub_cancel_left] using hω
  have heqt : (fun ω ↦ X (t + h) ω - X t ω) =ᵐ[P]
      fun ω ↦ jumpIncrementFun (ν := ν) r h (ρ t ω) := by
    filter_upwards [increment_compensatedJumpSum_eq hν hη hr0 hr1 (le_add_right le_rfl)] with ω hω
    simpa [ρ, X, add_tsub_cancel_left] using hω
  refine ⟨hidΨ.aemeasurable_fst.congr heqs.symm, hidΨ.aemeasurable_snd.congr heqt.symm, ?_⟩
  rw [Measure.map_congr heqs, hidΨ.map_eq, ← Measure.map_congr heqt]

/-- A Brownian motion in `ℝᵈ` is almost everywhere measurable at every time. -/
private lemma aemeasurable_of_isBrownianVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) (t : ℝ≥0) : AEMeasurable (B t) P := by
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  refine (e.symm.measurableEmbedding.aemeasurable_comp_iff (f := B t)).1 ?_
  refine aemeasurable_pi_iff.2 fun i => ?_
  have hcoord : AEMeasurable (fun ω ↦ B t ω i) P :=
    (hB.isBrownianReal i).toIsPreBrownianReal.aemeasurable t
  simpa [e, MeasurableEquiv.coe_toLp_symm] using hcoord

/-- A Brownian motion in `ℝᵈ` has stationary increments. -/
private lemma hasStationaryIncrements_of_isBrownianVec {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    HasStationaryIncrements B P := by
  intro s t h
  have hcoord_stationary : ∀ (u v : ℝ≥0) (i : Fin d),
      IdentDistrib (fun ω ↦ B (u + h) ω i - B u ω i)
        (fun ω ↦ B (v + h) ω i - B v ω i) P P := by
    intro u v i
    have h1 := (hB.isBrownianReal i).toIsPreBrownianReal.hasLaw_sub (u + h) u
    have h2 := (hB.isBrownianReal i).toIsPreBrownianReal.hasLaw_sub (v + h) v
    have hu : nndist (u + h).1 u.1 = h := by
      refine NNReal.eq ?_
      rw [coe_nndist, Real.dist_eq]
      change |((u + h : ℝ≥0) : ℝ) - u| = h
      rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg h.coe_nonneg]
    have hv : nndist (v + h).1 v.1 = h := by
      refine NNReal.eq ?_
      rw [coe_nndist, Real.dist_eq]
      change |((v + h : ℝ≥0) : ℝ) - v| = h
      rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg h.coe_nonneg]
    rw [hu] at h1
    rw [hv] at h2
    exact h1.identDistrib h2
  have hf : ∀ u : ℝ≥0, iIndepFun (fun i ω ↦ B (u + h) ω i - B u ω i) P := fun u ↦ by
    have hproc := hB.iIndepFun.comp (fun i (x : ℝ≥0 → ℝ) ↦ x (u + h) - x u)
      (fun i ↦ (measurable_pi_apply (u + h)).sub (measurable_pi_apply u))
    exact hproc
  have hmeasf : ∀ (u : ℝ≥0) (i : Fin d),
      AEMeasurable (fun ω ↦ B (u + h) ω i - B u ω i) P := fun u i ↦
    ((hB.isBrownianReal i).toIsPreBrownianReal.aemeasurable (u + h)).sub
      ((hB.isBrownianReal i).toIsPreBrownianReal.aemeasurable u)
  refine ⟨(aemeasurable_of_isBrownianVec hB (s + h)).sub (aemeasurable_of_isBrownianVec hB s),
    (aemeasurable_of_isBrownianVec hB (t + h)).sub (aemeasurable_of_isBrownianVec hB t), ?_⟩
  apply Measure.ext_of_charFun
  funext u
  have hchar_s : charFun (P.map (fun ω ↦ B (s + h) ω - B s ω)) u =
      ∏ i, charFun (P.map (fun ω ↦ B (s + h) ω i - B s ω i)) (u i) := by
    have hc := (iIndepFun_iff_charFun_pi (hmeasf s)).1 (hf s) u
    have hmap : P.map (fun ω ↦ WithLp.toLp 2 (fun i => B (s + h) ω i - B s ω i)) =
        P.map (fun ω ↦ B (s + h) ω - B s ω) := by
      congr 1
    rw [hmap] at hc
    simpa using hc
  have hchar_t : charFun (P.map (fun ω ↦ B (t + h) ω - B t ω)) u =
      ∏ i, charFun (P.map (fun ω ↦ B (t + h) ω i - B t ω i)) (u i) := by
    have hc := (iIndepFun_iff_charFun_pi (hmeasf t)).1 (hf t) u
    have hmap : P.map (fun ω ↦ WithLp.toLp 2 (fun i => B (t + h) ω i - B t ω i)) =
        P.map (fun ω ↦ B (t + h) ω - B t ω) := by
      congr 1
    rw [hmap] at hc
    simpa using hc
  rw [hchar_s, hchar_t]
  exact Finset.prod_congr rfl fun i _ =>
    congrArg (fun μ => charFun μ (u i)) (hcoord_stationary s t i).map_eq

/-- The sum of two families of independent random variables that are independent of each other is a
family of independent random variables. -/
private lemma iIndepFun_add {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : ι → Ω → E}
    (hU : iIndepFun U P) (hV : iIndepFun V P)
    (hUV : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ V i ω) P)
    (hUm : ∀ i, AEMeasurable (U i) P) (hVm : ∀ i, AEMeasurable (V i) P) :
    iIndepFun (fun i ω ↦ U i ω + V i ω) P := by
  have hWm : ∀ i, AEMeasurable (fun ω ↦ U i ω + V i ω) P := fun i => (hUm i).add (hVm i)
  rw [iIndepFun_iff_charFun_pi hWm]
  intro t
  let e : (ι → E) → PiLp 2 (fun _ : ι ↦ E) := fun x ↦ WithLp.toLp 2 x
  have he : Measurable e := (MeasurableEquiv.toLp 2 (ι → E)).measurable
  let Uvec : Ω → PiLp 2 (fun _ : ι ↦ E) := fun ω ↦ e (fun i ↦ U i ω)
  let Vvec : Ω → PiLp 2 (fun _ : ι ↦ E) := fun ω ↦ e (fun i ↦ V i ω)
  let Wvec : Ω → PiLp 2 (fun _ : ι ↦ E) := fun ω ↦ e (fun i ↦ U i ω + V i ω)
  have hUvec : AEMeasurable Uvec P :=
    he.comp_aemeasurable (aemeasurable_pi_iff.2 hUm)
  have hVvec : AEMeasurable Vvec P :=
    he.comp_aemeasurable (aemeasurable_pi_iff.2 hVm)
  have hUVvec : IndepFun Uvec Vvec P := hUV.comp he he
  have hW_eq : Wvec = fun ω ↦ Uvec ω + Vvec ω := by
    funext ω
    ext i
    rfl
  have hstep1 : charFun (P.map Wvec) t =
      charFun (P.map Uvec) t * charFun (P.map Vvec) t := by
    rw [hW_eq]
    exact congrFun (IndepFun.charFun_map_fun_add_eq_mul hUvec hVvec hUVvec) t
  have hcharU := (iIndepFun_iff_charFun_pi hUm).1 hU t
  have hcharV := (iIndepFun_iff_charFun_pi hVm).1 hV t
  have hper (i : ι) : charFun (P.map (fun ω ↦ U i ω + V i ω)) (t i) =
      charFun (P.map (U i)) (t i) * charFun (P.map (V i)) (t i) := by
    have hind : IndepFun (U i) (V i) P :=
      hUV.comp (measurable_pi_apply i) (measurable_pi_apply i)
    exact congrFun (IndepFun.charFun_map_fun_add_eq_mul (hUm i) (hVm i) hind) (t i)
  rw [hstep1, hcharU, hcharV, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (hper i).symm

/-- For a fixed truncation radius `r ∈ (0, 1]`, the sum of the Gaussian part and the elementary
compensated jump integral has independent increments. -/
private lemma hasIndepIncrements_sum_compensatedJumpSum_fixed {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hB : IsBrownianVec B P) (hη : IsPoissonProcess η (levyIntensity ν) P)
    (hindep : IndepFun (fun ω t ↦ B t ω) η P)
    {σ : Matrix (Fin d) (Fin d) ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    HasIndepIncrements (fun (t : ℝ≥0) (ω : Ω) ↦
      Matrix.toEuclideanLin σ (B t ω) +
        compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t) P := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := levyIntensity ν
  let S : ℝ≥0 → Ω → E := fun t ω ↦ compensatedJumpSum (η ω) μ (jumpsAbove E r) t
  let G : ℝ≥0 → Ω → E := fun t ω ↦ Matrix.toEuclideanLin σ (B t ω)
  have hB_indep : HasIndepIncrements B P :=
    Kallenberg.Internal.Brownian.hasIndepIncrements_of_isBrownianVec hB
  have hS_indep : HasIndepIncrements S P :=
    hasIndepIncrements_compensatedJumpSum_fixed hν hη hr0 hr1
  intro n t ht
  let U : Fin n → Ω → E := fun i ω ↦
    Matrix.toEuclideanLin σ (B (t i.succ) ω - B (t i.castSucc) ω)
  let V : Fin n → Ω → E := fun i ω ↦ S (t i.succ) ω - S (t i.castSucc) ω
  have hU : iIndepFun U P := by
    have h := hB_indep n t ht
    exact h.comp (fun _ ↦ Matrix.toEuclideanLin σ)
      (fun _ ↦ (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.measurable)
  have hV : iIndepFun V P := hS_indep n t ht
  -- independence of the two families
  let F : (ℝ≥0 → E) → (Fin n → E) := fun x i ↦
    Matrix.toEuclideanLin σ (x (t i.succ) - x (t i.castSucc))
  let Gm : Measure (ℝ≥0 × JumpVector E) → (Fin n → E) := fun ρ i ↦
    jumpIncrementFun (ν := ν) r (t i.succ - t i.castSucc)
      (((ρ.restrict (Set.Ioc (t i.castSucc) (t i.succ) ×ˢ Set.univ)).map Prod.snd))
  have hF : Measurable F := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    have hev : Measurable (fun x : ℝ≥0 → E ↦ x (t i.succ) - x (t i.castSucc)) :=
      (measurable_pi_apply (t i.succ)).sub (measurable_pi_apply (t i.castSucc))
    exact (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.measurable.comp hev
  have hG_coord : ∀ i : Fin n, Measurable fun ρ : Measure (ℝ≥0 × JumpVector E) ↦
      jumpIncrementFun (ν := ν) r (t i.succ - t i.castSucc)
        (((ρ.restrict (Set.Ioc (t i.castSucc) (t i.succ) ×ˢ Set.univ)).map Prod.snd)) := by
    intro i
    refine (measurable_jumpIncrementFun (ν := ν) r (t i.succ - t i.castSucc)).comp ?_
    exact (Measure.measurable_map Prod.snd measurable_snd).comp
      (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure
        (measurableSet_Ioc.prod MeasurableSet.univ))
  have hG : Measurable Gm := measurable_pi_iff.2 hG_coord
  have hFG : IndepFun (F ∘ fun ω t ↦ B t ω) (Gm ∘ η) P := hindep.comp hF hG
  have hUV : IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ V i ω) P := by
    refine hFG.congr (ae_of_all _ fun ω ↦ rfl) ?_
    have hone : ∀ i : Fin n, (fun ω ↦ Gm (η ω) i) =ᵐ[P] fun ω ↦ V i ω := by
      intro i
      have hle : (t i.castSucc : ℝ≥0) ≤ t i.succ := ht (Fin.castSucc_le_succ i)
      filter_upwards [increment_compensatedJumpSum_eq hν hη hr0 hr1 hle] with ω hω
      simpa [Gm, V, S, μ] using hω.symm
    filter_upwards [ae_all_iff.2 hone] with ω hω
    funext i
    exact hω i
  -- measurability of the two families
  have hUm : ∀ i, AEMeasurable (U i) P := fun i ↦ by
    have hBs := aemeasurable_of_isBrownianVec hB (t i.succ)
    have hBp := aemeasurable_of_isBrownianVec hB (t i.castSucc)
    exact (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.measurable.comp_aemeasurable
      (hBs.sub hBp)
  have hVm : ∀ i, AEMeasurable (V i) P := fun i ↦ by
    have hle : (t i.castSucc : ℝ≥0) ≤ t i.succ := ht (Fin.castSucc_le_succ i)
    have hae : (fun ω ↦ Gm (η ω) i) =ᵐ[P] fun ω ↦ V i ω := by
      filter_upwards [increment_compensatedJumpSum_eq hν hη hr0 hr1 hle] with ω hω
      simpa [Gm, V, S, μ] using hω.symm
    exact ((hG_coord i).comp hη.measurable).aemeasurable.congr hae
  have hUVadd : iIndepFun (fun i ω ↦ U i ω + V i ω) P :=
    iIndepFun_add hU hV hUV hUm hVm
  -- identify with the increments of `G + S`
  have hlin : ∀ (x y : E), Matrix.toEuclideanLin σ x -
      Matrix.toEuclideanLin σ y = Matrix.toEuclideanLin σ (x - y) := by
    intro x y
    rw [map_sub]
  refine (iIndepFun_congr (f := fun i ω ↦ U i ω + V i ω) ?_).1 hUVadd
  intro i
  filter_upwards with ω
  simp only [U, V, S]
  rw [← hlin]
  abel

/-- Independence of a Gaussian increment and an elementary compensated jump increment over the same
time interval. -/
private lemma indepFun_increments_sum_compensatedJumpSum {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η (levyIntensity ν) P)
    (hindep : IndepFun (fun ω t ↦ B t ω) η P)
    {σ : Matrix (Fin d) (Fin d) ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω ↦ Matrix.toEuclideanLin σ (B t ω - B s ω))
      (fun ω ↦ compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t -
        compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) s) P := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : (ℝ≥0 → E) → E := fun x ↦ Matrix.toEuclideanLin σ (x t - x s)
  let Gm : Measure (ℝ≥0 × JumpVector E) → E := fun ρ ↦
    jumpIncrementFun (ν := ν) r (t - s) (((ρ.restrict (Set.Ioc s t ×ˢ Set.univ)).map Prod.snd))
  have hF : Measurable F := by
    have hev : Measurable (fun x : ℝ≥0 → E ↦ x t - x s) :=
      (measurable_pi_apply t).sub (measurable_pi_apply s)
    exact (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.measurable.comp hev
  have hG : Measurable Gm :=
    (measurable_jumpIncrementFun (ν := ν) r (t - s)).comp
      ((Measure.measurable_map Prod.snd measurable_snd).comp
        (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure
          (measurableSet_Ioc.prod MeasurableSet.univ)))
  have hFG : IndepFun (F ∘ fun ω t ↦ B t ω) (Gm ∘ η) P := hindep.comp hF hG
  refine hFG.congr (ae_of_all _ fun ω ↦ rfl) ?_
  filter_upwards [increment_compensatedJumpSum_eq hν hη hr0 hr1 hst] with ω hω
  exact hω.symm

/-- The sum of two independent pairs of identically distributed random variables is identically
distributed. -/
private lemma identDistrib_add_of_indep {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {f f' g g' : Ω → E}
    (hff : IdentDistrib f f' P P) (hgg : IdentDistrib g g' P P)
    (hfg : IndepFun f g P) (hfg' : IndepFun f' g' P) :
    IdentDistrib (fun ω ↦ f ω + g ω) (fun ω ↦ f' ω + g' ω) P P := by
  refine ⟨hff.aemeasurable_fst.add hgg.aemeasurable_fst,
    hff.aemeasurable_snd.add hgg.aemeasurable_snd, ?_⟩
  apply Measure.ext_of_charFun
  funext u
  rw [IndepFun.charFun_map_fun_add_eq_mul hff.aemeasurable_fst hgg.aemeasurable_fst hfg,
    IndepFun.charFun_map_fun_add_eq_mul hff.aemeasurable_snd hgg.aemeasurable_snd hfg',
    hff.map_eq, hgg.map_eq]

/-- For a fixed truncation radius `r ∈ (0, 1]`, the sum of the Gaussian part and the elementary
compensated jump integral has stationary increments. -/
private lemma hasStationaryIncrements_sum_compensatedJumpSum_fixed {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hB : IsBrownianVec B P) (hη : IsPoissonProcess η (levyIntensity ν) P)
    (hindep : IndepFun (fun ω t ↦ B t ω) η P)
    {σ : Matrix (Fin d) (Fin d) ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    HasStationaryIncrements (fun (t : ℝ≥0) (ω : Ω) ↦
      Matrix.toEuclideanLin σ (B t ω) +
        compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t) P := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := levyIntensity ν
  let S : ℝ≥0 → Ω → E := fun t ω ↦ compensatedJumpSum (η ω) μ (jumpsAbove E r) t
  let W : ℝ≥0 → Ω → E := fun t ω ↦
    Matrix.toEuclideanLin σ (B t ω) + S t ω
  have hBstat : HasStationaryIncrements B P := hasStationaryIncrements_of_isBrownianVec hB
  have hSstat : HasStationaryIncrements S P :=
    hasStationaryIncrements_compensatedJumpSum_fixed hν hη hr0 hr1
  intro s t h
  have hBinc : IdentDistrib
      (fun ω ↦ Matrix.toEuclideanLin σ (B (s + h) ω - B s ω))
      (fun ω ↦ Matrix.toEuclideanLin σ (B (t + h) ω - B t ω)) P P :=
    (hBstat s t h).comp (u := Matrix.toEuclideanLin σ)
      (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.measurable
  have hSinc : IdentDistrib (fun ω ↦ S (s + h) ω - S s ω)
      (fun ω ↦ S (t + h) ω - S t ω) P P := hSstat s t h
  have hInd_s : IndepFun (fun ω ↦ Matrix.toEuclideanLin σ (B (s + h) ω - B s ω))
      (fun ω ↦ S (s + h) ω - S s ω) P :=
    indepFun_increments_sum_compensatedJumpSum hν hη hindep hr0 hr1 (le_add_right le_rfl)
  have hInd_t : IndepFun (fun ω ↦ Matrix.toEuclideanLin σ (B (t + h) ω - B t ω))
      (fun ω ↦ S (t + h) ω - S t ω) P :=
    indepFun_increments_sum_compensatedJumpSum hν hη hindep hr0 hr1 (le_add_right le_rfl)
  have hAdd := identDistrib_add_of_indep hBinc hSinc hInd_s hInd_t
  have heqs : (fun ω ↦ W (s + h) ω - W s ω) =ᵐ[P]
      fun ω ↦ Matrix.toEuclideanLin σ (B (s + h) ω - B s ω) + (S (s + h) ω - S s ω) := by
    filter_upwards with ω
    simp only [W]
    rw [map_sub]
    abel
  have heqt : (fun ω ↦ W (t + h) ω - W t ω) =ᵐ[P]
      fun ω ↦ Matrix.toEuclideanLin σ (B (t + h) ω - B t ω) + (S (t + h) ω - S t ω) := by
    filter_upwards with ω
    simp only [W]
    rw [map_sub]
    abel
  refine ⟨hAdd.aemeasurable_fst.congr heqs.symm, hAdd.aemeasurable_snd.congr heqt.symm, ?_⟩
  rw [Measure.map_congr heqs, hAdd.map_eq, ← Measure.map_congr heqt]

/-- The characteristic function of the image measures converges under almost sure convergence. -/
private lemma tendsto_charFun_of_tendsto_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → E} {g : Ω → E} (u : E)
    (hfm : ∀ n, AEMeasurable (f n) P) (hgm : AEMeasurable g P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => charFun (P.map (f n)) u) atTop (𝓝 (charFun (P.map g) u)) := by
  have hchar : ∀ (h' : Ω → E), AEMeasurable h' P →
      charFun (P.map h') u = ∫ ω, cexp ((inner ℝ (h' ω) u : ℝ) * I) ∂P := by
    intro h' hh'
    rw [charFun_apply]
    have hcont : Continuous fun x : E => cexp ((inner ℝ x u : ℝ) * I) := by fun_prop
    exact integral_map hh' hcont.aestronglyMeasurable
  have hconv : Tendsto (fun n => ∫ ω, cexp ((inner ℝ (f n ω) u : ℝ) * I) ∂P) atTop
      (𝓝 (∫ ω, cexp ((inner ℝ (g ω) u : ℝ) * I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
      (fun n => (by fun_prop : AEStronglyMeasurable _ P)) (integrable_const (1 : ℝ)) ?_ ?_
    · intro n
      filter_upwards with ω
      exact le_of_eq (Complex.norm_exp_ofReal_mul_I _)
    · filter_upwards [h] with ω hω
      have hcont : Continuous fun x : E => cexp ((inner ℝ x u : ℝ) * I) := by fun_prop
      exact (hcont.tendsto (g ω)).comp hω
  rw [show (fun n => charFun (P.map (f n)) u) =
      fun n => ∫ ω, cexp ((inner ℝ (f n ω) u : ℝ) * I) ∂P from
      funext fun n => hchar (f n) (hfm n), hchar g hgm]
  exact hconv

/-- The dual characteristic function converges under almost sure convergence. -/
private lemma tendsto_charFunDual_of_tendsto_ae {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → F} {g : Ω → F}
    (L : StrongDual ℝ F) (hfm : ∀ n, AEMeasurable (f n) P) (hgm : AEMeasurable g P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n => charFunDual (P.map (f n)) L) atTop (𝓝 (charFunDual (P.map g) L)) := by
  have h1 : ∀ (h' : Ω → F), AEMeasurable h' P →
      charFunDual (P.map h') L = charFun (P.map (fun ω => L (h' ω))) 1 := by
    intro h' hh'
    rw [charFunDual_eq_charFun_map_one]
    congr 1
    exact L.continuous.measurable.aemeasurable.map_map_of_aemeasurable hh'
  have hconv : Tendsto (fun n => charFun (P.map (fun ω => L (f n ω))) 1) atTop
      (𝓝 (charFun (P.map (fun ω => L (g ω))) 1)) := by
    refine tendsto_charFun_of_tendsto_ae (1 : ℝ) (fun n => ?_) ?_ ?_
    · exact L.continuous.measurable.comp_aemeasurable (hfm n)
    · exact L.continuous.measurable.comp_aemeasurable hgm
    · filter_upwards [h] with ω hω
      exact (L.continuous.tendsto (g ω)).comp hω
  rw [show (fun n => charFunDual (P.map (f n)) L) =
      fun n => charFun (P.map (fun ω => L (f n ω))) 1 from
      funext fun n => h1 (f n) (hfm n), h1 g hgm]
  exact hconv

/-- Independence of a finite family passes to almost sure limits. -/
private lemma iIndepFun_of_tendsto_ae {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → ι → Ω → E} {Y : ι → Ω → E}
    (hX : ∀ k, iIndepFun (X k) P)
    (hXm : ∀ k i, AEMeasurable (X k i) P)
    (hYm : ∀ i, AEMeasurable (Y i) P)
    (hlim : ∀ᵐ ω ∂P, ∀ i, Tendsto (fun k => X k i ω) atTop (𝓝 (Y i ω))) :
    iIndepFun Y P := by
  classical
  rw [iIndepFun_iff_charFunDual_pi (E := fun _ : ι => E) hYm]
  intro L
  have hXchar : ∀ k : ℕ, charFunDual (P.map (fun ω i => X k i ω)) L =
      ∏ i, charFunDual (P.map (X k i)) (L.comp (.single ℝ (fun _ : ι => E) i)) := fun k =>
    (iIndepFun_iff_charFunDual_pi (E := fun _ : ι => E) (hXm k)).1 (hX k) L
  have hLlim : Tendsto (fun k => charFunDual (P.map (fun ω i => X k i ω)) L) atTop
      (𝓝 (charFunDual (P.map (fun ω i => Y i ω)) L)) := by
    refine tendsto_charFunDual_of_tendsto_ae L (F := ι → E) (fun k => ?_) ?_ ?_
    · exact aemeasurable_pi_iff.2 (hXm k)
    · exact aemeasurable_pi_iff.2 hYm
    · filter_upwards [hlim] with ω hω
      exact tendsto_pi_nhds.2 hω
  have hRlim : ∀ i, Tendsto (fun k => charFunDual (P.map (X k i))
      (L.comp (.single ℝ (fun _ : ι => E) i)))
      atTop (𝓝 (charFunDual (P.map (Y i)) (L.comp (.single ℝ (fun _ : ι => E) i)))) := by
    intro i
    refine tendsto_charFunDual_of_tendsto_ae (L.comp (.single ℝ (fun _ : ι => E) i))
      (fun k => hXm k i) (hYm i) ?_
    filter_upwards [hlim] with ω hω
    exact hω i
  have hProdlim : Tendsto (fun k => ∏ i, charFunDual (P.map (X k i))
        (L.comp (.single ℝ (fun _ : ι => E) i)))
      atTop (𝓝 (∏ i, charFunDual (P.map (Y i))
        (L.comp (.single ℝ (fun _ : ι => E) i)))) := by
    simpa using tendsto_finsetProd Finset.univ
      (f := fun i k => charFunDual (P.map (X k i))
        (L.comp (.single ℝ (fun _ : ι => E) i))) (fun i _ => hRlim i)
  exact tendsto_nhds_unique hLlim (by simpa only [hXchar] using hProdlim)

/-- Identical distribution passes to almost sure limits. -/
private lemma identDistrib_of_tendsto_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → E} {X' Y' : Ω → E}
    (hident : ∀ k, IdentDistrib (X k) (Y k) P P)
    (hXlim : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (X' ω)))
    (hYlim : ∀ᵐ ω ∂P, Tendsto (fun k => Y k ω) atTop (𝓝 (Y' ω))) :
    IdentDistrib X' Y' P P := by
  have hX'm : AEMeasurable X' P :=
    aestronglyMeasurable_iff_aemeasurable.1
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => (hident k).aemeasurable_fst.aestronglyMeasurable) hXlim)
  have hY'm : AEMeasurable Y' P :=
    aestronglyMeasurable_iff_aemeasurable.1
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => (hident k).aemeasurable_snd.aestronglyMeasurable) hYlim)
  refine ⟨hX'm, hY'm, ?_⟩
  apply Measure.ext_of_charFun
  funext u
  have h1 : Tendsto (fun k => charFun (P.map (X k)) u) atTop
      (𝓝 (charFun (P.map X') u)) :=
    tendsto_charFun_of_tendsto_ae u (fun k => (hident k).aemeasurable_fst) hX'm hXlim
  have h2 : Tendsto (fun k => charFun (P.map (Y k)) u) atTop
      (𝓝 (charFun (P.map Y') u)) :=
    tendsto_charFun_of_tendsto_ae u (fun k => (hident k).aemeasurable_snd) hY'm hYlim
  have h3 : (fun k => charFun (P.map (X k)) u) = fun k => charFun (P.map (Y k)) u := by
    funext k
    rw [(hident k).map_eq]
  have h2' : Tendsto (fun k => charFun (P.map (X k)) u) atTop
      (𝓝 (charFun (P.map Y') u)) := by
    rwa [← h3] at h2
  exact tendsto_nhds_unique h1 h2'

/-- Along the sequence of radii `1 / (k + 1)`, the elementary compensated jump sums converge almost
surely to the compensated jump integral. -/
private lemma ae_tendsto_compensatedJumpSum_to_Z₀ {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {Z₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ₀unif : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun r : ℝ =>
      ⨆ s ≤ t, ‖compensatedJumpSum (η ω) (levyIntensity ν)
        (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) s - Z₀ s ω‖ₑ) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun k : ℕ => compensatedJumpSum (η ω) (levyIntensity ν)
      (jumpsAbove (EuclideanSpace ℝ (Fin d)) (1 / ((k : ℝ) + 1))) t) atTop (𝓝 (Z₀ t ω)) := by
  let rho : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hrho0 : ∀ k, 0 < rho k := fun k => by positivity
  have hrho_tend : Tendsto rho atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hrho0⟩
    have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact hzero
  filter_upwards [hZ₀unif] with ω hω t
  have hzero : Tendsto (fun k => ‖compensatedJumpSum (η ω) (levyIntensity ν)
      (jumpsAbove (EuclideanSpace ℝ (Fin d)) (rho k)) t - Z₀ t ω‖ₑ) atTop (𝓝 0) := by
    have hsup := (hω t).comp hrho_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun k => ?_)
    exact le_iSup₂ (f := fun s (_ : s ≤ t) => ‖compensatedJumpSum (η ω) (levyIntensity ν)
      (jumpsAbove (EuclideanSpace ℝ (Fin d)) (rho k)) s - Z₀ s ω‖ₑ) t le_rfl
  rw [tendsto_iff_edist_tendsto_0]
  simpa [rho, edist_eq_enorm_sub] using hzero

/-- Adding deterministic constants to a family of random variables does not affect independence. -/
private lemma iIndepFun_add_const {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [AddCommGroup E] [MeasurableAdd E]
    {P : Measure Ω} {U : ι → Ω → E} (c : ι → E) :
    iIndepFun (fun i ω => U i ω + c i) P ↔ iIndepFun U P := by
  have hpre1 : ∀ (i : ι) (A : Set E), MeasurableSet A →
      MeasurableSet ((fun y : E => -c i + y) ⁻¹' A) := fun i A hA =>
    (measurable_const_add (-c i)) hA
  have hpre2 : ∀ (i : ι) (A : Set E), MeasurableSet A →
      MeasurableSet ((fun y : E => y + c i) ⁻¹' A) := fun i A hA =>
    (measurable_add_const (c i)) hA
  constructor
  · intro h
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
    intro S sets hsets
    let sets' : ∀ i, Set E := fun i => (fun y : E => -c i + y) ⁻¹' sets i
    have hsets' : ∀ i, i ∈ S → MeasurableSet (sets' i) := fun i _ => hpre1 i _ (hsets i ‹_›)
    have hh := h S (sets := sets') hsets'
    have hpre : ∀ i, (fun ω => U i ω + c i) ⁻¹' sets' i = U i ⁻¹' sets i := by
      intro i
      ext ω
      simp only [Set.mem_preimage, sets']
      have heq : -c i + (U i ω + c i) = U i ω := by abel
      rw [heq]
    simpa [hpre] using hh
  · intro h
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
    intro S sets hsets
    let sets' : ∀ i, Set E := fun i => (fun y : E => y + c i) ⁻¹' sets i
    have hsets' : ∀ i, i ∈ S → MeasurableSet (sets' i) := fun i _ => hpre2 i _ (hsets i ‹_›)
    have hh := h S (sets := sets') hsets'
    have hpre : ∀ i, U i ⁻¹' sets' i = (fun ω => U i ω + c i) ⁻¹' sets i := fun i => rfl
    simpa [hpre] using hh

/-- [kallenberg2021], Theorem 16.2: a process with a Lévy–Itô representation is a Lévy process. -/
theorem isLevyProcess_of_isLevyItoRepresentation {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d)} {σ : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (h : IsLevyItoRepresentation X b σ ν B η P) :
    IsLevyProcess X P := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := levyIntensity ν
  have hrep := h
  obtain ⟨hν, hB, hη, hindep, Z, hZint, hXeq⟩ := h
  obtain ⟨Z₀, hZ₀m, hZ₀c, hZ₀int, hZ₀unif⟩ := exists_isCompensatedJumpIntegral_levy hν hη
  let Y₀ : ℝ≥0 → Ω → E := fun t ω => Matrix.toEuclideanLin σ (B t ω) + Z₀ t ω
  let X₀ : ℝ≥0 → Ω → E := fun t ω => (t : ℝ) • b + Y₀ t ω
  have hZeq : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z₀ t ω :=
    ae_all_eq_isCompensatedJumpIntegral_levy hν hη hZint hZ₀int hZ₀c
  have hXeq₀ : ∀ᵐ ω ∂P, ∀ t, X t ω = X₀ t ω := by
    filter_upwards [hXeq, hZeq] with ω hω hZω t
    rw [hω t, hZω t]
    simp [X₀, Y₀, add_assoc]
  have hY₀m : ∀ t, AEMeasurable (Y₀ t) P := by
    intro t
    have hlin : Measurable fun v : E => Matrix.toEuclideanLin σ v :=
      (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.measurable
    exact (hlin.comp_aemeasurable (aemeasurable_of_isBrownianVec hB t)).add (hZ₀m t).aemeasurable
  have hX₀m : ∀ t, AEMeasurable (X₀ t) P := fun t =>
    aemeasurable_const.add (hY₀m t)
  have hXm : ∀ t, AEMeasurable (X t) P := fun t =>
    (hX₀m t).congr (hXeq₀.mono fun ω hω => (hω t).symm)
  have hBcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 => B t ω := by
    filter_upwards [ae_all_iff.2 fun i : Fin d => (hB.isBrownianReal i).cont] with ω hω
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hω)
  -- almost sure convergence of the elementary compensated sums along `1 / (k + 1)`
  let rho : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hrho0 : ∀ k, 0 < rho k := fun k => by positivity
  have hrho1 : ∀ k, rho k ≤ 1 := fun k => by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa [rho] using one_div_le_one_div_of_le zero_lt_one hk
  have hSlim : ∀ᵐ ω ∂P, ∀ u, Tendsto (fun k => compensatedJumpSum (η ω) μ
      (jumpsAbove E (rho k)) u) atTop (𝓝 (Z₀ u ω)) := by
    have hseq := ae_tendsto_compensatedJumpSum_to_Z₀ (ν := ν) (η := η) (Z₀ := Z₀) hZ₀unif
    simpa [rho, μ] using hseq
  let W : ℕ → ℝ≥0 → Ω → E := fun k u ω =>
    Matrix.toEuclideanLin σ (B u ω) +
      compensatedJumpSum (η ω) μ (jumpsAbove E (rho k)) u
  have hWlim : ∀ᵐ ω ∂P, ∀ u, Tendsto (fun k => W k u ω) atTop (𝓝 (Y₀ u ω)) := by
    filter_upwards [hSlim] with ω hω u
    have hconstσ : Tendsto (fun _ : ℕ => Matrix.toEuclideanLin σ (B u ω))
        atTop (𝓝 (Matrix.toEuclideanLin σ (B u ω))) := tendsto_const_nhds
    exact hconstσ.add (hω u)
  -- independence of increments of `Y₀`
  have hY₀indep : HasIndepIncrements Y₀ P := by
    intro n t ht
    let Xk : ℕ → Fin n → Ω → E := fun k i ω =>
      W k (t i.succ) ω - W k (t i.castSucc) ω
    let Y : Fin n → Ω → E := fun i ω => Y₀ (t i.succ) ω - Y₀ (t i.castSucc) ω
    have hX : ∀ k, iIndepFun (Xk k) P := fun k =>
      (hasIndepIncrements_sum_compensatedJumpSum_fixed hν hB hη hindep (hrho0 k) (hrho1 k)) n t ht
    have hXm' : ∀ k (i : Fin n), AEMeasurable (Xk k i) P := by
      intro k i
      have hWm : ∀ u, AEMeasurable (W k u) P := fun u => by
        have hlin : Measurable fun v : E => Matrix.toEuclideanLin σ v :=
          (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.measurable
        have h1 : AEMeasurable (fun ω => Matrix.toEuclideanLin σ (B u ω)) P :=
          hlin.comp_aemeasurable (aemeasurable_of_isBrownianVec hB u)
        have h2 : Measurable fun ω => compensatedJumpSum (η ω) μ (jumpsAbove E (rho k)) u :=
          (measurable_compensatedJumpSum _ (measurableSet_jumpsAbove _ (rho k)) u).comp hη.measurable
        exact h1.add h2.aemeasurable
      exact (hWm (t i.succ)).sub (hWm (t i.castSucc))
    have hYm' : ∀ i : Fin n, AEMeasurable (Y i) P := fun i =>
      (hY₀m (t i.succ)).sub (hY₀m (t i.castSucc))
    have hlim : ∀ᵐ ω ∂P, ∀ i : Fin n, Tendsto (fun k => Xk k i ω) atTop (𝓝 (Y i ω)) := by
      filter_upwards [hWlim] with ω hω i
      exact (hω (t i.succ)).sub (hω (t i.castSucc))
    exact iIndepFun_of_tendsto_ae (ι := Fin n) hX hXm' hYm' hlim
  -- stationarity of increments of `Y₀`
  have hY₀stat : HasStationaryIncrements Y₀ P := by
    intro s t hst
    have hWstat : ∀ k : ℕ, IdentDistrib (fun ω => W k (s + hst) ω - W k s ω)
        (fun ω => W k (t + hst) ω - W k t ω) P P := fun k =>
      hasStationaryIncrements_sum_compensatedJumpSum_fixed hν hB hη hindep (hrho0 k) (hrho1 k) s t hst
    have hlim1 : ∀ᵐ ω ∂P, Tendsto (fun k => W k (s + hst) ω - W k s ω) atTop
        (𝓝 (Y₀ (s + hst) ω - Y₀ s ω)) := by
      filter_upwards [hWlim] with ω hω
      exact (hω (s + hst)).sub (hω s)
    have hlim2 : ∀ᵐ ω ∂P, Tendsto (fun k => W k (t + hst) ω - W k t ω) atTop
        (𝓝 (Y₀ (t + hst) ω - Y₀ t ω)) := by
      filter_upwards [hWlim] with ω hω
      exact (hω (t + hst)).sub (hω t)
    exact identDistrib_of_tendsto_ae hWstat hlim1 hlim2
  -- add the deterministic drift
  have hX₀indep : HasIndepIncrements X₀ P := by
    intro n t ht
    let c : Fin n → E := fun i => ((t i.succ : ℝ) - (t i.castSucc : ℝ)) • b
    have hshift : (fun i ω => X₀ (t i.succ) ω - X₀ (t i.castSucc) ω) =
        fun i ω => (fun j ω => Y₀ (t j.succ) ω - Y₀ (t j.castSucc) ω) i ω + c i := by
      funext i ω
      simp only [X₀, c]
      rw [sub_smul]
      abel
    rw [hshift]
    exact (iIndepFun_add_const c).2 (hY₀indep n t ht)
  have hX₀stat : HasStationaryIncrements X₀ P := by
    intro s t hst
    have hY := hY₀stat s t hst
    have hc1 : ((s + hst : ℝ≥0) : ℝ) - (s : ℝ) = (hst : ℝ) := by push_cast; ring
    have hc2 : ((t + hst : ℝ≥0) : ℝ) - (t : ℝ) = (hst : ℝ) := by push_cast; ring
    have hshift1 : (fun ω => X₀ (s + hst) ω - X₀ s ω) =
        fun ω => (Y₀ (s + hst) ω - Y₀ s ω) + (hst : ℝ) • b := by
      funext ω
      simp only [X₀]
      rw [← hc1, sub_smul]
      abel
    have hshift2 : (fun ω => X₀ (t + hst) ω - X₀ t ω) =
        fun ω => (Y₀ (t + hst) ω - Y₀ t ω) + (hst : ℝ) • b := by
      funext ω
      simp only [X₀]
      rw [← hc2, sub_smul]
      abel
    rw [hshift1, hshift2]
    exact hY.add_const ((hst : ℝ) • b)
  -- transfer to `X`
  have hstatX : HasStationaryIncrements X P := by
    intro s t hst
    have h1 : (fun ω => X (s + hst) ω - X s ω) =ᵐ[P]
        fun ω => X₀ (s + hst) ω - X₀ s ω := by
      filter_upwards [hXeq₀] with ω hω
      rw [hω (s + hst), hω s]
    have h2 : (fun ω => X (t + hst) ω - X t ω) =ᵐ[P]
        fun ω => X₀ (t + hst) ω - X₀ t ω := by
      filter_upwards [hXeq₀] with ω hω
      rw [hω (t + hst), hω t]
    have h0 := hX₀stat s t hst
    refine ⟨h0.aemeasurable_fst.congr h1.symm, h0.aemeasurable_snd.congr h2.symm, ?_⟩
    rw [Measure.map_congr h1, h0.map_eq, ← Measure.map_congr h2]
  have hindX : HasIndepIncrements X P := by
    intro n t ht
    have hY' : iIndepFun (fun (i : Fin n) (ω : Ω) =>
        X₀ (t i.succ) ω - X₀ (t i.castSucc) ω) P := hX₀indep n t ht
    refine (iIndepFun_congr (f := fun (i : Fin n) (ω : Ω) =>
      X₀ (t i.succ) ω - X₀ (t i.castSucc) ω) ?_).1 hY'
    intro i
    filter_upwards [hXeq₀] with ω hω
    rw [hω (t i.succ), hω (t i.castSucc)]
  -- initial value
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by
    have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := by
      filter_upwards [ae_all_iff.2 fun i : Fin d =>
        (hB.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
      ext i
      exact hω i
    have hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 0 := by
      have hbind : P.bind η = levyIntensity ν := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hη
      have hfix : (P.bind η).fixedSites = ∅ := by
        rw [hbind]
        exact (isJumpIntensity_levyIntensity hν).1
      have hZlim0 := ((isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix).1 hZint).2 0
      have hzero : (fun (r : ℝ) (ω : Ω) => compensatedJumpSum (η ω) (P.bind η)
          (jumpsAbove E r) 0) = fun _ _ => (0 : E) := by
        funext r ω
        simp [compensatedJumpSum, smallJumps, largeJumps]
      rw [hzero] at hZlim0
      have h0 : TendstoInMeasure P (fun _ : ℝ => fun _ : Ω => (0 : E)) (𝓝[>] (0 : ℝ))
          (fun _ => 0) :=
        tendstoInMeasure_of_ae_tendsto (l := 𝓝[>] (0 : ℝ))
          (Y := fun (_ : ℝ) (_ : Ω) => (0 : E)) (Z := fun _ => (0 : E))
          (fun _ => aemeasurable_const) (ae_of_all _ fun _ => tendsto_const_nhds)
      exact tendstoInMeasure_ae_unique hZlim0 h0
    filter_upwards [hXeq, hZeq, hB0, hZ0] with ω hω hZω hB0ω hZ0ω
    rw [hω 0]
    simp [hB0ω, hZ0ω]
  -- continuity in probability
  have hcont_prob : ∀ t : ℝ≥0, TendstoInMeasure P X (𝓝 t) (X t) := by
    intro t
    have hae := ae_eq_jumpMeasure_of_isLevyItoRepresentation hrep
    have hnoatom : ∀ᵐ ω ∂P, η ω ({t} ×ˢ Set.univ) = 0 :=
      Kallenberg.Internal.JumpProcess.ae_apply_eq_zero_of_isPoissonProcess hη
        ((measurableSet_singleton t).prod MeasurableSet.univ)
        (levyIntensity_singleton_prod hν t)
    have hcont_t : ∀ᵐ ω ∂P, Tendsto (fun s : ℝ≥0 => X s ω) (𝓝 t) (𝓝 (X t ω)) := by
      filter_upwards [hae, hnoatom] with ω hω hηω
      have hcad : IsCadlag fun s => X s ω := hω.1
      have hηeq : η ω = jumpMeasure X ω := hω.2
      have hpath : pathJump (fun s => X s ω) t = 0 := by
        rcases eq_or_ne t 0 with rfl | ht
        · exact pathJump_zero_eq _
        · by_contra hne
          have hBmeas : MeasurableSet (({t} : Set ℝ≥0) ×ˢ (Set.univ : Set (JumpVector E))) :=
            (measurableSet_singleton t).prod MeasurableSet.univ
          have hnonzero : jumpMeasure X ω ({t} ×ˢ Set.univ) ≠ 0 := by
            rw [jumpMeasure]
            exact (jumpPointMeasure_ne_zero_iff hcad hBmeas).2
              ⟨t, ⟨pathJump (fun s => X s ω) t, hne⟩, pos_iff_ne_zero.2 ht, rfl, rfl, trivial⟩
          rw [← hηeq] at hnonzero
          exact hnonzero hηω
      have hleft : Function.leftLim (fun s => X s ω) t = X t ω := by
        rcases eq_or_ne t 0 with rfl | ht
        · exact leftLim_eq_of_isBot fun b => bot_le
        · exact (sub_eq_zero.1 (by simpa [pathJump] using hpath)).symm
      have h1 := hcad.tendsto_nhdsLT_leftLim t
      rw [hleft] at h1
      exact continuousAt_iff_continuous_left'_right'.2 ⟨h1, hcad.isRightContinuous t⟩
    exact tendstoInMeasure_of_ae_tendsto hXm hcont_t
  exact ⟨hX0, hstatX, hindX, hcont_prob⟩

/-! ### Transfer of distributions and independence along a measure-preserving map -/

/-- Identical distribution can be pulled back along a measure-preserving map. -/
private lemma identDistrib_of_comp_measurePreserving {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] {P : Measure Ω} {P' : Measure Ω'} {f : Ω' → Ω}
    (hf : MeasurePreserving f P' P) {g₁ g₂ : Ω → E}
    (hg₁ : AEMeasurable g₁ P) (hg₂ : AEMeasurable g₂ P)
    (h : IdentDistrib (fun ω' => g₁ (f ω')) (fun ω' => g₂ (f ω')) P' P') :
    IdentDistrib g₁ g₂ P P := by
  have hP : P'.map f = P := hf.map_eq
  have hg₁map : AEMeasurable g₁ (P'.map f) := by rwa [hP]
  have hg₂map : AEMeasurable g₂ (P'.map f) := by rwa [hP]
  refine ⟨hg₁, hg₂, ?_⟩
  calc
    P.map g₁ = (P'.map f).map g₁ := by rw [hP]
    _ = P'.map (g₁ ∘ f) := hg₁map.map_map_of_aemeasurable hf.measurable.aemeasurable
    _ = P'.map (g₂ ∘ f) := h.map_eq
    _ = (P'.map f).map g₂ := (hg₂map.map_map_of_aemeasurable hf.measurable.aemeasurable).symm
    _ = P.map g₂ := by rw [hP]

/-- Independence of a finite family can be pulled back along a measure-preserving map. -/
private lemma iIndepFun_of_comp_measurePreserving {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} {f : Ω' → Ω}
    (hf : MeasurePreserving f P' P) [Fintype ι] {β : ι → Type*}
    {mβ : ∀ i, MeasurableSpace (β i)} {g : (i : ι) → Ω → β i}
    (hg : ∀ i, AEMeasurable (g i) P)
    (h : iIndepFun (fun i ω' => g i (f ω')) P') :
    iIndepFun g P := by
  have hP : P'.map f = P := hf.map_eq
  have : IsProbabilityMeasure P' := by
    refine ⟨?_⟩
    have h1 : (P'.map f) Set.univ = P Set.univ := by rw [hP]
    rw [Measure.map_apply hf.measurable MeasurableSet.univ] at h1
    simpa using h1
  have hg_clean : ∀ i, AEMeasurable (fun ω' => g i (f ω')) P' := fun i => by
    have : AEMeasurable (g i) (P'.map f) := by
      rw [hP]
      exact hg i
    exact this.comp_aemeasurable hf.measurable.aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hg]
  have hgmap : ∀ i, AEMeasurable (g i) (P'.map f) := fun i => by
    rw [hP]
    exact hg i
  have hgpimap : AEMeasurable (fun x i => g i x) (P'.map f) := by
    have : AEMeasurable (fun x i => g i x) P := aemeasurable_pi_iff.2 hg
    rw [hP]
    exact this
  have hpi := (iIndepFun_iff_map_fun_eq_pi_map hg_clean).1 h
  calc
    P.map (fun ω i => g i ω) = (P'.map f).map (fun x i => g i x) := by rw [hP]
    _ = P'.map ((fun x i => g i x) ∘ f) := hgpimap.map_map_of_aemeasurable hf.measurable.aemeasurable
    _ = P'.map (fun ω' i => g i (f ω')) := rfl
    _ = Measure.pi (fun i => P'.map (fun ω' => g i (f ω'))) := hpi
    _ = Measure.pi (fun i => P.map (g i)) := by
      congr 1
      funext i
      calc
        P'.map (fun ω' => g i (f ω')) = (P'.map f).map (g i) :=
          ((hgmap i).map_map_of_aemeasurable hf.measurable.aemeasurable).symm
        _ = P.map (g i) := by rw [hP]

/-- Convergence in measure of measurable functions of a random element transfers when the joint law
of that element and the limit is fixed. -/
private lemma tendstoInMeasure_of_identDistrib_joint {Ω Ω' ι E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace F]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {l : Filter ι} {f : ι → F → E} {η : Ω → F} {η' : Ω' → F} {Z : Ω → E} {Z' : Ω' → E}
    (hf : ∀ i, Measurable (f i))
    (h : IdentDistrib (fun ω ↦ (Z ω, η ω)) (fun ω ↦ (Z' ω, η' ω)) P P')
    (hlim : TendstoInMeasure P' (fun i ω ↦ f i (η' ω)) l Z') :
    TendstoInMeasure P (fun i ω ↦ f i (η ω)) l Z := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hlim ⊢
  intro ε hε
  have hdist (i : ι) : IdentDistrib (fun ω ↦ dist (f i (η ω)) (Z ω))
      (fun ω ↦ dist (f i (η' ω)) (Z' ω)) P P' :=
    h.comp (((hf i).comp measurable_snd).dist measurable_fst)
  have heq (i : ι) : P.real {ω | ε ≤ dist (f i (η ω)) (Z ω)} =
      P'.real {ω | ε ≤ dist (f i (η' ω)) (Z' ω)} := by
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ.real (Set.Ici ε)) (hdist i).map_eq
    simp only [measureReal_def] at hmap
    rw [Measure.map_apply_of_aemeasurable (hdist i).aemeasurable_fst measurableSet_Ici,
      Measure.map_apply_of_aemeasurable (hdist i).aemeasurable_snd measurableSet_Ici] at hmap
    exact hmap
  simp_rw [heq]
  exact hlim ε hε

/-- A process with continuous paths and the path law of a Brownian motion is a Brownian motion. -/
private lemma isBrownianVec_of_identDistrib_path {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hY : IsBrownianVec Y P')
    (h : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P') : IsBrownianVec X P := by
  refine Kallenberg.Internal.Brownian.isBrownianVec_iff.2 ⟨?_, ?_, .of_forall hXc⟩
  · intro n t ht
    let g : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → Fin n → EuclideanSpace ℝ (Fin d) :=
      fun x i ↦ x (t i.succ) - x (t i.castSucc)
    have hg : Measurable g := measurable_pi_iff.2 fun i ↦
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hXm : ∀ i : Fin n, AEMeasurable (fun ω ↦ X (t i.succ) ω - X (t i.castSucc) ω) P := fun i ↦
      (h.comp ((measurable_pi_apply (t i.succ)).sub (measurable_pi_apply (t i.castSucc)))).aemeasurable_fst
    refine (iIndepFun_iff_map_fun_eq_pi_map hXm).2 ?_
    have hvec := h.comp hg
    have hYm : ∀ i : Fin n, AEMeasurable (fun ω ↦ Y (t i.succ) ω - Y (t i.castSucc) ω) P' := fun i ↦
      (h.comp ((measurable_pi_apply (t i.succ)).sub (measurable_pi_apply (t i.castSucc)))).aemeasurable_snd
    have hYmap := (iIndepFun_iff_map_fun_eq_pi_map hYm).1
      ((Kallenberg.Internal.Brownian.hasIndepIncrements_of_isBrownianVec hY) n t ht)
    refine hvec.map_eq.trans (hYmap.trans ?_)
    congr 1
    funext i
    exact (h.comp ((measurable_pi_apply i).comp hg)).map_eq.symm
  · intro t
    have ht := h.comp (measurable_pi_apply t)
    exact ⟨ht.aemeasurable_fst,
      ht.map_eq.trans (Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hY t).map_eq⟩

/-- The model for a characteristic triple, with measurable Brownian evaluations and continuous
Brownian paths. -/
private lemma exists_model_continuous {d : ℕ} (T : LevyTriple d)
    (σ : Matrix (Fin d) (Fin d) ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧ (∀ t, Measurable (B t)) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsLevyItoRepresentation X T.drift σ T.levy B η P := by
  let E := EuclideanSpace ℝ (Fin d)
  have hdata := isJumpIntensity_levyIntensity T.isLevyMeasure
  obtain ⟨hfix, hbf, hjump⟩ := hdata
  let : (levyIntensity T.levy).IsBoundedlyFinite := hbf
  have : SigmaFinite (levyIntensity T.levy) := Measure.sigmaFinite_of_isBoundedlyFinite _
  obtain ⟨Ω₁, m₁, P₁, η, hP₁, hη⟩ := Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess (levyIntensity T.levy)
  obtain ⟨Ω₂, m₂, P₂, B, hP₂, hBm, hB0, hBc, hB⟩ :=
    Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
  let P : Measure (Ω₁ × Ω₂) := P₁.prod P₂
  let η' : Ω₁ × Ω₂ → Measure (ℝ≥0 × JumpVector E) := fun ω ↦ η ω.1
  let B' : ℝ≥0 → Ω₁ × Ω₂ → E := fun t ω ↦ B t ω.2
  have hP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (P₁.prod P₂))
  obtain ⟨Z, hZm, hZc, hZint, hZunif⟩ := exists_isCompensatedJumpIntegral_levy T.isLevyMeasure hη
  let Z' : ℝ≥0 → Ω₁ × Ω₂ → E := fun t ω ↦ Z t ω.1
  let X : ℝ≥0 → Ω₁ × Ω₂ → E := fun t ω ↦
    (t : ℝ) • T.drift + Matrix.toEuclideanLin σ (B' t ω) + Z' t ω
  have hηP : IsPoissonProcess η' (levyIntensity T.levy) P := isPoissonProcess_comp_fst hη
  have hB' : IsBrownianVec B' P := isBrownianVec_comp_snd hBm hB
  have hBpath_meas : Measurable fun e : Ω₂ => fun t : ℝ≥0 => B t e := measurable_pi_iff.2 hBm
  have hind : IndepFun (fun ω : Ω₁ × Ω₂ => fun t : ℝ≥0 => B' t ω) η' P :=
    (indepFun_prod (X := η) (Y := fun e : Ω₂ => fun t : ℝ≥0 => B t e)
      hη.measurable hBpath_meas).symm
  have hbind' : P.bind η' = levyIntensity T.levy := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hηP
  have hbind₁ : P₁.bind η = levyIntensity T.levy := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hη
  have hfixP : (P.bind η').fixedSites = ∅ := by rw [hbind']; exact hfix
  have hfix₁ : (P₁.bind η).fixedSites = ∅ := by rw [hbind₁]; exact hfix
  have hZ'int : IsCompensatedJumpIntegral Z' η' P := by
    rw [isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfixP]
    refine ⟨.of_forall fun ω => hZc ω.1, fun t => ?_⟩
    have hZ1 := (isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix₁).1 hZint
    have hlim1 := hZ1.2 t
    have hfeq : (fun r : ℝ => fun ω : Ω₁ × Ω₂ =>
        compensatedJumpSum (η' ω) (P.bind η') (jumpsAbove E r) t) =
        fun r => fun ω : Ω₁ × Ω₂ =>
          compensatedJumpSum (η ω.1) (P₁.bind η) (jumpsAbove E r) t := by
      funext r ω
      rw [hbind', hbind₁]
    rw [hfeq]
    have htrans := tendstoInMeasure_comp_measurePreserving
      (measurePreserving_fst (μ := P₁) (ν := P₂))
      (f := fun r ω => compensatedJumpSum (η ω) (P₁.bind η) (jumpsAbove E r) t)
      (F := Z t)
      (fun r => by
        rw [hbind₁]
        exact (measurable_compensatedJumpSum _ (measurableSet_jumpsAbove _ r) t).comp hη.measurable)
      (hZm t) (by simpa only [hbind₁] using hlim1)
    simpa [Z'] using htrans
  have hXm : ∀ t, Measurable (X t) := by
    intro t
    have hlin : Measurable fun v : E => Matrix.toEuclideanLin σ v :=
      (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.measurable
    exact (measurable_const.add (hlin.comp ((hBm t).comp measurable_snd))).add
      ((hZm t).comp measurable_fst)
  refine ⟨Ω₁ × Ω₂, inferInstance, P, X, B', η', hP, hXm,
    fun t => (hBm t).comp measurable_snd, fun ω => hBc ω.2, ?_⟩
  exact
    { isLevyMeasure := T.isLevyMeasure
      isBrownianVec := hB'
      isPoissonProcess := hηP
      indepFun := hind
      ae_eq := ⟨Z', hZ'int, .of_forall fun ω t => rfl⟩ }

/-- The left-to-right direction of Theorem 16.2: a process carried by a Lévy–Itô representation on
an extension has stationary, independent increments. -/
private lemma hasStationaryIndepIncrements_of_exists_isLevyItoRepresentation {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXY : IsVersion P X Y)
    {Ω' : Type u} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {π : Ω' → Ω}
    {b : EuclideanSpace ℝ (Fin d)} {σ : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    {η : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hP' : IsProbabilityMeasure P') (hπ : MeasurePreserving π P' P)
    (hrep : IsLevyItoRepresentation (fun t ω ↦ Y t (π ω)) b σ ν B η P') :
    HasStationaryIncrements X P ∧ HasIndepIncrements X P := by
  let W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) := fun t ω => Y t (π ω)
  have hWlevy : IsLevyProcess W P' :=
    isLevyProcess_of_isLevyItoRepresentation hrep
  have hYm : ∀ t, AEMeasurable (Y t) P := fun t => (hXm t).congr (hXY t)
  have hYstat : HasStationaryIncrements Y P := by
    intro s t h
    have hW := hWlevy.hasStationaryIncrements s t h
    have hcomp : IdentDistrib (fun ω' : Ω' => Y (s + h) (π ω') - Y s (π ω'))
        (fun ω' : Ω' => Y (t + h) (π ω') - Y t (π ω')) P' P' := hW
    exact identDistrib_of_comp_measurePreserving hπ
      ((hYm (s + h)).sub (hYm s)) ((hYm (t + h)).sub (hYm t)) hcomp
  have hYindep : HasIndepIncrements Y P := by
    intro n t ht
    have hW := hWlevy.hasIndepIncrements n t ht
    have hcomp : iIndepFun (fun (i : Fin n) (ω' : Ω') =>
        Y (t i.succ) (π ω') - Y (t i.castSucc) (π ω')) P' := hW
    exact iIndepFun_of_comp_measurePreserving hπ
      (fun i => (hYm (t i.succ)).sub (hYm (t i.castSucc))) hcomp
  have hstatX : HasStationaryIncrements X P := by
    intro s t h
    have h1 : (fun ω => X (s + h) ω - X s ω) =ᵐ[P]
        fun ω => Y (s + h) ω - Y s ω := by
      filter_upwards [hXY (s + h), hXY s] with ω h1 h2
      rw [h1, h2]
    have h2 : (fun ω => X (t + h) ω - X t ω) =ᵐ[P]
        fun ω => Y (t + h) ω - Y t ω := by
      filter_upwards [hXY (t + h), hXY t] with ω h1 h2
      rw [h1, h2]
    have h0 := hYstat s t h
    refine ⟨h0.aemeasurable_fst.congr h1.symm, h0.aemeasurable_snd.congr h2.symm, ?_⟩
    rw [Measure.map_congr h1, h0.map_eq, ← Measure.map_congr h2]
  have hindX : HasIndepIncrements X P := by
    intro n t ht
    have hY' : iIndepFun (fun (i : Fin n) (ω : Ω) =>
        Y (t i.succ) ω - Y (t i.castSucc) ω) P := hYindep n t ht
    refine (iIndepFun_congr (f := fun (i : Fin n) (ω : Ω) =>
      Y (t i.succ) ω - Y (t i.castSucc) ω) ?_).1 hY'
    intro i
    filter_upwards [hXY (t i.succ), hXY (t i.castSucc)] with ω h1 h2
    rw [h1, h2]
  exact ⟨hstatX, hindX⟩

/-- [kallenberg2021], Theorem 16.2 (Lévy, Itô): let `X` be a process in `ℝᵈ`, continuous in
probability, with `X_0 = 0`. Then `X` has stationary, independent increments iff it has a version
`Y` with almost surely right-continuous paths with left limits, that has the representation of
`IsLevyItoRepresentation`. The version is on the given space. The Brownian motion of the
representation is on an extension of it, since `X` may have no Gaussian part. -/
theorem hasStationaryIndepIncrements_iff_exists_isLevyItoRepresentation {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (hcont : IsContinuousInProbability X P) (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    HasStationaryIncrements X P ∧ HasIndepIncrements X P ↔
      ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsVersion P X Y ∧
        (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧
        ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
          (b : EuclideanSpace ℝ (Fin d)) (σ : Matrix (Fin d) (Fin d) ℝ)
          (ν : Measure (EuclideanSpace ℝ (Fin d)))
          (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d))
          (η : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))),
          IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
            IsLevyItoRepresentation (fun t ω ↦ Y t (π ω)) b σ ν B η P' := by
  let E := EuclideanSpace ℝ (Fin d)
  constructor
  · rintro ⟨hstat, hind⟩
    have hX : IsLevyProcess X P := ⟨hzero, hstat, hind, hcont⟩
    obtain ⟨Y, hYm, hXY, hYc⟩ := exists_isCadlag_version_of_hasIndepIncrements hXm hind
      ((isLevyProcess_iff_and_isCadlagInProbability_of_isContinuousInProbability hXm).2 hcont)
    have hY : IsLevyProcess Y P := isLevyProcess_of_isVersion hX hXY
    obtain ⟨T, hT, -⟩ := Kallenberg.Internal.Feller.IsLevyProcess_existsUnique_hasCharacteristics hY
    obtain ⟨σ, hσ⟩ := (exists_isLevyItoRepresentation T).1
    obtain ⟨Ω₀, m₀, P₀, X₀, B₀, η₀, hP₀, hX₀m, hB₀m, hB₀c, hrep₀⟩ :=
      exists_model_continuous T σ
    let _ : IsProbabilityMeasure P₀ := hP₀
    have hT₀ : HasCharacteristics (P₀.map (X₀ 1)) T :=
      hasCharacteristics_of_isLevyItoRepresentation hrep₀ hσ.symm rfl rfl
    have hone : IdentDistrib (Y 1) (X₀ 1) P P₀ := by
      refine ⟨(hYm 1).aemeasurable, (hX₀m 1).aemeasurable, ?_⟩
      apply Measure.ext_of_charFun
      funext u
      rw [ProbabilityTheory.HasCharacteristics.charFun_eq hT u,
        ProbabilityTheory.HasCharacteristics.charFun_eq hT₀ u]
    have hlaw : IdentDistrib (fun ω t ↦ Y t ω) (fun ω t ↦ X₀ t ω) P P₀ :=
      identDistrib_of_isLevyProcess_of_identDistrib_one hYm hY hX₀m
        (isLevyProcess_of_isLevyItoRepresentation hrep₀) hone
    let Cpath : Ω₀ → C(ℝ≥0, E) := fun ω ↦ ⟨fun t ↦ B₀ t ω, hB₀c ω⟩
    have hCpath : Measurable Cpath := ContinuousMap.measurable_iff_eval.2 hB₀m
    obtain ⟨Ω', m', P', π, C', hP', hπ, hπsurj, hC'm, hjoint, -⟩ :=
      Kallenberg.exists_extension_transfer (P := P) (Ω₀ := Ω₀) (P₀ := P₀)
        (S := ℝ≥0 → E) (T := C(ℝ≥0, E)) (U := Unit)
        (ξ := fun ω t ↦ X₀ t ω) (η := Cpath) (ξ' := fun ω t ↦ Y t ω)
        (ζ := fun _ : Ω ↦ ()) (measurable_pi_iff.2 hX₀m) hCpath
        (measurable_pi_iff.2 hYm) measurable_const hlaw
    let _ : IsProbabilityMeasure P' := hP'
    let W : ℝ≥0 → Ω' → E := fun t ω ↦ Y t (π ω)
    let B : ℝ≥0 → Ω' → E := fun t ω ↦ C' ω t
    have hBm : ∀ t, Measurable (B t) := fun t ↦ (ContinuousMap.measurable_eval t).comp hC'm
    have hBc : ∀ ω, Continuous fun t ↦ B t ω := fun ω ↦ (C' ω).continuous
    obtain ⟨J, hJm, -, hJc, -⟩ := exists_measurable_jumpFunctional E
    let η : Ω' → Measure (ℝ≥0 × JumpVector E) := fun ω ↦ J fun t ↦ W t ω
    have hηm : Measurable η := hJm.comp (measurable_pi_iff.2 fun t ↦ (hYm t).comp hπ.measurable)
    let F : (ℝ≥0 → E) × C(ℝ≥0, E) →
        ((ℝ≥0 → E) × (ℝ≥0 → E)) × Measure (ℝ≥0 × JumpVector E) := fun q ↦
      ((q.1, fun t ↦ q.2 t), J q.1)
    have hF : Measurable F := by
      refine (measurable_fst.prodMk ?_).prodMk (hJm.comp measurable_fst)
      exact measurable_pi_iff.2 fun t ↦ (ContinuousMap.measurable_eval t).comp measurable_snd
    have htripleJ : IdentDistrib (fun ω ↦ (((fun t ↦ W t ω), fun t ↦ B t ω), η ω))
        (fun ω ↦ (((fun t ↦ X₀ t ω), fun t ↦ B₀ t ω), J fun t ↦ X₀ t ω)) P' P₀ :=
      hjoint.comp hF
    have hJ₀ : ∀ᵐ ω ∂P₀, J (fun t ↦ X₀ t ω) = η₀ ω := by
      filter_upwards [ae_eq_jumpMeasure_of_isLevyItoRepresentation hrep₀] with ω hω
      rw [hJc _ hω.1, hω.2, jumpMeasure]
    have htriple : IdentDistrib (fun ω ↦ (((fun t ↦ W t ω), fun t ↦ B t ω), η ω))
        (fun ω ↦ (((fun t ↦ X₀ t ω), fun t ↦ B₀ t ω), η₀ ω)) P' P₀ := by
      refine htripleJ.trans (IdentDistrib.of_ae_eq htripleJ.aemeasurable_snd ?_)
      filter_upwards [hJ₀] with ω hω
      simp only [hω]
    have hBlaw : IdentDistrib (fun ω t ↦ B t ω) (fun ω t ↦ B₀ t ω) P' P₀ :=
      htriple.comp (measurable_snd.comp measurable_fst)
    have hB : IsBrownianVec B P' := isBrownianVec_of_identDistrib_path hBc hrep₀.isBrownianVec hBlaw
    have hηlaw : IdentDistrib η η₀ P' P₀ := htriple.comp measurable_snd
    have hη : IsPoissonProcess η (levyIntensity T.levy) P' :=
      Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hηm hηlaw hrep₀.isPoissonProcess
    have hpair : IdentDistrib (fun ω ↦ ((fun t ↦ B t ω), η ω))
        (fun ω ↦ ((fun t ↦ B₀ t ω), η₀ ω)) P' P₀ :=
      htriple.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hindep : IndepFun (fun ω t ↦ B t ω) η P' :=
      indepFun_of_identDistrib_pair hrep₀.indepFun hpair.symm
    let Z : ℝ≥0 → Ω' → E := fun t ω ↦
      W t ω - (t : ℝ) • T.drift - Matrix.toEuclideanLin σ (B t ω)
    let Z₀ : ℝ≥0 → Ω₀ → E := fun t ω ↦
      X₀ t ω - (t : ℝ) • T.drift - Matrix.toEuclideanLin σ (B₀ t ω)
    have hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω := by
      intro ω
      have hdrift : Continuous fun t : ℝ≥0 ↦ (t : ℝ) • T.drift :=
        continuous_subtype_val.smul continuous_const
      have hσB : Continuous fun t ↦ Matrix.toEuclideanLin σ (B t ω) :=
        (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.comp (hBc ω)
      exact ((hYc (π ω)).sub hdrift.isCadlag).sub hσB.isCadlag
    have hbind : P'.bind η = levyIntensity T.levy :=
      Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hη
    have hbind₀ : P₀.bind η₀ = levyIntensity T.levy :=
      Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hrep₀.isPoissonProcess
    have hfix : (P'.bind η).fixedSites = ∅ := by
      rw [hbind]
      exact (isJumpIntensity_levyIntensity T.isLevyMeasure).1
    have hfix₀ : (P₀.bind η₀).fixedSites = ∅ := by
      rw [hbind₀]
      exact (isJumpIntensity_levyIntensity T.isLevyMeasure).1
    obtain ⟨Zrep, hZrep, hXeq⟩ := hrep₀.ae_eq
    have hZint : IsCompensatedJumpIntegral Z η P' := by
      rw [isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix]
      refine ⟨.of_forall hZcad, fun t ↦ ?_⟩
      have hpairZ : IdentDistrib (fun ω ↦ (Z t ω, η ω)) (fun ω ↦ (Z₀ t ω, η₀ ω)) P' P₀ := by
        let G : ((ℝ≥0 → E) × (ℝ≥0 → E)) × Measure (ℝ≥0 × JumpVector E) →
            E × Measure (ℝ≥0 × JumpVector E) := fun q ↦
          (q.1.1 t - (t : ℝ) • T.drift - Matrix.toEuclideanLin σ (q.1.2 t), q.2)
        have hG : Measurable G := by
          refine ((measurable_pi_apply t).comp (measurable_fst.comp measurable_fst) |>.sub
            measurable_const |>.sub ?_).prodMk measurable_snd
          exact (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.measurable.comp
            ((measurable_pi_apply t).comp (measurable_snd.comp measurable_fst))
        exact htriple.comp hG
      have hZrepLim : TendstoInMeasure P₀ (fun (r : ℝ) ω ↦
          compensatedJumpSum (η₀ ω) (P₀.bind η₀) (jumpsAbove E r) t) (𝓝[>] 0) (Zrep t) :=
        ((isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix₀).1 hZrep).2 t
      have hZeq : Zrep t =ᵐ[P₀] Z₀ t := by
        filter_upwards [hXeq] with ω hω
        dsimp [Z₀]
        rw [hω t]
        abel
      have hlim₀ : TendstoInMeasure P₀ (fun (r : ℝ) ω ↦
          compensatedJumpSum (η₀ ω) (levyIntensity T.levy) (jumpsAbove E r) t) (𝓝[>] 0) (Z₀ t) := by
        rw [← hbind₀]
        exact hZrepLim.congr_right hZeq
      have hlim := tendstoInMeasure_of_identDistrib_joint
        (f := fun r ρ ↦ compensatedJumpSum ρ (levyIntensity T.levy) (jumpsAbove E r) t)
        (fun r ↦ measurable_compensatedJumpSum _ (measurableSet_jumpsAbove _ r) t) hpairZ hlim₀
      simpa only [hbind] using hlim
    have hrep : IsLevyItoRepresentation W T.drift σ T.levy B η P' :=
      { isLevyMeasure := T.isLevyMeasure
        isBrownianVec := hB
        isPoissonProcess := hη
        indepFun := hindep
        ae_eq := ⟨Z, hZint, .of_forall fun ω t ↦ by dsimp [Z]; abel⟩ }
    exact ⟨Y, hXY, .of_forall hYc, Ω', m', P', π, T.drift, σ, T.levy, B, η,
      hP', hπ, hπsurj, hrep⟩
  · rintro ⟨Y, hXY, -, Ω', m', P', π, b, σ, ν, B, η, hP', hπ, -, hrep⟩
    exact hasStationaryIndepIncrements_of_exists_isLevyItoRepresentation hXm hXY hP' hπ hrep

end Kallenberg.Internal.LevyProcesses
