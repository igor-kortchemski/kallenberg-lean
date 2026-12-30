/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CompensatedSmallJumps
public import Kallenberg.Internal.LevyProcesses.JumpIntegralChecks
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.LevyProcesses.OrthantLevyRepresentations
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure
public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Kallenberg.Internal.LevyProcesses.PoissonProcesses
public import Kallenberg.Internal.JumpProcess.Points

/-! # Existence of processes with a Lévy–Itô representation, and their jumps

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.LevyItoRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MatrixOrder

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-! ### Measurability of elementary jump sums and elementary path facts -/

/-- Convergence almost everywhere along `𝓝[>] 0` implies convergence in measure. -/
private lemma tendstoInMeasure_of_tendsto_ae_nhdsGT {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℝ → Ω → E} {g : Ω → E}
    (hf : ∀ r, Measurable (f r))
    (h : ∀ᵐ ω ∂P, Tendsto (fun r : ℝ => f r ω) (𝓝[>] (0 : ℝ)) (𝓝 (g ω))) :
    TendstoInMeasure P f (𝓝[>] (0 : ℝ)) g := by
  intro ε hε
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hu' : ∀ᵐ ω ∂P, Tendsto (fun n => f (u n) ω) atTop (𝓝 (g ω)) :=
    h.mono fun ω hω => hω.comp hu
  exact tendstoInMeasure_of_tendsto_ae (f := fun n => f (u n))
    (fun n => (hf (u n)).aestronglyMeasurable) hu' ε hε

/-! ### Existence of the compensated jump integral for a Lévy measure -/

/-- Step for [kallenberg2021], Theorem 16.2, from Proposition 16.4: for a Lévy measure `ν` and a
Poisson process `η` with intensity `levyIntensity ν`, there is a measurable process `Z` with
right-continuous paths with left limits, which is the compensated jump integral of `η`, and such
that the truncated compensated sums converge almost surely to `Z` uniformly on compact time
intervals. -/
theorem exists_isCompensatedJumpIntegral_levy {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η (levyIntensity ν) P) :
    ∃ Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, Measurable (Z t)) ∧
      (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ IsCompensatedJumpIntegral Z η P ∧
      ∀ᵐ ω ∂P, ∀ t, Tendsto (fun r : ℝ ↦
        ⨆ s ≤ t, ‖compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove _ r) s - Z s ω‖ₑ)
        (𝓝[>] 0) (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hdata := isJumpIntensity_levyIntensity hν
  obtain ⟨hfix, hbf, hjump⟩ := hdata
  have hbind : P.bind η = levyIntensity ν := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hη
  let : (levyIntensity ν).IsBoundedlyFinite := hbf
  have h2 : ∀ t : ℝ≥0,
      ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂levyIntensity ν < ∞ := by
    intro t
    have h := hjump.lintegral_lt_top t
    rwa [hfix, Set.sdiff_empty] at h
  have hη' : IsPoissonProcess η (levyIntensity ν) P := hη
  obtain ⟨Y, hYm, hYc, hYunif⟩ := exists_isCadlag_tendsto_iSup_compensatedJumpSum hη' hbf h2
  obtain ⟨Z, hZm, hZc, hZY⟩ := exists_measurable_eq_of_aemeasurable_isCadlag hYm hYc
  have hfix' : (P.bind η).fixedSites = ∅ := by rw [hbind]; exact hfix
  have hZint : IsCompensatedJumpIntegral Z η P := by
    rw [isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix']
    refine ⟨.of_forall hZc, fun t => ?_⟩
    have hfeq : (fun r : ℝ => fun ω => compensatedJumpSum (η ω) (P.bind η) (jumpsAbove E r) t) =
        (fun r : ℝ => fun ω => compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove E r) t) := by
      funext r ω
      rw [hbind]
    rw [hfeq]
    refine tendstoInMeasure_of_tendsto_ae_nhdsGT ?_ ?_
    · intro r
      exact (measurable_compensatedJumpSum (jumpsAbove E r) (measurableSet_jumpsAbove E r) t).comp
        hη.measurable
    · filter_upwards [hYunif, hZY] with ω hunif hZYω
      have hbound : Tendsto (fun r : ℝ => ⨆ s ≤ t,
          ‖compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove E r) s - Z s ω‖ₑ)
          (𝓝[>] 0) (𝓝 0) := by
        refine hunif t |>.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        refine iSup_congr fun s => iSup_congr fun hs => ?_
        rw [hZYω s]
      have hzero : Tendsto (fun r : ℝ =>
          ‖compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove E r) t - Z t ω‖ₑ)
          (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
          (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun r => ?_)
        exact le_iSup₂ (f := fun s (_ : s ≤ t) =>
          ‖compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove E r) s - Z s ω‖ₑ) t le_rfl
      have hconv : Tendsto (fun r : ℝ =>
          compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove E r) t) (𝓝[>] 0) (𝓝 (Z t ω)) := by
        rw [tendsto_iff_edist_tendsto_0]
        simpa [edist_eq_enorm_sub] using hzero
      exact hconv
  refine ⟨Z, hZm, hZc, hZint, ?_⟩
  filter_upwards [hYunif, hZY] with ω hunif hZYω t
  refine hunif t |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact iSup_congr fun s => iSup_congr fun hs => by rw [hZYω s]

/-! ### Transfer of properties along measure-preserving maps and product extensions -/

/-! ### Existence of a process with a Lévy–Itô representation -/

/-- [kallenberg2021], Theorem 16.2, any choice may occur: every characteristic triple `(a, b, ν)` is
of the form `(σ σᵀ, b, ν)`, and for every such `σ` there is a process with a Lévy–Itô representation
with `b`, `σ` and `ν`. -/
theorem exists_isLevyItoRepresentation {d : ℕ} (T : LevyTriple d) :
    (∃ σ : Matrix (Fin d) (Fin d) ℝ, σ * σ.transpose = T.cov) ∧
      ∀ σ : Matrix (Fin d) (Fin d) ℝ, σ * σ.transpose = T.cov →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
          (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))), IsProbabilityMeasure P ∧
            (∀ t, Measurable (X t)) ∧ IsLevyItoRepresentation X T.drift σ T.levy B η P := by
  let E := EuclideanSpace ℝ (Fin d)
  have hpsd : ∃ σ : Matrix (Fin d) (Fin d) ℝ, σ * σ.transpose = T.cov := by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp T.posSemidef.nonneg
    refine ⟨B, ?_⟩
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hB
    exact hB.symm
  refine ⟨hpsd, ?_⟩
  intro σ _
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
  have hηP : IsPoissonProcess η' (levyIntensity T.levy) P :=
    isPoissonProcess_comp_fst hη
  have hB' : IsBrownianVec B' P := isBrownianVec_comp_snd hBm hB
  have hBpath_meas : Measurable fun e : Ω₂ => fun t : ℝ≥0 => B t e :=
    measurable_pi_iff.2 hBm
  have hind : IndepFun (fun ω : Ω₁ × Ω₂ => fun t : ℝ≥0 => B' t ω) η' P :=
    (indepFun_prod (X := η) (Y := fun e : Ω₂ => fun t : ℝ≥0 => B t e) hη.measurable hBpath_meas).symm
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
    have htrans := tendstoInMeasure_comp_measurePreserving (measurePreserving_fst (μ := P₁) (ν := P₂))
      (f := fun r ω => compensatedJumpSum (η ω) (P₁.bind η) (jumpsAbove E r) t)
      (F := Z t)
      (fun r => (measurable_compensatedJumpSum (μ := P₁.bind η) (jumpsAbove E r)
        (measurableSet_jumpsAbove E r) t).comp hη.measurable)
      (hZm t) hlim1
    simpa [Z'] using htrans
  have hXm : ∀ t, Measurable (X t) := by
    intro t
    have hlin : Measurable fun v : E => Matrix.toEuclideanLin σ v :=
      (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.measurable
    show Measurable fun ω : Ω₁ × Ω₂ =>
      (t : ℝ) • T.drift + Matrix.toEuclideanLin σ (B' t ω) + Z' t ω
    exact (measurable_const.add (hlin.comp ((hBm t).comp measurable_snd))).add
      ((hZm t).comp measurable_fst)
  refine ⟨Ω₁ × Ω₂, inferInstance, P, X, B', η', hP, hXm, ?_⟩
  exact
    { isLevyMeasure := T.isLevyMeasure
      isBrownianVec := hB'
      isPoissonProcess := hηP
      indepFun := hind
      ae_eq := ⟨Z', hZ'int, .of_forall fun ω t => rfl⟩ }

/-! ### Auxiliary facts for identifying jumps from the compensated integral -/

/-- At a time where the measure has no point, the integral over the fibre is zero. -/
private lemma integral_fibre_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E]
    {ρ : Measure (ℝ≥0 × JumpVector E)} {A : Set (ℝ≥0 × JumpVector E)}
    {s : ℝ≥0} (hzero : ρ ({s} ×ˢ Set.univ) = 0) :
    (∫ p in A ∩ {p : ℝ≥0 × JumpVector E | p.1 = s}, p.2.val ∂ρ) = 0 := by
  have hsub : A ∩ {p : ℝ≥0 × JumpVector E | p.1 = s} ⊆ ({s} ×ˢ Set.univ) := by
    intro p hp; exact ⟨hp.2, trivial⟩
  have hnull : ρ (A ∩ {p : ℝ≥0 × JumpVector E | p.1 = s}) = 0 :=
    le_antisymm ((measure_mono hsub).trans_eq hzero) bot_le
  have h0 : ρ.restrict (A ∩ {p : ℝ≥0 × JumpVector E | p.1 = s}) = 0 :=
    Measure.restrict_eq_zero.2 hnull
  simp [h0]

/-- At a time where the point measure has a unique point `(s, v)` and the jumps above `r` contain
this point, the integral over the fibre is `v`. -/
private lemma integral_fibre_eq_of_singleton_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E]
    {ρ : Measure (ℝ≥0 × JumpVector E)} (hpt : ρ.IsPointMeasure)
    {s : ℝ≥0} (hs : 0 < s) {v : JumpVector E} (hv : ρ {(s, v)} ≠ 0)
    (hle : ρ ({s} ×ˢ Set.univ) ≤ 1) {r : ℝ} (hr0 : 0 < r) (hrv : r < ‖v.val‖) :
    (∫ p in jumpsAbove E r ∩ {p : ℝ≥0 × JumpVector E | p.1 = s}, p.2.val ∂ρ) = v.val := by
  let A := jumpsAbove E r
  let B := A ∩ {p : ℝ≥0 × JumpVector E | p.1 = s}
  have hmeasA : MeasurableSet A := measurableSet_jumpsAbove E r
  have hBmeas : MeasurableSet B := hmeasA.inter (measurable_fst (measurableSet_singleton s))
  have hmeas_sing : MeasurableSet ({(s, v)} : Set (ℝ≥0 × JumpVector E)) :=
    measurableSet_singleton _
  obtain ⟨n, hn⟩ := hpt {(s, v)} hmeas_sing Bornology.isBounded_singleton
  have hsub_sing_fibre : ({(s, v)} : Set (ℝ≥0 × JumpVector E)) ⊆ ({s} ×ˢ Set.univ) := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨rfl, trivial⟩
  have hle1 : ρ {(s, v)} ≤ 1 := (measure_mono hsub_sing_fibre).trans hle
  have hnpos : n ≠ 0 := by
    intro hn0
    apply hv
    rw [hn, hn0]
    simp
  have hnle : n ≤ 1 := by
    rw [hn] at hle1
    exact_mod_cast hle1
  have hn1 : n = 1 := by omega
  have hsing1 : ρ {(s, v)} = 1 := by
    rw [hn, hn1]
    simp
  have hBmass : ρ B = 1 := by
    have hsub_sing_B : ({(s, v)} : Set (ℝ≥0 × JumpVector E)) ⊆ B := by
      intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨hrv, rfl⟩
    have hge : 1 ≤ ρ B := by
      have := measure_mono (μ := ρ) hsub_sing_B
      rwa [hsing1] at this
    have hleB : ρ B ≤ 1 :=
      (measure_mono (fun p hp => ⟨hp.2, trivial⟩ : B ⊆ ({s} ×ˢ Set.univ))).trans hle
    exact le_antisymm hleB hge
  have hrestrict : ρ.restrict B = Measure.dirac (s, v) := by
    ext C hC
    rw [Measure.restrict_apply hC, Set.inter_comm C B]
    by_cases hvC : (s, v) ∈ C
    · have hsub : ({(s, v)} : Set (ℝ≥0 × JumpVector E)) ⊆ B ∩ C := by
        intro p hp
        rw [Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨⟨hrv, rfl⟩, hvC⟩
      have hge : 1 ≤ ρ (B ∩ C) := by
        have := measure_mono (μ := ρ) hsub
        rwa [hsing1] at this
      have hle' : ρ (B ∩ C) ≤ 1 := (measure_mono (μ := ρ) Set.inter_subset_left).trans_eq hBmass
      rw [le_antisymm hle' hge]
      simp [Measure.dirac_apply', hC, hvC]
    · have hzeroC : ρ (B ∩ C) = 0 := by
        by_contra hne
        have hBCmeas : MeasurableSet (B ∩ C) := hBmeas.inter hC
        have hBCb : Bornology.IsBounded (B ∩ C) :=
          (isBounded_jumpsAbove_inter_Ioc hr0 s).subset fun p hp =>
            ⟨hp.1.1, ⟨hp.1.2 ▸ hs, le_of_eq hp.1.2⟩⟩
        obtain ⟨m, hm⟩ := hpt (B ∩ C) hBCmeas hBCb
        have hmpos : m ≠ 0 := by
          intro hm0
          apply hne
          rw [hm, hm0]
          simp
        have hdisj : Disjoint (B ∩ C) ({(s, v)} : Set (ℝ≥0 × JumpVector E)) := by
          rw [Set.disjoint_left]
          intro p hp hp'
          rw [Set.mem_singleton_iff] at hp'
          subst hp'
          exact hvC hp.2
        have hunion_eq : ρ ((B ∩ C) ∪ {(s, v)}) = ρ (B ∩ C) + ρ {(s, v)} :=
          measure_union hdisj hmeas_sing
        have hsubB : (B ∩ C) ∪ ({(s, v)} : Set (ℝ≥0 × JumpVector E)) ⊆ B := by
          intro p hp
          rcases hp with hp | hp
          · exact hp.1
          · rw [Set.mem_singleton_iff] at hp
            subst hp
            exact ⟨hrv, rfl⟩
        have hleUnion : ρ ((B ∩ C) ∪ {(s, v)}) ≤ 1 :=
          (measure_mono (μ := ρ) hsubB).trans_eq hBmass
        have hle' : (m : ℝ≥0∞) + 1 ≤ 1 := by
          rw [hunion_eq, hm, hsing1] at hleUnion
          exact hleUnion
        have hm1 : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hmpos
        have h2 : (2 : ℝ≥0∞) ≤ (m : ℝ≥0∞) + 1 := by
          have h := add_le_add_right hm1 (1 : ℝ≥0∞)
          norm_num at h
          simpa [add_comm] using h
        have h21 : (2 : ℝ≥0∞) ≤ 1 := h2.trans hle'
        norm_num at h21
      rw [hzeroC]
      simp [Measure.dirac_apply', hC, hvC]
  have hBb : Bornology.IsBounded B :=
    (isBounded_jumpsAbove_inter_Ioc hr0 s).subset fun p hp =>
      ⟨hp.1, ⟨hp.2 ▸ hs, le_of_eq hp.2⟩⟩
  have hint : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val) B ρ :=
    integrableOn_jump_of_isPointMeasure hpt hBmeas hBb
  change (∫ p in B, p.2.val ∂ρ) = v.val
  rw [show (∫ p in B, p.2.val ∂ρ) = ∫ p, p.2.val ∂ρ.restrict B from rfl]
  rw [hrestrict]
  exact integral_dirac (fun p : ℝ≥0 × JumpVector E => p.2.val) (s, v)

/-- [kallenberg2021], Theorem 16.2, the Poisson process of the representation: in any Lévy–Itô
representation of `X`, almost surely the paths of `X` are right-continuous with left limits, and `η`
is the jump point process of `X`. -/
theorem ae_eq_jumpMeasure_of_isLevyItoRepresentation {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ}
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    {σ : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (h : IsLevyItoRepresentation X b σ ν B η P) :
    ∀ᵐ ω ∂P, (IsCadlag fun t ↦ X t ω) ∧ η ω = jumpMeasure X ω := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨Z, hZint, hXeq⟩ := h.ae_eq
  have hν := h.isLevyMeasure
  have hη := h.isPoissonProcess
  have hB := h.isBrownianVec
  have hdata := isJumpIntensity_levyIntensity hν
  obtain ⟨hfix, hbf, hjump⟩ := hdata
  let : (levyIntensity ν).IsBoundedlyFinite := hbf
  obtain ⟨Z₀, hZ₀m, hZ₀c, hZ₀int, hZ₀unif⟩ :=
    exists_isCompensatedJumpIntegral_levy hν hη
  have hbind : P.bind η = levyIntensity ν := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hη
  have hfix' : (P.bind η).fixedSites = ∅ := by rw [hbind]; exact hfix
  have hZint' := (isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix').1 hZint
  have hZ₀int' := (isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix').1 hZ₀int
  have hZeq_t : ∀ t : ℝ≥0, Z t =ᵐ[P] Z₀ t := fun t =>
    tendstoInMeasure_ae_unique (hZint'.2 t) (hZ₀int'.2 t)
  have hZeq_rat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, Z (q : ℝ≥0) ω = Z₀ (q : ℝ≥0) ω :=
    ae_all_iff.2 fun q => hZeq_t (q : ℝ≥0)
  have hZeq_all : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z₀ t ω := by
    filter_upwards [hZeq_rat, hZint.isCadlag] with ω hrat hZcad
    have hfun : (fun t ↦ Z t ω) = fun t ↦ Z₀ t ω :=
      eq_of_isRightContinuous_of_eq_on_nnrat hZcad.isRightContinuous (hZ₀c ω).isRightContinuous hrat
    intro t
    exact congrFun hfun t
  have hBcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ B t ω := by
    have hcoord : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ B t ω i :=
      fun i => (hB.isBrownianReal i).cont
    filter_upwards [ae_all_iff.2 hcoord] with ω hω
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hω)
  have hpt : IsPointProcess η P := Kallenberg.isPointProcess_of_isPoissonProcess hη
  have hfib : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, η ω ({s} ×ˢ Set.univ) ≤ 1 :=
    Kallenberg.Internal.PointProcesses.ae_forall_fibre_le_one hη (fun s => levyIntensity_singleton_prod hν s)
  have hzero0 : ∀ᵐ ω ∂P, η ω ({0} ×ˢ Set.univ) = 0 :=
    Kallenberg.Internal.JumpProcess.ae_apply_eq_zero_of_isPoissonProcess hη
      ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ)
      (levyIntensity_singleton_prod hν 0)
  let rho : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hrho0 : ∀ n, 0 < rho n := fun n => by positivity
  have hrho1 : ∀ n, rho n ≤ 1 := fun n => by
    have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    simpa [rho] using one_div_le_one_div_of_le zero_lt_one h
  have hrho_tend : Tendsto rho atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hrho0⟩
    have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact hzero
  filter_upwards [hZeq_all, hZint.isCadlag, hBcont, hZ₀unif, hpt.ae_isPointMeasure,
    hpt.ae_isBoundedlyFinite, hfib, hzero0, hXeq] with ω hZeqω hZcadω hBcontω hZ₀unifω hptω hbfω hfibω
    hzero0ω hXeqω
  have hXeqZ₀ : ∀ t : ℝ≥0, X t ω = (t : ℝ) • b + Matrix.toEuclideanLin σ (B t ω) + Z₀ t ω := by
    intro t
    rw [hXeqω t, hZeqω t]
  have hcont : Continuous fun t : ℝ≥0 ↦ (t : ℝ) • b + Matrix.toEuclideanLin σ (B t ω) := by
    have hL : Continuous fun v : E ↦ Matrix.toEuclideanLin σ v :=
      (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous
    exact (continuous_subtype_val.smul continuous_const).add (hL.comp hBcontω)
  have hXcad : IsCadlag fun t ↦ X t ω := by
    have hfun : (fun t : ℝ≥0 ↦ X t ω) =
        fun t : ℝ≥0 ↦ ((t : ℝ) • b + Matrix.toEuclideanLin σ (B t ω)) + Z₀ t ω := by
      funext t
      exact hXeqZ₀ t
    rw [hfun]
    exact hcont.isCadlag.continuous_comp₂ (hZ₀c ω) continuous_add
  have hpathX : ∀ s : ℝ≥0, pathJump (fun t ↦ X t ω) s = pathJump (fun t ↦ Z₀ t ω) s := by
    intro s
    rw [show (fun t : ℝ≥0 ↦ X t ω) = fun t : ℝ≥0 ↦ Z₀ t ω + ((t : ℝ) • b + Matrix.toEuclideanLin σ (B t ω)) from
      funext fun t ↦ (hXeqZ₀ t).trans (add_comm _ _)]
    exact pathJump_add_continuous (hZ₀c ω) hcont s
  refine ⟨hXcad, ?_⟩
  refine eq_jumpPointMeasure_of_forall_pathJump hptω hbfω hzero0ω hfibω hXcad ?_ ?_
  · intro s hs v hv
    let f : ℕ → ℝ≥0 → E := fun n t =>
      compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove E (rho n)) t
    have hf_cad : ∀ n, IsCadlag (f n) := fun n =>
      isCadlag_compensatedJumpSum_jumpsAbove hptω (isBoundedlyFinite_levyIntensity hν) (hrho0 n) (hrho1 n)
    have h_unif : Tendsto (fun n => ⨆ u ≤ s, ‖f n u - Z₀ u ω‖ₑ) atTop (𝓝 0) :=
      (hZ₀unifω s).comp hrho_tend
    have hpath_tend := tendsto_pathJump_of_tendsto_iSup hf_cad (hZ₀c ω) h_unif
    have hvpos : (0 : ℝ) < ‖v.val‖ := norm_pos_iff.mpr v.2
    have hev : ∀ᶠ n in atTop, rho n < ‖v.val‖ :=
      hrho_tend.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hvpos))
    have hev' : ∀ᶠ n in atTop, pathJump (f n) s = v.val := by
      filter_upwards [hev] with n hn
      have hpathn : pathJump (f n) s =
          ∫ p in jumpsAbove E (rho n) ∩ {p | p.1 = s}, p.2.val ∂η ω :=
        pathJump_compensatedJumpSum_jumpsAbove hptω (isBoundedlyFinite_levyIntensity hν) (hrho0 n) (hrho1 n)
          (levyIntensity_singleton_prod hν s) hs
      rw [hpathn]
      exact integral_fibre_eq_of_singleton_ne_zero hptω hs hv (hfibω s) (hrho0 n) hn
    have hlimv : Tendsto (fun n => pathJump (f n) s) atTop (𝓝 v.val) :=
      tendsto_nhds_of_eventually_eq hev'
    have hZ₀jumpv : pathJump (fun t ↦ Z₀ t ω) s = v.val :=
      tendsto_nhds_unique hpath_tend hlimv
    rw [hpathX s, hZ₀jumpv]
  · intro s hs hzero
    let f : ℕ → ℝ≥0 → E := fun n t =>
      compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove E (rho n)) t
    have hf_cad : ∀ n, IsCadlag (f n) := fun n =>
      isCadlag_compensatedJumpSum_jumpsAbove hptω (isBoundedlyFinite_levyIntensity hν) (hrho0 n) (hrho1 n)
    have h_unif : Tendsto (fun n => ⨆ u ≤ s, ‖f n u - Z₀ u ω‖ₑ) atTop (𝓝 0) :=
      (hZ₀unifω s).comp hrho_tend
    have hpath_tend := tendsto_pathJump_of_tendsto_iSup hf_cad (hZ₀c ω) h_unif
    have hzero_n : ∀ n, pathJump (f n) s = 0 := by
      intro n
      have hpathn : pathJump (f n) s =
          ∫ p in jumpsAbove E (rho n) ∩ {p | p.1 = s}, p.2.val ∂η ω :=
        pathJump_compensatedJumpSum_jumpsAbove hptω (isBoundedlyFinite_levyIntensity hν) (hrho0 n) (hrho1 n)
          (levyIntensity_singleton_prod hν s) hs
      rw [hpathn]
      exact integral_fibre_eq_zero (A := jumpsAbove E (rho n)) hzero
    have hlim0 : Tendsto (fun n => pathJump (f n) s) atTop (𝓝 (0 : E)) := by
      have hconst : (fun n => pathJump (f n) s) = fun _ => (0 : E) := funext hzero_n
      rw [hconst]
      exact tendsto_const_nhds
    have hZ₀jump0 : pathJump (fun t ↦ Z₀ t ω) s = 0 :=
      tendsto_nhds_unique hpath_tend hlim0
    rw [hpathX s, hZ₀jump0]

end Kallenberg.Internal.LevyProcesses
