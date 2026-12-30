/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.SignIntegral
public import Kallenberg.Internal.LocalTime.MarkTests
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.LocalTime.ClockRange
public import Kallenberg.LevyProcesses.StableProcesses
public import Kallenberg.Internal.LevyProcesses.RationalExitTimes
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.ErgodicTheory.ShiftInvariance
public import Kallenberg.Internal.Brownian.Reflection
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Unbounded clock and support of marks

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.BrownianMarks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LocalTime

/-- On a continuous path, the rational exit time above a level is unchanged by replacing the path by
its running maximum. -/
private lemma exitTimeRat_maxProcess_eq {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : Continuous fun t => X t ω) {r : ℝ≥0} (hX0 : X 0 ω ≤ (r : ℝ)) :
    Kallenberg.Internal.LevyProcesses.exitTimeRat r (fun t => maxProcess X t ω) =
      Kallenberg.Internal.LevyProcesses.exitTimeRat r (fun t => X t ω) := by
  let Q_B : Set ℚ := {q : ℚ | 0 ≤ q ∧ (r : ℝ) < X (Real.toNNReal q) ω}
  let Q_M : Set ℚ := {q : ℚ | 0 ≤ q ∧ (r : ℝ) < maxProcess X (Real.toNNReal q) ω}
  change sInf ((fun q : ℚ => ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)) '' Q_M) =
    sInf ((fun q : ℚ => ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)) '' Q_B)
  have hsubset : Q_B ⊆ Q_M := by
    intro q hq
    refine ⟨hq.1, lt_of_lt_of_le hq.2 ?_⟩
    have hmax := Kallenberg.Internal.Brownian.isGreatest_maxProcess (X := X) (ω := ω) hX (Real.toNNReal q)
    exact hmax.2 ⟨Real.toNNReal q, Set.mem_Iic.2 le_rfl, rfl⟩
  have hstep : ∀ q ∈ Q_M, ∃ q' ∈ Q_B, q' ≤ q := by
    intro q hq
    rcases hq with ⟨hq0, hqgt⟩
    have hM := Kallenberg.Internal.Brownian.isGreatest_maxProcess (X := X) (ω := ω) hX (Real.toNNReal q)
    rcases hM.1 with ⟨s, hs, hsM⟩
    rw [← hsM] at hqgt
    have hsle : s ≤ Real.toNNReal q := hs
    have hsq : (s : ℝ) ≤ (q : ℝ) := by
      calc (s : ℝ) ≤ (Real.toNNReal q : ℝ) := by exact_mod_cast hsle
        _ = (q : ℝ) := Real.coe_toNNReal q (by exact_mod_cast hq0)
    have hs0 : 0 < s := by
      rcases eq_or_ne s 0 with rfl | hsne
      · exact absurd hqgt (not_lt_of_ge hX0)
      · exact pos_iff_ne_zero.2 hsne
    have hev : ∀ᶠ t : ℝ≥0 in 𝓝 s, (r : ℝ) < X t ω :=
      (hX.continuousAt (x := s)).eventually (lt_mem_nhds hqgt)
    obtain ⟨l, u, hsu, hsub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' (show ∃ l : ℝ≥0, l < s from ⟨0, hs0⟩)
        (show ∃ u : ℝ≥0, s < u from ⟨s + 1, lt_add_one s⟩)).1 hev
    have hmaxlt : max (0 : ℝ) (l : ℝ) < (s : ℝ) :=
      max_lt (by positivity) (by exact_mod_cast hsu.1)
    obtain ⟨q', hq'lo, hq'hi⟩ := exists_rat_btwn hmaxlt
    have hq'nonneg : (0 : ℝ) ≤ (q' : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq'lo)
    have hq'pos : (0 : ℚ) ≤ q' := by exact_mod_cast hq'nonneg
    have hq'le_q : q' ≤ q := by
      have : (q' : ℝ) < (q : ℝ) := lt_of_lt_of_le hq'hi hsq
      exact_mod_cast this.le
    have hq'mem : (r : ℝ) < X (Real.toNNReal q') ω := by
      apply hsub
      refine ⟨?_, ?_⟩
      · calc (l : ℝ) ≤ max (0 : ℝ) l := le_max_right _ _
          _ < (q' : ℝ) := hq'lo
          _ = (Real.toNNReal q' : ℝ) := (Real.coe_toNNReal q' hq'nonneg).symm
      · calc (Real.toNNReal q' : ℝ) = (q' : ℝ) := Real.coe_toNNReal q' hq'nonneg
          _ < (s : ℝ) := hq'hi
          _ < (u : ℝ) := by exact_mod_cast hsu.2
    exact ⟨q', ⟨hq'pos, hq'mem⟩, hq'le_q⟩
  apply le_antisymm
  · apply le_sInf
    rintro y ⟨q, hqB, rfl⟩
    exact sInf_le ⟨q, hsubset hqB, rfl⟩
  · apply le_sInf
    rintro y ⟨q, hqM, rfl⟩
    obtain ⟨q', hq'B, hq'le⟩ := hstep q hqM
    refine le_trans (sInf_le ⟨q', hq'B, rfl⟩) ?_
    exact WithTop.coe_le_coe.2 (Real.toNNReal_le_toNNReal (by exact_mod_cast hq'le))

/-- Under the Brownian and Tanaka hypotheses, the inverse local time at any level `r` has the same
law as the first exit time from `(-∞, r]`. -/
private lemma identDistrib_inverseRate_firstExitTime {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {B L : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) (hL : IsSemimartingaleLocalTime 𝓕 P B 0 L)
    (r : ℝ≥0) :
    IdentDistrib (inverseRate L (r : ℝ)) (firstExitTime B (Set.Iic (r : ℝ))) P P := by
  have hpair := Kallenberg.Internal.LocalTime.identDistrib_localTime_abs_maxProcess_sub h𝓕 hB hB𝓕 hL
  let proj : (ℝ≥0 → ℝ × ℝ) → (ℝ≥0 → ℝ) := fun f t => (f t).1
  have hproj : Measurable proj :=
    measurable_pi_iff.2 fun t => measurable_fst.comp (measurable_pi_apply t)
  have hLD : IdentDistrib (fun ω t => L t ω) (fun ω t => maxProcess B t ω) P P := hpair.comp hproj
  have hdist : IdentDistrib (fun ω => Kallenberg.Internal.LevyProcesses.exitTimeRat r (fun t => L t ω))
      (fun ω => Kallenberg.Internal.LevyProcesses.exitTimeRat r (fun t => maxProcess B t ω)) P P :=
    hLD.comp (Kallenberg.Internal.LevyProcesses.measurable_exitTimeRat r)
  have hBlm : IsContinuousLocalMartingale 𝓕 P B := (Kallenberg.isCovariation_brownian hB hB𝓕).1
  have hBsm : IsContinuousSemimartingale 𝓕 P B :=
    (Kallenberg.isContinuousSemimartingale_examples).1 B hBlm
  have hLprops : Adapted 𝓕 L ∧ ∀ᵐ ω ∂P, Continuous (fun t => L t ω) ∧ L 0 ω = 0 :=
    (Kallenberg.exists_isSemimartingaleLocalTime_and_unique h𝓕 hBsm 0).2.2 L hL
  have hL_eq : (fun ω => Kallenberg.Internal.LevyProcesses.exitTimeRat r (fun t => L t ω)) =ᵐ[P]
      inverseRate L (r : ℝ) := by
    filter_upwards [hLprops.2] with ω hω
    have hcont : Continuous (fun t => L t ω) := hω.1
    have h0 : L 0 ω = 0 := hω.2
    rw [Kallenberg.Internal.LevyProcesses.exitTimeRat_eq_sInf hcont (by simp [h0])]
    simp only [inverseRate, debut, Set.mem_ofPred_eq]
  have hB_eq : (fun ω => Kallenberg.Internal.LevyProcesses.exitTimeRat r (fun t => maxProcess B t ω)) =ᵐ[P]
      firstExitTime B (Set.Iic (r : ℝ)) := by
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hcont h0
    rw [exitTimeRat_maxProcess_eq (X := B) (ω := ω) hcont (by simp [h0])]
    rw [Kallenberg.Internal.LevyProcesses.exitTimeRat_eq_sInf hcont (by simp [h0])]
    exact (Kallenberg.Internal.LevyProcesses.firstExitTime_eq_sInf B r ω).symm
  have h1 : IdentDistrib (fun ω => Kallenberg.Internal.LevyProcesses.exitTimeRat r (fun t => L t ω))
      (inverseRate L (r : ℝ)) P P :=
    IdentDistrib.of_ae_eq hdist.aemeasurable_fst hL_eq
  have h2 : IdentDistrib (fun ω => Kallenberg.Internal.LevyProcesses.exitTimeRat r (fun t => maxProcess B t ω))
      (firstExitTime B (Set.Iic (r : ℝ))) P P :=
    IdentDistrib.of_ae_eq hdist.aemeasurable_snd hB_eq
  exact h1.symm.trans (hdist.trans h2)

/-- For a real Brownian motion in a complete right-continuous filtration, its local time at `0`
given by Tanaka's formula has terminal value `∞` almost surely. -/
theorem terminal_top {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {B L : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P)
    (hL : IsSemimartingaleLocalTime 𝓕 P B 0 L) :
    ∀ᵐ ω ∂P, terminalValue L ω = ⊤ := by
  have hexitfin := (Kallenberg.Internal.LevyProcesses.isSubordinator_firstExitTime_of_isBrownianReal
    (B := B) hB (T := fun r ω => firstExitTime B (Set.Iic (r : ℝ)) ω) (fun r => rfl)).1
  have hinv : ∀ n : ℕ, ∀ᵐ ω ∂P, inverseRate L ((n : ℝ≥0) : ℝ) ω ≠ ⊤ := by
    intro n
    have hdist := identDistrib_inverseRate_firstExitTime h𝓕 hB hB𝓕 hL (n : ℝ≥0)
    have hfinB : ∀ᵐ ω ∂P, firstExitTime B (Set.Iic ((n : ℝ≥0) : ℝ)) ω < ⊤ := by
      filter_upwards [hexitfin] with ω hω
      exact lt_top_iff_ne_top.2 (hω.1 (n : ℝ≥0))
    have hset : MeasurableSet ({⊤} : Set (WithTop ℝ≥0)) := measurableSet_singleton ⊤
    have hzero : P {ω | firstExitTime B (Set.Iic ((n : ℝ≥0) : ℝ)) ω = ⊤} = 0 := by
      rw [ae_iff] at hfinB
      convert hfinB using 2
      ext ω
      simp
    have hm := hdist.measure_mem_eq hset
    have hpre1 : inverseRate L (((n : ℝ≥0) : ℝ)) ⁻¹' ({⊤} : Set (WithTop ℝ≥0)) =
        {ω | inverseRate L (((n : ℝ≥0) : ℝ)) ω = ⊤} := by
      ext ω; simp
    have hpre2 : firstExitTime B (Set.Iic (((n : ℝ≥0) : ℝ))) ⁻¹' ({⊤} : Set (WithTop ℝ≥0)) =
        {ω | firstExitTime B (Set.Iic (((n : ℝ≥0) : ℝ))) ω = ⊤} := by
      ext ω; simp
    rw [hpre1, hpre2] at hm
    rw [ae_iff]
    have hgoal : {a : Ω | ¬ inverseRate L (((n : ℝ≥0) : ℝ)) a ≠ ⊤} =
        {ω | inverseRate L (((n : ℝ≥0) : ℝ)) ω = ⊤} := by
      ext ω; simp
    rw [hgoal, hm]
    exact hzero
  have hfin_all : ∀ᵐ ω ∂P, ∀ n : ℕ, inverseRate L ((n : ℝ≥0) : ℝ) ω ≠ ⊤ := by
    rw [ae_all_iff]
    exact hinv
  filter_upwards [hfin_all] with ω hω
  rw [eq_top_iff]
  have hle : (⨆ n : ℕ, ((n : ℝ≥0) : ℝ≥0∞)) ≤ terminalValue L ω := by
    refine iSup_le fun n => ?_
    exact (Kallenberg.Internal.LocalTime.inverseRate_ne_top_iff_lt_terminalValue L (n : ℝ≥0) ω).mp (hω n) |>.le
  rwa [show (⨆ n : ℕ, ((n : ℝ≥0) : ℝ≥0∞)) = ⊤ from ENNReal.iSup_natCast] at hle

/-- The inverse local time of a real Brownian motion at the level `1` has the same law as the first
exit time of the Brownian motion from `(-∞, 1]`. -/
theorem inverse_one_law {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {B L : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P)
    (hL : IsSemimartingaleLocalTime 𝓕 P B 0 L) :
    IdentDistrib (inverseRate L (1 : ℝ)) (firstExitTime B (Set.Iic (1 : ℝ))) P P :=
  identDistrib_inverseRate_firstExitTime h𝓕 hB hB𝓕 hL 1

/-- For a continuous excursion path, the excursion of a continuous path on a gap is continuous and
starts at `0`. -/
private lemma excursionFrom_mem_continuous_zero {x : CadlagPath ℝ} (hx : Continuous x.1)
    {s : ℝ≥0} (hs : s ∈ gapStarts (x.timesAt 0)) :
    Continuous (x.excursionFrom 0 s).1 ∧ (x.excursionFrom 0 s).1 0 = 0 := by
  have hclosed : IsClosed (x.timesAt 0) := isClosed_eq hx continuous_const
  have hsC : x.1 s = 0 := by
    have hs' : s ∈ closure (x.timesAt 0) := hs.1
    rw [hclosed.closure_eq] at hs'
    exact hs'
  constructor
  · rcases eq_or_ne (gapEnd (x.timesAt 0) s) ⊤ with htop | hne
    · have hfun : (x.excursionFrom 0 s).1 = fun r => x.1 (s + r) := by
        funext r
        rw [Kallenberg.Internal.LocalTime.excursionFrom_apply hs r, htop]
        rw [min_eq_left le_top, ENNReal.toNNReal_coe]
      rw [hfun]
      exact hx.comp (continuous_const.add continuous_id)
    · let T : ℝ≥0 := (gapEnd (x.timesAt 0) s).toNNReal
      have hT : ((T : ℝ≥0) : ℝ≥0∞) = gapEnd (x.timesAt 0) s := ENNReal.coe_toNNReal hne
      have hfun : (x.excursionFrom 0 s).1 = fun r => x.1 (min (s + r) T) := by
        funext r
        rw [Kallenberg.Internal.LocalTime.excursionFrom_apply hs r, ← hT, ← ENNReal.coe_min, ENNReal.toNNReal_coe]
      rw [hfun]
      exact hx.comp ((continuous_const.add continuous_id).min continuous_const)
  · rw [Kallenberg.Internal.LocalTime.excursionFrom_apply hs 0, add_zero, min_eq_left hs.2.le, ENNReal.toNNReal_coe]
    exact hsC

/-- Evaluation at a time separates points of the measurable space of functions `ℝ≥0 → ℝ`. -/
private instance nodeSeparatesPointsPi : MeasurableSpace.SeparatesPoints (ℝ≥0 → ℝ) := by
  rw [MeasurableSpace.separatesPoints_iff]
  intro f g hfg
  funext t
  exact (MeasurableSpace.separatesPoints_iff.mp (inferInstance : MeasurableSpace.SeparatesPoints ℝ))
    (f t) (g t) (fun S hS => hfg ((fun h : ℝ≥0 → ℝ => h t) ⁻¹' S)
      ((measurable_pi_apply t) hS))

/-- The space of continuous paths from `ℝ≥0` to `ℝ` is standard Borel. -/
private instance nodeStandardBorelContinuousPath : StandardBorelSpace (ContinuousPath ℝ) :=
  (Kallenberg.standardBorelSpace_continuousPath_and_cadlagPath (S := ℝ)).1

/-- The space of càdlàg paths from `ℝ≥0` to `ℝ` is standard Borel. -/
private instance nodeStandardBorelCadlagPath : StandardBorelSpace (CadlagPath ℝ) :=
  (Kallenberg.standardBorelSpace_continuousPath_and_cadlagPath (S := ℝ)).2

/-- The space of càdlàg paths from `ℝ≥0` to `ℝ` is countably separated. -/
private instance nodeCountablySeparatedCadlagPath : MeasurableSpace.CountablySeparated (CadlagPath ℝ) := by
  have hcg : MeasurableSpace.CountablyGenerated (CadlagPath ℝ) := inferInstance
  have hsep : MeasurableSpace.SeparatesPoints (CadlagPath ℝ) := inferInstance
  exact MeasurableSpace.countablySeparated_of_separatesPoints

/-- A continuous path, seen as a right-continuous path with left limits. -/
def BrownianIntensity.toCadlag (z : ContinuousPath ℝ) : CadlagPath ℝ := ⟨z.1, z.2.isCadlag⟩

/-- The inclusion of the continuous paths in the right-continuous paths with left limits is
measurable. -/
theorem BrownianIntensity.measurable_toCadlag : Measurable BrownianIntensity.toCadlag :=
  measurable_subtype_coe.subtype_mk

/-- The set of continuous paths in `CadlagPath ℝ` that start at `0` is Borel. -/
theorem measurableSet_continuous_zero :
    MeasurableSet {u : CadlagPath ℝ | Continuous u.1 ∧ u.1 0 = 0} := by
  have hcont : MeasurableSet {u : CadlagPath ℝ | Continuous u.1} := by
    have hinj : Function.Injective BrownianIntensity.toCadlag := by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : CadlagPath ℝ => z.1) hxy
    have hemb : MeasurableEmbedding BrownianIntensity.toCadlag :=
      BrownianIntensity.measurable_toCadlag.measurableEmbedding hinj
    have hrange : Set.range BrownianIntensity.toCadlag = {u : CadlagPath ℝ | Continuous u.1} := by
      ext u
      constructor
      · rintro ⟨x, rfl⟩
        exact x.2
      · rintro hu
        exact ⟨⟨u.1, hu⟩, Subtype.ext rfl⟩
    rw [← hrange]
    exact hemb.measurableSet_range
  have hzero : MeasurableSet {u : CadlagPath ℝ | u.1 0 = 0} := by
    have h : Measurable fun u : CadlagPath ℝ => u.1 0 :=
      (measurable_pi_apply (0 : ℝ≥0)).comp measurable_subtype_coe
    exact (measurableSet_singleton (0 : ℝ)).preimage h
  exact hcont.inter hzero

/-- On the good event where the local time has terminal value `∞`, the excursion point process of a
Poisson extension agrees with the excursion point measure of the path. -/
private lemma ae_eq_excursionPointMeasure_of_isExcursionPointProcess {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : Ω → CadlagPath ℝ} {L : ℝ≥0 → Ω → ℝ}
    (hX : IsFiltrationBrownianReal 𝓕 P (fun t ω => (X ω).1 t))
    (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω => (X ω).1 t) 0 L)
    {ν : Measure (CadlagPath ℝ)} {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {π : Ω' → Ω} {ξ : Ω' → Measure (ℝ≥0 × CadlagPath ℝ)}
    (hξ : IsExcursionPointProcess 0 X ν L P π ξ P') :
    ∀ᵐ ω ∂P', ξ ω = (X (π ω)).excursionPointMeasure 0 (fun t => L t (π ω)) := by
  have hterm : ∀ᵐ ω ∂P, terminalValue L ω = ⊤ :=
    terminal_top h𝓕 hX.isBrownianReal hX.hasIndepFutureIncrements hL
  have hterm' : ∀ᵐ ω ∂P', terminalValue L (π ω) = ⊤ :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hterm
  filter_upwards [hterm', hξ.ae_restrict_eq] with ω htermω hrestrict
  have hset : {s : ℝ≥0 | (s : ℝ≥0∞) ≤ terminalValue L (π ω)} = Set.univ := by
    ext s
    simp [htermω]
  have hprod : ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ terminalValue L (π ω)} ×ˢ (Set.univ : Set (CadlagPath ℝ))) = Set.univ := by
    rw [hset, Set.univ_prod_univ]
  rw [hprod, Measure.restrict_univ] at hrestrict
  exact hrestrict

/-- The normalized Brownian excursion law is σ-finite. -/
theorem BrownianSupport.sigmaFinite {ν : Measure (CadlagPath ℝ)} (hν : IsBrownianExcursionLaw ν) : SigmaFinite ν := by
  rcases hν with ⟨Ω, m, P, 𝓕, X, L, c, hP, h𝓕rc, h𝓕, hX, hL, hEL⟩
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hEL.exists_isExcursionPointProcess
  exact hξ.sigmaFinite

/-- The normalized Brownian excursion law is carried by the set of excursion paths from `0`. -/
theorem support_excursion {ν : Measure (CadlagPath ℝ)} (hν : IsBrownianExcursionLaw ν) :
    ν (excursionPaths 0)ᶜ = 0 := by
  rcases hν with ⟨Ω, m, P, 𝓕, X, L, c, hP, h𝓕rc, h𝓕, hX, hL, hEL⟩
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hEL.exists_isExcursionPointProcess
  have nodeSigmaFiniteν : SigmaFinite ν := hξ.sigmaFinite
  have hnull : NullMeasurableSet (excursionPaths 0) ν := by
    have hlong : NullMeasurableSet (longExcursions (S := ℝ) 0 0) ν :=
      Kallenberg.Internal.LocalTime.nullMeasurableSet_longExcursions 0 ν
    rwa [Kallenberg.Internal.LocalTime.longExcursions_zero] at hlong
  have hnullc : NullMeasurableSet ((excursionPaths 0)ᶜ) ν := hnull.compl
  obtain ⟨T, hTsub, hTmeas, hTeq⟩ := hnullc.exists_measurable_subset_ae_eq
  have hνT : ν ((excursionPaths 0)ᶜ) = ν T := (measure_congr hTeq).symm
  have hgood : ∀ᵐ ω ∂P', ξ ω = (X (π ω)).excursionPointMeasure 0 (fun t => L t (π ω)) :=
    ae_eq_excursionPointMeasure_of_isExcursionPointProcess h𝓕 hX hL hξ
  have hCmeas : MeasurableSet ((Set.Iic (1 : ℝ≥0)) ×ˢ T) := measurableSet_Iic.prod hTmeas
  have hzero : ∀ᵐ ω ∂P', (ξ ω) (Set.Iic (1 : ℝ≥0) ×ˢ T) = 0 := by
    filter_upwards [hgood] with ω hω
    rw [hω]
    simp only [CadlagPath.excursionPointMeasure]
    rw [Measure.sum_apply _ hCmeas, ENNReal.tsum_eq_zero]
    intro s
    rw [Measure.dirac_apply' _ hCmeas]
    classical
    have hs_exc : (X (π ω)).excursionFrom 0 s ∈ excursionPaths 0 :=
      (Kallenberg.Internal.LocalTime.excursionFrom_mem_excursionPaths s.2).1
    have hnotT : (X (π ω)).excursionFrom 0 s ∉ T := fun h => hTsub h hs_exc
    simp [Set.indicator, Set.mem_prod, hnotT]
  have hlint := Kallenberg.Internal.PointProcesses.lintegral_apply_of_isPoissonProcess hξ.isPoissonProcess hCmeas
  have hintzero : ∫⁻ ω, (ξ ω) (Set.Iic (1 : ℝ≥0) ×ˢ T) ∂P' = 0 := by
    rw [lintegral_congr_ae hzero]
    simp
  rw [hlint] at hintzero
  rw [Measure.prod_prod, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic] at hintzero
  have hνT0 : ν T = 0 := by simpa using hintzero
  rw [hνT, hνT0]

/-- Almost every excursion under the normalized Brownian excursion law is a continuous path that
starts at `0`. -/
theorem ae_continuous_of_isBrownianExcursionLaw {ν : Measure (CadlagPath ℝ)}
    (hν : IsBrownianExcursionLaw ν) :
    ∀ᵐ u ∂ν, Continuous u.1 ∧ u.1 0 = 0 := by
  rcases hν with ⟨Ω, m, P, 𝓕, X, L, c, hP, h𝓕rc, h𝓕, hX, hL, hEL⟩
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hEL.exists_isExcursionPointProcess
  have nodeSigmaFiniteν : SigmaFinite ν := hξ.sigmaFinite
  have hgood : ∀ᵐ ω ∂P', ξ ω = (X (π ω)).excursionPointMeasure 0 (fun t => L t (π ω)) :=
    ae_eq_excursionPointMeasure_of_isExcursionPointProcess h𝓕 hX hL hξ
  have hXcont : ∀ᵐ ω ∂P', Continuous (X (π ω)).1 :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hX.isBrownianReal.cont
  let S : Set (CadlagPath ℝ) := {u | Continuous u.1 ∧ u.1 0 = 0}
  have hSmeas : MeasurableSet S := measurableSet_continuous_zero
  have hCmeas : MeasurableSet ((Set.Iic (1 : ℝ≥0)) ×ˢ Sᶜ) := measurableSet_Iic.prod hSmeas.compl
  have hzero : ∀ᵐ ω ∂P', (ξ ω) (Set.Iic (1 : ℝ≥0) ×ˢ Sᶜ) = 0 := by
    filter_upwards [hgood, hXcont] with ω hω hcont
    rw [hω]
    simp only [CadlagPath.excursionPointMeasure]
    rw [Measure.sum_apply _ hCmeas, ENNReal.tsum_eq_zero]
    intro s
    rw [Measure.dirac_apply' _ hCmeas]
    classical
    have hsS : (X (π ω)).excursionFrom 0 s ∈ S :=
      excursionFrom_mem_continuous_zero hcont s.2
    simp [Set.indicator, Set.mem_prod, hsS]
  have hlint := Kallenberg.Internal.PointProcesses.lintegral_apply_of_isPoissonProcess hξ.isPoissonProcess hCmeas
  have hintzero : ∫⁻ ω, (ξ ω) (Set.Iic (1 : ℝ≥0) ×ˢ Sᶜ) ∂P' = 0 := by
    rw [lintegral_congr_ae hzero]
    simp
  rw [hlint] at hintzero
  rw [Measure.prod_prod, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic] at hintzero
  have hSc0 : ν Sᶜ = 0 := by simpa using hintzero
  rw [ae_iff]
  convert hSc0 using 2
  ext u
  simp [S]

end Kallenberg.Internal.LocalTime
