/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BackwardClock
public import Kallenberg.Internal.OneDimensionalDiffusions.ReciprocalClock
public import Kallenberg.Internal.OneDimensionalDiffusions.ScalarBracket
public import Kallenberg.Internal.Markov.Shift
import all Kallenberg.Internal.Markov.Shift -- private `measurable_piLE`
import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLevels
import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLift
import Kallenberg.Internal.OneDimensionalDiffusions.SingularDebut
import Kallenberg.Internal.BrownianCalculus.BrownianLinear
import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
import Kallenberg.Internal.FunctionalConvergence.PathMeasurability
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.StochasticCalculus.BrownianQuadraticVariation
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticCalculus.TimeChangeDecomposition
import Kallenberg.Internal.StochasticCalculus.TimeChangedFiltration
import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness

/-! # Auxiliary results: Weak existence and singular starts

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.DriftlessEquations`.

* `ForwardClock.build`: a Brownian motion with a given initial law, read at the inverse of its
  reciprocal-square clock, solves the equation `dX = σ(X) dB`. Started at a nonsingular point, this
  solution is not constant.
* `forall_weakExistence_iff_singularitySet_subset`: the criterion for weak existence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.LocalTime
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace ForwardClock

/-! ### The inverse clock along a path -/

/-- If the inverse of the clock, read through `untopD 0`, is monotone and inverts all finite
readings, then it is finite at all levels. -/
private lemma inv_lt_top {ν : Measure ℝ} {w : ContinuousPath ℝ} (hw : IsOccGood w)
    (hm : Monotone fun t : ℝ≥0 ↦ (ClockInverse.inv ν t w).untopD 0)
    (hT : ∀ r : ℝ≥0, levelClock ν occDensity r w < ∞ →
      (ClockInverse.inv ν (levelClock ν occDensity r w).toNNReal w).untopD 0 = r) (t : ℝ≥0) :
    ClockInverse.inv ν t w < ⊤ := by
  by_contra hne
  have htop : ClockInverse.inv ν t w = ⊤ := not_lt_top_iff.1 hne
  have hle : levelClock ν occDensity 1 w ≤ (t : ℝ≥0∞) := by
    by_contra hlt
    have h1 : ClockInverse.inv ν t w ≤ ((1 : ℝ≥0) : WithTop ℝ≥0) := by
      rw [ClockInverse.eq ν hw]
      exact sInf_le ⟨1, not_le.1 hlt, rfl⟩
    rw [htop] at h1
    exact absurd h1 (not_le_of_gt (WithTop.coe_lt_top _))
  have hfin : levelClock ν occDensity 1 w < ∞ := hle.trans_lt ENNReal.coe_lt_top
  have h2 : (levelClock ν occDensity 1 w).toNNReal ≤ t := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin.ne]
    exact hle
  have h3 := hm h2
  simp only [hT 1 hfin, htop, WithTop.untopD_top] at h3
  exact absurd h3 (not_le_of_gt one_pos)

/-- Brownian motion started at a nonsingular point `x`, read at the inverse of its clock, is almost
surely not the constant path `x`. -/
private lemma ae_not_constant {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W) {ν : Measure ℝ} {x : ℝ}
    (hx : x ∉ ν.singularitySet) :
    ∀ᵐ w ∂W x, (∀ r : ℝ≥0, levelClock ν occDensity r w < ∞ →
      (ClockInverse.inv ν (levelClock ν occDensity r w).toNNReal w).untopD 0 = r) →
        ¬ ∀ t : ℝ≥0, w.1 ((ClockInverse.inv ν t w).untopD 0) = x := by
  have hx' : ∃ U ∈ 𝓝 x, ν U ≠ ∞ := by
    by_contra h
    push Not at h
    exact hx h
  obtain ⟨U, hU, hUfin⟩ := hx'
  filter_upwards [BrownianLevels.oscillate hW x, ae_isOccGood hW x, (hW x).eval_zero_ae_eq_zero] with w hosc hw h0 hT hconst
  have hw0 : w.1 0 = x := sub_eq_zero.1 h0
  have hV : w.1 ⁻¹' interior U ∈ 𝓝 (⊥ : ℝ≥0) := by
    refine w.2.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
    rw [bot_eq_zero, hw0]
    exact mem_interior_iff_mem_nhds.2 hU
  obtain ⟨δ, hδ, hsub⟩ := nhds_bot_basis_Iic.mem_iff.1 hV
  have hfin : levelClock ν occDensity δ w < ∞ := by
    refine SingularDebut.before ν hw fun t ht hmem ↦ ?_
    exact hUfin (hmem U (mem_interior_iff_mem_nhds.1 (hsub ht)))
  obtain ⟨s, hs, -, -, hlt, -⟩ := hosc δ hδ
  have hsfin : levelClock ν occDensity s w < ∞ := (ClockGrowth.levelClock_mono ν hw hs.le).trans_lt hfin
  have h := hconst (levelClock ν occDensity s w).toNNReal
  rw [hT s hsfin] at h
  exact hlt.ne h

/-! ### The time change -/

section TimeChange

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}

/-- An event of the past of the path space, pulled back by an adapted continuous process, is in the
past of a right-continuous filtration. -/
private lemma measurableSet_preimage_path [h𝓖 : 𝓖.IsRightContinuous] {Z : Ω → ContinuousPath ℝ}
    (hZ : ∀ t, Measurable[𝓖 t] fun ω ↦ (Z ω).1 t) {t : ℝ≥0} {A : Set (ContinuousPath ℝ)}
    (hA : MeasurableSet[Filtration.pathRightCont (S := ℝ) Continuous t] A) : MeasurableSet[𝓖 t] (Z ⁻¹' A) := by
  refine h𝓖.RC t _ ?_
  rw [Filtration.rightCont_eq]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro u hu
  obtain ⟨B, hB, rfl⟩ := (Internal.Markov.Filtration_measurableSet_pathRightCont_iff _ _ _).1 hA u hu
  exact Internal.Markov.measurable_piLE (m := 𝓖 u) (f := fun ω ↦ (Z ω).1) (fun s hs ↦ (hZ s).mono (𝓖.mono hs) le_rfl) hB

/-- The inverse of the clock along an adapted continuous process agrees almost surely with a finite
time change, all paths of which are continuous and start at `0`. -/
private lemma exists_timeChange [𝓖.IsRightContinuous] (hc : 𝓖.IsCompleteFor P) {Z : Ω → ContinuousPath ℝ}
    (hZ : ∀ t, Measurable[𝓖 t] fun ω ↦ (Z ω).1 t) (ν : Measure ℝ)
    (hgood : ∀ᵐ ω ∂P, (∀ t : ℝ≥0, ClockInverse.inv ν t (Z ω) < ⊤) ∧ (ClockInverse.inv ν 0 (Z ω)).untopD 0 = 0 ∧
      (Continuous fun t : ℝ≥0 ↦ (ClockInverse.inv ν t (Z ω)).untopD 0) ∧
        Monotone fun t : ℝ≥0 ↦ (ClockInverse.inv ν t (Z ω)).untopD 0) :
    ∃ T : ℝ≥0 → Ω → ℝ≥0, IsFiniteTimeChange 𝓖 T ∧ (∀ ω, Continuous fun t ↦ T t ω) ∧ (∀ ω, T 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, T t ω = (ClockInverse.inv ν t (Z ω)).untopD 0 := by
  classical
  let G : Set Ω := {ω | (∀ t : ℝ≥0, ClockInverse.inv ν t (Z ω) < ⊤) ∧ (ClockInverse.inv ν 0 (Z ω)).untopD 0 = 0 ∧
      (Continuous fun t : ℝ≥0 ↦ (ClockInverse.inv ν t (Z ω)).untopD 0) ∧
        Monotone fun t : ℝ≥0 ↦ (ClockInverse.inv ν t (Z ω)).untopD 0}
  have hG : P Gᶜ = 0 := hgood
  let T : ℝ≥0 → Ω → ℝ≥0 := fun t ω ↦ if ω ∈ G then (ClockInverse.inv ν t (Z ω)).untopD 0 else 0
  have hin {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) : T t ω = (ClockInverse.inv ν t (Z ω)).untopD 0 := ite_eq_left hω
  have hout {ω : Ω} (hω : ω ∉ G) (t : ℝ≥0) : T t ω = 0 := ite_eq_right hω
  have hcont (ω : Ω) : Continuous fun t ↦ T t ω := by
    by_cases hω : ω ∈ G
    · simp only [hin hω]
      exact hω.2.2.1
    · simp only [hout hω]
      exact continuous_const
  refine ⟨T, ⟨fun s u ↦ ?_, fun ω ↦ ?_, fun ω ↦ (hcont ω).isRightContinuous⟩, hcont, fun ω ↦ ?_, ?_⟩
  · have hset : {ω | (T s ω : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} =
        (Gᶜᶜ ∩ Z ⁻¹' {w | ClockInverse.inv ν s w ≤ (u : WithTop ℝ≥0)}) ∪ Gᶜ := by
      ext ω
      by_cases hω : ω ∈ G
      · have h1 : ((T s ω : ℝ≥0) : WithTop ℝ≥0) = ClockInverse.inv ν s (Z ω) := by
          rw [hin hω]
          obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (hω.1 s).ne
          rw [← hr, WithTop.untopD_coe]
        change ((T s ω : ℝ≥0) : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) ↔ _
        rw [h1]
        simp [hω]
      · refine iff_of_true ?_ (Or.inr hω)
        change ((T s ω : ℝ≥0) : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)
        rw [hout hω]
        exact WithTop.coe_le_coe.2 zero_le
    rw [hset]
    have hGm : MeasurableSet[𝓖 u] Gᶜ := hc.measurableSet_of_null u _ hG
    exact (hGm.compl.inter (measurableSet_preimage_path hZ ((ClockInverse.stop ν s).measurableSet_le u))).union hGm
  · by_cases hω : ω ∈ G
    · simp only [hin hω]
      exact hω.2.2.2
    · simp only [hout hω]
      exact monotone_const
  · by_cases hω : ω ∈ G
    · rw [hin hω]
      exact hω.2.1
    · exact hout hω 0
  · filter_upwards [hgood] with ω hω t using hin (show ω ∈ G from hω) t

/-- Every process is flat on the intervals of a continuous time change that starts at `0`, since
these intervals are points. -/
private lemma isTimeChangeFlat {T : ℝ≥0 → Ω → ℝ≥0} (hTc : ∀ ω, Continuous fun t ↦ T t ω) (hT0 : ∀ ω, T 0 ω = 0)
    (X : ℝ≥0 → Ω → ℝ) : StochasticCalculus.IsTimeChangeFlat P T X := by
  refine .of_forall fun ω s u h1 h2 ↦ ?_
  have h : u = T s ω := by
    rcases eq_or_ne s 0 with rfl | hs
    · rw [hT0] at h2 ⊢
      exact le_antisymm h2 zero_le
    · refine le_antisymm h2 ?_
      have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs⟩
      have hlim : Tendsto (fun r ↦ T r ω) (𝓝[<] s) (𝓝 (T s ω)) := ((hTc ω).tendsto s).mono_left nhdsWithin_le_nhds
      have hle : ∀ᶠ r in 𝓝[<] s, T r ω ≤ u := eventually_nhdsWithin_of_forall fun r hr ↦ h1 r hr
      exact le_of_tendsto hlim hle
  rw [h]

/-- The path `Z` read at the time change `T`, as a path in the space of vectors with one coordinate.
-/
private def changedPath (Z : Ω → ContinuousPath ℝ) (T : ℝ≥0 → Ω → ℝ≥0) (hTc : ∀ ω, Continuous fun t ↦ T t ω) (ω : Ω) :
    C(ℝ≥0, Fin 1 → ℝ) :=
  ⟨fun t _ ↦ (Z ω).1 (T t ω), continuous_pi fun _ ↦ (Z ω).2.comp (hTc ω)⟩

/-- A Brownian motion read at a continuous time change `T` with `T_t = ∫_0^t σ(Z_{T_s})² ds` solves
the equation `dX = σ(X) dB`. -/
private lemma isWeakSolutionLaw_changedPath [IsProbabilityMeasure P] [𝓖.IsRightContinuous] (hc : 𝓖.IsCompleteFor P) {σ : ℝ → ℝ}
    (hs : Measurable σ) {Z : Ω → ContinuousPath ℝ} (hZ : ∀ t, Measurable[𝓖 t] fun ω ↦ (Z ω).1 t)
    (hM : IsContinuousLocalMartingale 𝓖 P fun t ω ↦ (Z ω).1 t - (Z ω).1 0)
    (hq : IsCovariation 𝓖 P (fun t ω ↦ (Z ω).1 t - (Z ω).1 0) (fun t ω ↦ (Z ω).1 t - (Z ω).1 0) fun t _ ↦ (t : ℝ))
    {T : ℝ≥0 → Ω → ℝ≥0} (hT : IsFiniteTimeChange 𝓖 T) (hTc : ∀ ω, Continuous fun t ↦ T t ω) (hT0 : ∀ ω, T 0 ω = 0)
    (hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖σ ((Z ω).1 (T s ω))‖ₑ ^ 2 ∂lebesgueNNReal = (T t ω : ℝ≥0∞)) :
    IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) (P.map (changedPath Z T hTc)) := by
  have hrc : hT.filtration.IsRightContinuous :=
    (Internal.StochasticCalculus.isRightContinuous_and_isCompleteFor_timeChange (P := P) hT).1 inferInstance
  have hcT : hT.filtration.IsCompleteFor P := (Internal.StochasticCalculus.isRightContinuous_and_isCompleteFor_timeChange hT).2 hc
  have h0 (ω : Ω) : (Z ω).1 (T 0 ω) = (Z ω).1 0 := by rw [hT0]
  -- the changed motion and its square minus the changed time are local martingales
  have hM' : IsContinuousLocalMartingale hT.filtration P fun t ω ↦ (Z ω).1 (T t ω) - (Z ω).1 0 :=
    Internal.StochasticCalculus.isLocalMartingale_comp_timeChange hc hT hM (isTimeChangeFlat hTc hT0 _)
  have hD : IsContinuousLocalMartingale 𝓖 P
      fun t ω ↦ ((Z ω).1 t - (Z ω).1 0) * ((Z ω).1 t - (Z ω).1 0) - (t : ℝ) := by
    refine ⟨hq.isLocalMartingale, .of_forall fun ω ↦ ?_⟩
    have h := (Z ω).2.sub (continuous_const (y := (Z ω).1 0))
    exact (h.mul h).sub NNReal.continuous_coe
  have hD' := Internal.StochasticCalculus.isLocalMartingale_comp_timeChange hc hT hD (isTimeChangeFlat hTc hT0 _)
  have hq' : IsCovariation hT.filtration P (fun t ω ↦ (Z ω).1 (T t ω) - (Z ω).1 0) (fun t ω ↦ (Z ω).1 (T t ω) - (Z ω).1 0)
      fun t ω ↦ (T t ω : ℝ) := by
    refine ⟨.of_forall fun ω ↦ NNReal.continuous_coe.comp (hTc ω), .of_forall fun ω ↦ by simp [hT0], .of_forall fun ω ↦ ?_,
      hD'.toIsLocalMartingale⟩
    have hmono : Monotone fun t ↦ (T t ω : ℝ) := fun _ _ h ↦ NNReal.coe_le_coe.2 (hT.mono ω h)
    exact (hmono.monotoneOn _).locallyBoundedVariationOn
  have hV : Indistinguishable P (fun t ω ↦ (T t ω : ℝ)) fun t ω ↦ ∫ s in Set.Ioc 0 t, σ (changedPath Z T hTc ω s 0) ^ 2 ∂lebesgueNNReal := by
    filter_upwards [hint] with ω hω t
    have hm : Measurable fun s ↦ σ ((Z ω).1 (T s ω)) ^ 2 := (hs.comp ((Z ω).2.comp (hTc ω)).measurable).pow_const 2
    change (T t ω : ℝ) = ∫ s in Set.Ioc 0 t, σ ((Z ω).1 (T s ω)) ^ 2 ∂lebesgueNNReal
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun s ↦ sq_nonneg _) hm.aestronglyMeasurable]
    have he (s : ℝ≥0) : ENNReal.ofReal (σ ((Z ω).1 (T s ω)) ^ 2) = ‖σ ((Z ω).1 (T s ω))‖ₑ ^ 2 := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp only [he, hω t, ENNReal.coe_toReal]
  have hMi : Indistinguishable P (fun t ω ↦ (Z ω).1 (T t ω) - (Z ω).1 0)
      fun t ω ↦ changedPath Z T hTc ω t 0 - changedPath Z T hTc ω 0 0 := by
    refine .of_forall fun ω t ↦ ?_
    change (Z ω).1 (T t ω) - (Z ω).1 0 = (Z ω).1 (T t ω) - (Z ω).1 (T 0 ω)
    rw [h0]
  have hZs : StronglyAdapted 𝓖 fun t ω ↦ (Z ω).1 t := fun t ↦ (hZ t).stronglyMeasurable
  have had := Internal.StochasticCalculus.stronglyAdapted_comp_timeChange hT hZs fun ω ↦ (Z ω).2
  refine ScalarBracket.weak (F := hT.filtration) hcT hs
    (fun t ↦ @Measurable.of_eval _ _ _ (hT.filtration t) _ _ fun _ ↦ (had t).measurable) ?_
    (StochasticCalculus.IsContinuousLocalMartingale.congr hcT hM' hMi)
    (StochasticCalculus.IsCovariation.congr hcT hq' hMi hMi hV)
  filter_upwards [hint] with ω hω t
  exact (hω t).trans_lt ENNReal.coe_lt_top

end TimeChange

/-! ### The Brownian motion with a given initial law -/

/-- For every probability measure `μ` on the vectors with one coordinate, there is a continuous
process `Z` on a complete filtered space which starts from a variable of law `μ` and whose
increments are those of a Brownian motion for the filtration. Its law is the mixture of the Brownian
laws. -/
private lemma exists_brownian {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W) (μ : Measure (Fin 1 → ℝ))
    [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓖 : Filtration ℝ≥0 m) (Z : Ω → ContinuousPath ℝ),
      IsProbabilityMeasure P ∧ 𝓖.IsRightContinuous ∧ 𝓖.IsCompleteFor P ∧ Measurable Z ∧ (∀ t, Measurable[𝓖 t] fun ω ↦ (Z ω).1 t) ∧
        IsContinuousLocalMartingale 𝓖 P (fun t ω ↦ (Z ω).1 t - (Z ω).1 0) ∧
        IsCovariation 𝓖 P (fun t ω ↦ (Z ω).1 t - (Z ω).1 0) (fun t ω ↦ (Z ω).1 t - (Z ω).1 0) (fun t _ ↦ (t : ℝ)) ∧
        P.map Z = (μ.map fun y ↦ y 0).bind W ∧ P.map (fun ω (_ : Fin 1) ↦ (Z ω).1 0) = μ := by
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 1 → ℝ)) := Filtration.const ℝ≥0 inferInstance le_rfl
  have h𝓕 : 𝓕.IsRightContinuous := ⟨fun t A hA ↦ 𝓕.rightCont.le t A hA⟩
  obtain ⟨Ω, m, P, 𝓖, π, B, hP, hext, hB, -⟩ := Internal.BrownianCalculus.exists_isStandardExtensionBy_brownian (P := μ) (𝓕 := 𝓕) 1
  have hrc := hext.isRightContinuous
  have hc := hext.isCompleteFor
  have hπ : Measurable[𝓖 0] π := measurable_iff_comap_le.2 (hext.isStandardExtension.le 0)
  have hπ0 : Measurable[𝓖 0] fun ω ↦ π ω 0 := (measurable_pi_apply 0).comp hπ
  let b : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω 0
  have hb : IsFiltrationBrownianReal 𝓖 P b := Internal.BrownianCalculus.isFiltrationBrownianReal_coord hB 0
  have hb0 : ∀ᵐ ω ∂P, b 0 ω = 0 := hb.isBrownianReal.eval_zero_ae_eq_zero
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ π ω 0 + (b t ω - b 0 ω)
  have hX0 : X 0 = fun ω ↦ π ω 0 := by
    funext ω
    simp [X]
  have hXd (t : ℝ≥0) (ω : Ω) : X t ω - X 0 ω = b t ω - b 0 ω := by simp [X]
  have hXB : IsBrownianReal (fun t ω ↦ X t ω - X 0 ω) P := by
    simp only [hXd]
    refine ⟨hb.isBrownianReal.toIsPreBrownianReal.congr fun t ↦ ?_, ?_⟩
    · filter_upwards [hb0] with ω hω
      rw [hω, sub_zero]
    · filter_upwards [hb.isBrownianReal.cont] with ω hω using hω.sub continuous_const
  have hXm : Measurable (X 0) := by
    rw [hX0]
    exact hπ0.mono (𝓖.le 0) le_rfl
  have hXi : IndepFun (X 0) (fun ω t ↦ X t ω - X 0 ω) P := by
    simp only [hXd]
    rw [hX0, IndepFun_iff_Indep]
    have h := (hb.hasIndepFutureIncrements.indep 0).symm
    simp only [zero_add] at h
    exact indep_of_indep_of_le_left h hπ0.comap_le
  obtain ⟨Z, hZm, hZX, hZlaw⟩ := BrownianLift.lift hXm hXB hXi hW
  have hXa : StronglyAdapted 𝓖 X := fun t ↦
    ((hπ0.mono (𝓖.mono zero_le) le_rfl).add ((hb.hasIndepFutureIncrements.adapted t).sub
      ((hb.hasIndepFutureIncrements.adapted 0).mono (𝓖.mono zero_le) le_rfl))).stronglyMeasurable
  have hZa := Internal.StochasticCalculus.stronglyAdapted_of_indistinguishable (Y := fun t ω ↦ (Z ω).1 t) hc hXa
    (hZX.mono fun ω hω t ↦ (hω t).symm)
  have hbZ : Indistinguishable P b fun t ω ↦ (Z ω).1 t - (Z ω).1 0 := by
    filter_upwards [hZX, hb0] with ω hω h0 t
    rw [hω t, hω 0, hXd, h0, sub_zero]
  obtain ⟨hbM, hbC⟩ := Internal.StochasticCalculus.isCovariation_brownian hb.isBrownianReal hb.hasIndepFutureIncrements
  refine ⟨Ω, m, P, 𝓖, Z, hP, hrc, hc, hZm, fun t ↦ (hZa t).measurable, StochasticCalculus.IsContinuousLocalMartingale.congr hc hbM hbZ,
    StochasticCalculus.IsCovariation.congr hc hbC hbZ hbZ (.of_forall fun _ _ ↦ rfl), ?_, ?_⟩
  · rw [hZlaw, hX0, ← hext.measurePreserving.map_eq,
      Measure.map_map (measurable_pi_apply 0) hext.measurePreserving.measurable]
    rfl
  · rw [← hext.measurePreserving.map_eq]
    refine Measure.map_congr ?_
    filter_upwards [hZX] with ω hω
    funext i
    rw [hω 0, hX0, Subsingleton.elim i 0]

/-- Suppose that `σ` vanishes on the singular set of `σ⁻²`. For every initial law `μ`, the equation
`dX = σ(X) dB` has a weak solution law `Q` with initial law `μ`: that of a Brownian motion read at
the inverse of the clock `∫ L^y σ(y)⁻² dy`. If `μ` is the unit mass at a nonsingular point `x`, then
`Q` does not charge the constant path `x`. -/
theorem build {σ : ℝ → ℝ} {W : Kernel ℝ (ContinuousPath ℝ)} (hs : Measurable σ)
    (hz : (reciprocalSquareMeasure σ).singularitySet ⊆ {x | σ x = 0}) (hW : IsRealBrownianFamily W) (μ : Measure (Fin 1 → ℝ))
    [IsProbabilityMeasure μ] :
    ∃ Q, IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) Q ∧ Q.map (fun x ↦ x 0) = μ ∧
      ∀ x : ℝ, μ = Measure.dirac (fun _ ↦ x) → x ∉ (reciprocalSquareMeasure σ).singularitySet → Q {z | ∀ t, z t 0 = x} = 0 := by
  obtain ⟨Ω, m, P, 𝓖, Z, hP, hrc, hc, hZm, hZa, hM, hq, hlaw, hinit⟩ := exists_brownian hW μ
  let ν := reciprocalSquareMeasure σ
  have hμ0 : IsProbabilityMeasure (μ.map fun y : Fin 1 → ℝ ↦ y 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  have hchange := ReciprocalClock.change hs hz hW (μ.map fun y : Fin 1 → ℝ ↦ y 0)
  rw [← hlaw] at hchange
  replace hchange := ae_of_ae_map hZm.aemeasurable hchange
  have hocc := BrownianLift.good hW (μ.map fun y : Fin 1 → ℝ ↦ y 0)
  rw [← hlaw] at hocc
  replace hocc := ae_of_ae_map hZm.aemeasurable hocc
  obtain ⟨T, hT, hTc, hT0, hTe⟩ := exists_timeChange hc hZa ν (by
    filter_upwards [hchange, hocc] with ω h1 h2
    exact ⟨inv_lt_top h2 h1.2.2.1 h1.2.2.2.1, h1.1, h1.2.1, h1.2.2.1⟩)
  have hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖σ ((Z ω).1 (T s ω))‖ₑ ^ 2 ∂lebesgueNNReal = (T t ω : ℝ≥0∞) := by
    filter_upwards [hchange, hTe] with ω h1 h2 t
    simp only [h2]
    exact h1.2.2.2.2 t
  have hXm : AEMeasurable (changedPath Z T hTc) P := by
    refine Internal.FunctionalConvergence.aemeasurable_continuousMap_of_eval fun t ↦ ?_
    have hZs : StronglyAdapted 𝓖 fun t ω ↦ (Z ω).1 t := fun t ↦ (hZa t).stronglyMeasurable
    have had := Internal.StochasticCalculus.stronglyAdapted_comp_timeChange hT hZs fun ω ↦ (Z ω).2
    exact (measurable_pi_iff.2 fun _ ↦ (had t).measurable.mono (hT.filtration.le t) le_rfl).aemeasurable
  refine ⟨P.map (changedPath Z T hTc), isWeakSolutionLaw_changedPath hc hs hZa hM hq hT hTc hT0 hint, ?_, fun x hx hxs ↦ ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_eval 0).aemeasurable hXm]
    rw [← hinit]
    refine Measure.map_congr (.of_forall fun ω ↦ ?_)
    funext i
    change (Z ω).1 (T 0 ω) = (Z ω).1 0
    rw [hT0]
  · have hset : {z : C(ℝ≥0, Fin 1 → ℝ) | ∀ t, z t 0 = x} = {ContinuousMap.const _ fun _ ↦ x} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h t ↦ by rw [h]; rfl⟩
      ext t i
      rw [Subsingleton.elim i 0]
      exact h t
    have hmap : P.map Z = W x := by
      rw [hlaw, hx, Measure.map_dirac' (measurable_pi_apply 0), Measure.dirac_bind W.measurable]
    have hne := ae_of_ae_map hZm.aemeasurable (hmap.symm ▸ ae_not_constant hW hxs)
    rw [Measure.map_apply_of_aemeasurable hXm (hset ▸ measurableSet_singleton _), measure_eq_zero_iff_ae_notMem]
    filter_upwards [hne, hchange, hTe] with ω h1 h2 h3 h4
    refine h1 h2.2.2.2.1 fun t ↦ ?_
    rw [← h3 t]
    exact h4 t

end ForwardClock

/-- [kallenberg2021], Theorem 33.1 (i) (Engelbert and Schmidt): weak existence holds for the
equation `dX = σ(X) dB` and every initial law iff `S_σ ⊆ N_σ`, where `S_σ` is the set of the points
near which `σ⁻²` is not integrable, and `N_σ` is the set of the zeros of `σ`. -/
theorem forall_weakExistence_iff_singularitySet_subset {σ : ℝ → ℝ} (hσ : Measurable σ) :
    (∀ μ : Measure (Fin 1 → ℝ), IsProbabilityMeasure μ → WeakExistence (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) μ) ↔
      (reciprocalSquareMeasure σ).singularitySet ⊆ {x | σ x = 0} := by
  constructor
  · intro h x hx
    obtain ⟨Q, hQ, hQ0⟩ := h (Measure.dirac fun _ ↦ x) inferInstance
    have h0m : Measurable fun z : C(ℝ≥0, Fin 1 → ℝ) ↦ z 0 := ContinuousMap.measurable_eval 0
    have h0 : ∀ᵐ z ∂Q, z 0 = fun _ ↦ x := by
      refine ae_of_ae_map (p := fun y ↦ y = fun _ ↦ x) h0m.aemeasurable ?_
      rw [hQ0, ae_dirac_eq]
      exact rfl
    have hne : (ae Q).NeBot := by
      rw [ae_neBot]
      rintro rfl
      rw [Measure.map_zero] at hQ0
      exact IsProbabilityMeasure.ne_zero _ hQ0.symm
    obtain ⟨z, hz, hz0⟩ := ((BackwardClock.necessary hQ).and h0).exists
    rw [hz0] at hz
    exact hz hx
  · intro h μ hμ
    obtain ⟨W, hW⟩ := exists_isRealBrownianFamily
    obtain ⟨Q, hQ, hQ0, -⟩ := ForwardClock.build hσ h hW μ
    exact ⟨Q, hQ, hQ0⟩

end Kallenberg.Internal.OneDimensionalDiffusions
