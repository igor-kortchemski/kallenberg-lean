/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.NoiseSpace
public import Kallenberg.Internal.Semimartingales.Pullback
public import Kallenberg.Internal.Semimartingales.JumpLimit
public import Kallenberg.Internal.Semimartingales.DriftJumps
-- `import all` for the private `isCadlag_coord`
import all Kallenberg.Internal.Semimartingales.DriftJumps
-- `import all` for the private `measurable_coord`
import all Kallenberg.Internal.Semimartingales.NoiseSpace
public import Kallenberg.Internal.Semimartingales.EnergyStops
import Kallenberg.Internal.PointProcesses.MarkedSymmetryChecks
import Kallenberg.Internal.LevyProcesses.CadlagPaths
import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure
import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
import Kallenberg.Internal.LevyProcesses.SigmaFields
import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Auxiliary results: Characteristics in both filtrations

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`.

On a standard extension, a process `Y` is built from the drivers `W` and `ζ`, as the sum of `W`, of
the compensated sum of the points of `ζ`, and of the drift. It has the given local characteristics
for the filtration of the extension, and also for a larger filtration whose initial σ-field contains
all the events of the original space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.InitialEnlargement

variable {d : ℕ}

local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-! ### Paths in `ℝᵈ` -/

/-! ### The mark over a time -/

/-- Over the time of a point `(s, v)` of a measure with integer masses, and mass at most `1` at the
time `s`, the measure of the marks is `δ_v`. -/
private lemma marksOver_eq_dirac {μ : Measure 𝐉} (hp : μ.IsPointMeasure) {s : ℝ≥0} (hle : μ ({s} ×ˢ Set.univ) ≤ 1) {v : JumpVector 𝐄}
    (hv : μ {(s, v)} ≠ 0) : μ.marksOver {s} = Measure.dirac v := by
  have h1 : 1 ≤ μ {(s, v)} := by
    obtain ⟨n, hn⟩ := hp {(s, v)} (measurableSet_singleton _) Bornology.isBounded_singleton
    rw [hn] at hv ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hv)
  ext B hB
  rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable μ hB, Measure.dirac_apply' _ hB]
  by_cases hvB : v ∈ B
  · rw [Set.indicator_of_mem hvB, Pi.one_apply]
    refine le_antisymm ((measure_mono (Set.prod_mono subset_rfl (Set.subset_univ B))).trans hle) (h1.trans (measure_mono ?_))
    rintro _ rfl
    exact ⟨rfl, hvB⟩
  · rw [Set.indicator_of_notMem hvB]
    have hd : Disjoint ({s} ×ˢ B) ({(s, v)} : Set 𝐉) := Set.disjoint_singleton_right.2 fun h ↦ hvB h.2
    have h2 : μ ({s} ×ˢ B) + μ {(s, v)} ≤ 1 := by
      rw [← measure_union hd (measurableSet_singleton _)]
      refine (measure_mono (Set.union_subset (Set.prod_mono subset_rfl (Set.subset_univ B)) ?_)).trans hle
      rintro _ rfl
      exact ⟨rfl, trivial⟩
    have h3 : μ ({s} ×ˢ B) + 1 ≤ 0 + 1 := by simpa using (add_le_add_right h1 _).trans h2
    exact le_antisymm (ENNReal.le_of_add_le_add_right ENNReal.one_ne_top h3) zero_le

/-- A path whose jump, at every time, is the sum of the small and of the large mark of a point
measure has this point measure as jump point measure. -/
private lemma eq_jumpPointMeasure {μ : Measure 𝐉} (hp : μ.IsPointMeasure) (hb : μ.IsBoundedlyFinite) (h0 : μ ({0} ×ˢ Set.univ) = 0)
    (hle : ∀ s, μ ({s} ×ˢ Set.univ) ≤ 1) {y : ℝ≥0 → 𝐄} (hy : IsCadlag y)
    (hj : ∀ s, pathJump y s = μ.siteMean s + ∫ z in {z : JumpVector 𝐄 | 1 < ‖z.val‖}, z.val ∂μ.marksOver {s}) : μ = jumpPointMeasure y := by
  refine Kallenberg.Internal.LevyProcesses.eq_jumpPointMeasure_of_forall_pathJump hp hb h0 hle hy (fun s _ v hv ↦ ?_) fun s _ hs ↦ ?_
  · rw [hj, Measure.siteMean, marksOver_eq_dirac hp (hle s) hv]
    classical
    rw [setIntegral_dirac, setIntegral_dirac]
    by_cases h : ‖v.val‖ ≤ 1
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  · have hz : μ.marksOver {s} = 0 := by
      rw [← Measure.measure_univ_eq_zero, Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable μ MeasurableSet.univ, hs]
    rw [hj, Measure.siteMean, hz]
    simp

/-! ### The characteristics of the sum -/

section Sum

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- For a complete filtration, a function almost surely equal to a measurable one is measurable. -/
private lemma measurable_of_ae_eq {𝓕 : Filtration ℝ≥0 m} (hf : 𝓕.IsCompleteFor P) {t : ℝ≥0} {E : Type*} [MeasurableSpace E] {f g : Ω → E}
    (hg : Measurable[𝓕 t] g) (h : f =ᵐ[P] g) : Measurable[𝓕 t] f := by
  intro B hB
  have hN : P {ω | f ω ≠ g ω} = 0 := h
  have e : f ⁻¹' B = (g ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (f ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω <;> simp [hω]
  rw [e]
  exact @MeasurableSet.union _ (𝓕 t) _ _ (@MeasurableSet.diff _ (𝓕 t) _ _ (hg hB) (hf.measurableSet_of_null t _ hN))
    (hf.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right hN))

/-- The local characteristics of a sum `W + (D + L) + A`, for a filtration `𝓗` that contains `𝓖`.
Here `W` is a continuous local martingale, `L` is the sum of the large jumps of a point process `ζ`,
the process `D` is indistinguishable from a purely discontinuous local `L²`-martingale `D'`, and `A`
is the drift of some special semi-martingale for the smaller filtration `𝓖`. It is assumed that `ζ`
is the jump point process of the sum. -/
private lemma characteristics [IsProbabilityMeasure P] {𝓖 𝓗 : Filtration ℝ≥0 m} [𝓗.IsRightContinuous] (hf : 𝓗.IsCompleteFor P)
    (hle : ∀ t, 𝓖 t ≤ 𝓗 t) {ζ ν : Ω → Measure 𝐉} {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {W D D' L A : ℝ≥0 → Ω → 𝐄}
    (hc : IsCompensatorMeasure 𝓗 P ζ ν) (hW : ∀ i, IsContinuousLocalMartingale 𝓗 P fun t ω ↦ W t ω i) (hW0 : ∀ᵐ ω ∂P, W 0 ω = 0)
    (hC : ∀ i j, IsCovariation 𝓗 P (fun t ω ↦ W t ω i) (fun t ω ↦ W t ω j) fun t ω ↦ C t ω i j)
    (hL : L = fun t ω ↦ ∫ p in MeasureTheory.largeJumps 𝐄 t, p.2.val ∂ζ ω) (hLa : Adapted 𝓗 L)
    (hLv : ∀ i, HasLocallyFiniteVariation P fun t ω ↦ L t ω i) (hLc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω)
    (hDa : ∀ i t, Measurable[𝓖 t] fun ω ↦ D t ω i) (hD0 : ∀ᵐ ω ∂P, D' 0 ω = 0) (hDD : ∀ᵐ ω ∂P, ∀ t, D t ω = D' t ω)
    (hD : ∀ i, IsLocalL2Martingale 𝓗 P (fun t ω ↦ D' t ω i) ∧ IsPurelyDiscontinuousSemimartingale 𝓗 P fun t ω ↦ D' t ω i)
    (hA : ∀ i, ∃ Z N : ℝ≥0 → Ω → ℝ, IsSpecialSemimartingaleDecomposition 𝓖 P Z N fun t ω ↦ A t ω i)
    (hY : ∀ᵐ ω ∂P, ζ ω = jumpMeasure (fun t ω ↦ W t ω + (D t ω + L t ω) + A t ω) ω) :
    IsLocalCharacteristics 𝓗 P (fun t ω ↦ W t ω + (D t ω + L t ω) + A t ω) ν C A := by
  have hL0 (ω : Ω) : L 0 ω = 0 := by
    have h : MeasureTheory.largeJumps 𝐄 0 = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦ by simpa using hp.1
    rw [hL]
    simp only [h, Measure.restrict_empty, integral_zero_measure]
  have hLa' (i : Fin d) : Adapted 𝓗 fun t ω ↦ L t ω i := fun t ↦ (NoiseSpace.measurable_coord i).comp (hLa t)
  choose Z N hZ using hA
  have hAa (i : Fin d) : Adapted 𝓗 fun t ω ↦ A t ω i := fun t ↦ ((hZ i).adapted_variation t).mono (hle t) le_rfl
  have hYa (i : Fin d) : Adapted 𝓗 fun t ω ↦ (W t ω + (D t ω + L t ω) + A t ω) i := fun t ↦
    (((hW i).stronglyAdapted t).measurable.add (((hDa i t).mono (hle t) le_rfl).add (hLa' i t))).add (hAa i t)
  have hD' (i : Fin d) := (isLocalMartingale_and_linear_of_isLocalL2Martingale hf (hD i).1 (hD i).1).1
  have hWc (i : Fin d) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ W t ω i := (hW i).continuous.mono fun ω h ↦ h.isCadlag
  have hLc' (i : Fin d) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω i := hLc.mono fun ω h ↦ DriftJumps.isCadlag_coord h i
  have hM (i : Fin d) : IsLocalMartingale 𝓗 P fun t ω ↦ W t ω i + D' t ω i :=
    Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.add hf (hW i).toIsLocalMartingale (hD' i).1 ((hWc i).mono fun ω h ↦ h.isRightContinuous)
      ((hD' i).2.1.mono fun ω h ↦ h.isRightContinuous)
  have hMc (i : Fin d) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ W t ω i + D' t ω i := by
    filter_upwards [hWc i, (hD' i).2.1] with ω h1 h2 using h1.fun_add h2
  have hA0 (i : Fin d) : ∀ᵐ ω ∂P, A 0 ω i = 0 := (hZ i).zero_variation
  have hB (i : Fin d) : HasLocallyFiniteVariation P fun t ω ↦ L t ω i + A t ω i :=
    Kallenberg.Internal.StochasticCalculus.hasLocallyFiniteVariation_add (hLv i) (hZ i).hasLocallyFiniteVariation
  have hBc (i : Fin d) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω i + A t ω i := by
    filter_upwards [hLc' i, (hZ i).isCadlag_variation] with ω h1 h2 using h1.fun_add h2
  have hY0 (i : Fin d) : ∀ᵐ ω ∂P, (W 0 ω + (D 0 ω + L 0 ω) + A 0 ω) i = 0 := by
    filter_upwards [hW0, hD0, hDD, hA0 i] with ω h1 h2 h3 h4
    simp [h1, h3 0, h2, hL0 ω, h4]
  have hlarge : ∀ᵐ ω ∂P, ∀ t, largeJumpSum (fun t ω ↦ W t ω + (D t ω + L t ω) + A t ω) t ω = L t ω := by
    filter_upwards [hY] with ω h t
    rw [largeJumpSum, ← h, hL]
  refine ⟨⟨ζ, hY, hc⟩, ⟨W, fun i ↦ ⟨⟨fun t ω ↦ W t ω i + D' t ω i, fun t ω ↦ L t ω i + A t ω i, ?_⟩, hW i, ?_, ?_⟩, hC⟩, fun i ↦
    ⟨fun t ω ↦ W t ω i + D' t ω i, ?_⟩⟩
  · refine ⟨hYa i, hM i, hMc i, fun t ↦ (hLa' i t).add (hAa i t), hBc i, ?_, hB i, ?_⟩
    · filter_upwards [hA0 i] with ω h
      simp [hL0 ω, h]
    · filter_upwards [hDD] with ω h t
      simp only [PiLp.add_apply, h t]
      ring
  · filter_upwards [hW0] with ω h
    simp [h]
  · have hpd := isPurelyDiscontinuousSemimartingale_linear hf (hD i).2
      (isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation (A := fun t ω ↦ L t ω i + A t ω i)
        (fun t ↦ (hLa' i t).add (hAa i t)) (hBc i) (hB i)) 1 1
    refine IsPurelyDiscontinuousSemimartingale.congr hf hpd ?_
    filter_upwards [hDD, hY0 i] with ω h h0 t
    rw [h0]
    simp only [PiLp.add_apply, h t]
    ring
  · obtain ⟨V, hV, hAV⟩ := (hZ i).isPredictableProcess
    obtain ⟨τ, hτ, hi⟩ := (hZ i).hasLocallyIntegrableVariation.exists_localizing
    refine ⟨⟨fun t ↦ ?_, hM i, hMc i, hAa i, (hZ i).isCadlag_variation, hA0 i, (hZ i).hasLocallyFiniteVariation, ?_⟩,
      ⟨V, StronglyMeasurable.mono hV (Kallenberg.Internal.LevyProcesses.predictable_mono_of_le hle), hAV⟩, (hZ i).hasLocallyFiniteVariation,
      τ, ⟨⟨fun n t ↦ hle t _ (hτ.isStoppingTime n t), hτ.tendsto_top⟩, hτ.mono⟩, hi⟩
    · refine ((hYa i t).sub ((hYa i 0).mono (𝓗.mono zero_le) le_rfl)).sub (measurable_of_ae_eq hf (hLa' i t) ?_)
      filter_upwards [hlarge] with ω h
      rw [h t]
    · filter_upwards [hDD, hY0 i, hlarge] with ω h h0 hl t
      rw [h0, hl t]
      simp only [PiLp.add_apply, h t]
      ring

end Sum

/-- A tangential copy of a semi-martingale `X` in `ℝᵈ` with the local characteristics `(ν, C, A)`,
on a standard extension `𝓖` of the filtration. The process `Y`, `0` at time `0`, has the
characteristics of `X` for `𝓖`, and also for a larger filtration `𝓗` whose initial σ-field contains
all the events of the original space. -/
theorem copy {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hf : 𝓕.IsCompleteFor P) (hx : IsLocalCharacteristics 𝓕 P X ν C A) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓖 𝓗 : Filtration ℝ≥0 m') (π : Ω' → Ω) (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ IsStandardExtensionBy 𝓕 P 𝓖 P' π ∧ 𝓗.IsRightContinuous ∧ 𝓗.IsCompleteFor P' ∧ (∀ t, 𝓖 t ≤ 𝓗 t) ∧
      MeasurableSpace.comap π m ≤ 𝓗 0 ∧
      IsLocalCharacteristics 𝓖 P' (fun t ↦ X t ∘ π) (ν ∘ π) (fun t ↦ C t ∘ π) (fun t ↦ A t ∘ π) ∧ (∀ᵐ a ∂P', Y 0 a = 0) ∧
      ∀ F ∈ ({𝓖, 𝓗} : Set (Filtration ℝ≥0 m')), IsLocalCharacteristics F P' Y (ν ∘ π) (fun t ↦ C t ∘ π) (fun t ↦ A t ∘ π) := by
  obtain ⟨Ω', m', P', 𝓖, 𝓗, π, W, ζ, hP', e, hHr, hHc, hle, h0, hp, hW0, hdr⟩ := NoiseSpace.drivers hf hx
  have hGr := e.isRightContinuous
  have hGc := e.isCompleteFor
  have hx' := Pullback.triple hf e hx
  have hE := EnergyStops.finite hGc hx'
  obtain ⟨hcG, hWG, hCG⟩ := hdr 𝓖 (Or.inl rfl)
  obtain ⟨hcH, hWH, hCH⟩ := hdr 𝓗 (Or.inr rfl)
  obtain ⟨hLa, hLv, hLc, D, hD, hDl, hDt⟩ := JumpLimit.limit hGc hcG hp hE
  obtain ⟨hLa', -, -, D', hD', hDl', hDt'⟩ := JumpLimit.limit hHc hcH hp hE
  set L : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ ∫ p in MeasureTheory.largeJumps (EuclideanSpace ℝ (Fin d)) t, p.2.val ∂ζ ω with hL
  have hDD : ∀ᵐ ω ∂P', ∀ t, D t ω = D' t ω := by
    refine Kallenberg.Internal.LevyProcesses.ae_eq_of_forall_ae_eq_of_isRightContinuous (hD.mono fun ω h ↦ h.2.1.isRightContinuous)
      (hD'.mono fun ω h ↦ h.2.1.isRightContinuous) fun t ↦ ?_
    filter_upwards [Kallenberg.Internal.LevyProcesses.tendstoInMeasure_ae_unique_of_neBot (hDt t) (hDt' t)] with ω h
    exact add_right_cancel h
  have hA (i : Fin d) : ∃ Z N : ℝ≥0 → Ω' → ℝ, IsSpecialSemimartingaleDecomposition 𝓖 P' Z N fun t ω ↦ (A t ∘ π) ω i :=
    ⟨_, hx'.exists_isSpecialSemimartingaleDecomposition i⟩
  have hAc : ∀ᵐ ω ∂P', IsCadlag fun t ↦ (A t ∘ π) ω := by
    choose Z N hZ using hA
    filter_upwards [ae_all_iff.2 fun i ↦ (hZ i).isCadlag_variation] with ω h using (isCadlag_pi h).continuous_comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  have hA0 : ∀ᵐ ω ∂P', (A 0 ∘ π) ω = 0 := by
    choose Z N hZ using hA
    filter_upwards [ae_all_iff.2 fun i ↦ (hZ i).zero_variation] with ω h
    exact PiLp.ext h
  have hY : ∀ᵐ ω ∂P', ζ ω = jumpMeasure (fun t ω ↦ W t ω + (D t ω + L t ω) + (A t ∘ π) ω) ω := by
    filter_upwards [hp.ae_isPointMeasure, hp.ae_le_one, hD, hLc, hAc, (DriftJumps.drift hGc hx').1, ae_all_iff.2 fun i ↦ (hWG i).continuous] with
      ω h1 h2 h3 h4 h5 h6 h7
    have hWc : Continuous fun t ↦ W t ω := (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp (continuous_pi h7)
    have hDL : IsCadlag fun t ↦ D t ω + L t ω := h3.2.1.fun_add h4
    refine eq_jumpPointMeasure h1 (hcG.source.isBoundedlyFinite ω) (hcG.source.measure_zero ω) h2 ((hWc.isCadlag.fun_add hDL).fun_add h5) fun s ↦ ?_
    rw [Kallenberg.Internal.LevyProcesses.pathJump_add_of_isCadlag (hWc.isCadlag.fun_add hDL) h5,
      Kallenberg.Internal.LevyProcesses.pathJump_add_of_isCadlag hWc.isCadlag hDL, Kallenberg.Internal.LevyProcesses.pathJump_eq_zero_of_continuous hWc, h3.2.2 s, h6 s]
    abel
  have hDa (i : Fin d) (t : ℝ≥0) : Measurable[𝓖 t] fun ω ↦ D t ω i := ((hDl i).1.stronglyAdapted t).measurable
  refine ⟨Ω', m', P', 𝓖, 𝓗, π, fun t ω ↦ W t ω + (D t ω + L t ω) + (A t ∘ π) ω, hP', e, hHr, hHc, hle, h0, hx', ?_, ?_⟩
  · filter_upwards [hW0, hD, hA0] with ω h1 h2 h3
    have h : MeasureTheory.largeJumps (EuclideanSpace ℝ (Fin d)) 0 = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦ by simpa using hp.1
    rw [h1, h2.1, h3, hL]
    simp only [h, Measure.restrict_empty, integral_zero_measure, add_zero]
  · rintro F (rfl | hF)
    · exact characteristics hGc (fun _ ↦ le_rfl) hcG hWG hW0 hCG hL hLa hLv hLc hDa (hD.mono fun ω h ↦ h.1) (ae_of_all _ fun _ _ ↦ rfl) hDl hA hY
    · obtain rfl : F = 𝓗 := hF
      exact characteristics hHc hle hcH hWH hW0 hCH hL hLa' hLv hLc hDa (hD'.mono fun ω h ↦ h.1) hDD hDl' hA hY

end Kallenberg.Internal.Semimartingales.InitialEnlargement
