/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.Markov.Shift
-- `import all` for the private `measurable_shift_pathFiltration`, `pathFiltration`
import all Kallenberg.Internal.Markov.Shift
public import Kallenberg.Internal.PotentialTheory.ExcessivePathContinuity
-- `import all` for the private `map_eval_bind_absolutelyContinuous_volume`, `map_restrict_shift_eq_bind`
import all Kallenberg.Internal.PotentialTheory.ExcessivePathContinuity
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws

/-! # Auxiliary results: Reindexed filtration and restricted laws

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExcessiveFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.ShiftFields

/-- The filtration `t ↦ 𝓕 (t + h)` obtained by shifting the right-continuous path filtration by a
nonnegative time `h` is right-continuous. -/
theorem isRightContinuous_shiftedPathFiltration {d : ℕ} (h : ℝ≥0) :
    (((Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous).reindex
      (fun t ↦ t + h) (monotone_id.add_const h))).IsRightContinuous := by
  refine ⟨fun t ↦ ?_⟩
  rw [Filtration.rightCont_eq]
  change (⨅ u, ⨅ (_ : u > t), Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous (u + h)) ≤
    Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous (t + h)
  have hrc : Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous (t + h) =
      ⨅ v, ⨅ (_ : v > t + h), Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous v := by
    have h1 : (Kallenberg.Internal.Markov.pathFiltration (S := EuclideanSpace ℝ (Fin d)) Continuous).rightCont =
        Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous := rfl
    rw [← h1]
    conv_lhs => rw [← Filtration.rightCont_self
      (Kallenberg.Internal.Markov.pathFiltration (S := EuclideanSpace ℝ (Fin d)) Continuous)]
    exact Filtration.rightCont_eq _ (t + h)
  rw [hrc]
  refine le_iInf₂ fun v hv ↦ ?_
  have hvh : h ≤ v := le_trans (le_add_self) hv.le
  have hvt : t < v - h := by
    rw [lt_tsub_iff_right]
    exact hv
  have hsub : (v - h) + h = v := tsub_add_cancel_of_le hvh
  rw [← hsub]
  exact iInf₂_le (v - h) hvt

/-- For nonnegative times `h` and `s`, the shift `ω ↦ ω.shift h` on continuous paths is measurable
from the σ-field at time `s + h` to the σ-field at time `s`. -/
theorem measurable_shift_pathRightCont {d : ℕ} (h s : ℝ≥0) :
    Measurable[(Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) (s + h),
      (Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) s]
      (ContinuousPath.shift h :
        ContinuousPath (EuclideanSpace ℝ (Fin d)) → ContinuousPath (EuclideanSpace ℝ (Fin d))) := by
  have hrc : ∀ t : ℝ≥0, (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) t =
      ⨅ v, ⨅ (_ : v > t), Kallenberg.Internal.Markov.pathFiltration (S := EuclideanSpace ℝ (Fin d)) Continuous v := by
    intro t
    have h1 : (Kallenberg.Internal.Markov.pathFiltration (S := EuclideanSpace ℝ (Fin d)) Continuous).rightCont =
        Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous := rfl
    rw [← h1]
    exact Filtration.rightCont_eq
      (Kallenberg.Internal.Markov.pathFiltration (S := EuclideanSpace ℝ (Fin d)) Continuous) t
  have hmeas : ∀ a : ℝ≥0,
      Measurable[Kallenberg.Internal.Markov.pathFiltration (S := EuclideanSpace ℝ (Fin d)) Continuous (h + a),
        Kallenberg.Internal.Markov.pathFiltration (S := EuclideanSpace ℝ (Fin d)) Continuous a]
        (ContinuousPath.shift h) := by
    intro a
    exact Kallenberg.Internal.Markov.measurable_shift_pathFiltration
      (S := EuclideanSpace ℝ (Fin d)) (C := Continuous)
      (fun _ hx => hx.isRightContinuous)
      (θ := fun t (x : {x // Continuous x}) => ContinuousPath.shift t x) (fun _ _ => rfl)
      (a := h) (b := a) (ρ := fun _ => h) (fun _ => le_rfl) measurable_const
  intro A hA
  rw [hrc (s + h)]
  rw [MeasurableSpace.measurableSet_iInf]
  intro w
  rw [MeasurableSpace.measurableSet_iInf]
  intro hw
  have hwh : h ≤ w := le_trans (le_add_self) hw.le
  have hvs : s < w - h := by
    rw [lt_tsub_iff_right]
    exact hw
  have hwv : w - h + h = w := tsub_add_cancel_of_le hwh
  have hA' : MeasurableSet[Kallenberg.Internal.Markov.pathFiltration
      (S := EuclideanSpace ℝ (Fin d)) Continuous (w - h)] A := by
    rw [hrc s] at hA
    rw [MeasurableSpace.measurableSet_iInf] at hA
    have h1 := hA (w - h)
    rw [MeasurableSpace.measurableSet_iInf] at h1
    exact h1 hvs
  have hmem := hmeas (w - h) hA'
  rwa [add_comm h (w - h), hwv] at hmem

/-- For `s < u` and `h ≥ 0`, the σ-field at time `s + h` of the right-continuous path filtration is
contained in the join of the σ-field at time `h` with the σ-field at time `u` pulled back along the
shift `ω ↦ ω.shift h`. -/
theorem pathRightCont_add_le_sup_comap_shift {d : ℕ} {s u h : ℝ≥0} (hs : s < u) :
    (Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) (s + h) ≤
      (Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) h ⊔
        MeasurableSpace.comap (ContinuousPath.shift h)
          ((Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) u) := by
  set E := EuclideanSpace ℝ (Fin d)
  set 𝓕 := Filtration.pathRightCont (S := E) Continuous with h𝓕
  set 𝓗 := 𝓕 h ⊔ MeasurableSpace.comap (ContinuousPath.shift h) (𝓕 u) with h𝓗
  have hstep1 : 𝓕 (s + h) ≤ Kallenberg.Internal.Markov.pathFiltration (S := E) Continuous (u + h) := by
    have hrc : 𝓕 (s + h) = ⨅ v, ⨅ (_ : v > s + h),
        Kallenberg.Internal.Markov.pathFiltration (S := E) Continuous v := by
      have h1 : (Kallenberg.Internal.Markov.pathFiltration (S := E) Continuous).rightCont = 𝓕 := rfl
      rw [← h1]
      exact Filtration.rightCont_eq _ (s + h)
    rw [hrc]
    exact iInf₂_le (u + h) (add_lt_add_left hs h)
  refine hstep1.trans ?_
  have hstep2 : Kallenberg.Internal.Markov.pathFiltration (S := E) Continuous (u + h) ≤ 𝓗 := by
    change (⨆ r, ⨆ (_ : r ≤ u + h), MeasurableSpace.comap
      (fun x : ContinuousPath E ↦ x.1 r) inferInstance) ≤ 𝓗
    refine iSup₂_le fun r hr ↦ ?_
    by_cases hrh : r ≤ h
    · have hmeas : Measurable[𝓕 h] (fun x : ContinuousPath E ↦ x.1 r) :=
        (Kallenberg.Internal.LocalTime.adapted_pathRightCont (E := E) r).mono (𝓕.mono hrh) le_rfl
      exact (measurable_iff_comap_le.mp (hmeas.mono le_sup_left le_rfl))
    · have hhr : h < r := lt_of_not_ge hrh
      have hr'u : r - h ≤ u := by
        rw [tsub_le_iff_right]
        simpa only [add_comm] using hr
      have hrr' : r - h + h = r := tsub_add_cancel_of_le hhr.le
      have heval : Measurable[𝓕 u] (fun ω : ContinuousPath E ↦ ω.1 (r - h)) :=
        (Kallenberg.Internal.LocalTime.adapted_pathRightCont (E := E) (r - h)).mono (𝓕.mono hr'u) le_rfl
      have hshiftmeas : Measurable[MeasurableSpace.comap (ContinuousPath.shift h) (𝓕 u)]
          (fun x : ContinuousPath E ↦ (ContinuousPath.shift h x).1 (r - h)) :=
        heval.comp (comap_measurable (ContinuousPath.shift h))
      have heq : (fun x : ContinuousPath E ↦ x.1 r) =
          (fun x : ContinuousPath E ↦ (ContinuousPath.shift h x).1 (r - h)) := by
        funext x
        simp only [ContinuousPath.shift, shiftPath, hrr']
      rw [heq]
      exact (measurable_iff_comap_le.mp (hshiftmeas.mono le_sup_right le_rfl))
  exact hstep2

/-- For a Brownian family `Q`, an open set `D`, a measure `m` that dominates Lebesgue
measure restricted to `D`, a probability initial law `μ`, and `h > 0`, if `B` is measurable at time
`h` and every path in `B` is in `D` at time `h`, then the shifted law of `(μ.bind Q).restrict B` is
`ρ.bind Q` for a measure `ρ` absolutely continuous with respect to `m`. -/
theorem exists_absolutelyContinuous_shift_restrict_eq_bind {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {m : Measure (EuclideanSpace ℝ (Fin d))} (hm' : volume.restrict D ≪ m)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {h : ℝ≥0} (hh : 0 < h)
    {B : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hb : MeasurableSet[(Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) h] B)
    (hd : ∀ ω ∈ B, ω.1 h ∈ D) :
    ∃ ρ : Measure (EuclideanSpace ℝ (Fin d)), ρ ≪ m ∧
      ((μ.bind Q).restrict B).map (ContinuousPath.shift h) = ρ.bind Q := by
  let P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) := μ.bind Q
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) :=
    (P.restrict B).map (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 h)
  refine ⟨ρ, ?_, ?_⟩
  · have hev : Measurable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 h) :=
      Kallenberg.Internal.LocalTime.measurable_continuousPath_eval h
    have hρD : ρ Dᶜ = 0 := by
      dsimp only [ρ]
      rw [Measure.map_apply hev hD.measurableSet.compl,
        Measure.restrict_apply (hev hD.measurableSet.compl)]
      have hempty : ((fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 h) ⁻¹' Dᶜ) ∩ B = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 h2
        exact h1 (hd ω h2)
      rw [hempty, measure_empty]
    have hρvolD : ρ ≪ volume.restrict D := by
      refine Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ ?_
      have hvolAD : volume (A ∩ D) = 0 := by
        rw [Measure.restrict_apply hA] at hvol
        exact hvol
      have hmarg : (P.map (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 h)) ≪ volume :=
        Kallenberg.Internal.PotentialTheory.map_eval_bind_absolutelyContinuous_volume hQ μ hh
      have hmargAD :
          (P.map (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 h)) (A ∩ D) = 0 :=
        hmarg hvolAD
      have hρrestrict : ρ.restrict D = ρ := by
        refine Measure.restrict_eq_self_of_ae_mem ?_
        rw [ae_iff]
        exact hρD
      have hρA : ρ A = ρ (A ∩ D) := by
        conv_lhs => rw [← hρrestrict]
        rw [Measure.restrict_apply hA]
      rw [hρA]
      have hle : ρ ≤ P.map (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 h) := by
        simpa only [ρ] using Measure.map_mono (Measure.restrict_le_self (μ := P) (s := B)) hev
      have hle_s : ρ (A ∩ D) ≤
          (P.map (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 h)) (A ∩ D) :=
        (Measure.le_iff'.1 hle) (A ∩ D)
      exact le_antisymm (le_trans hle_s hmargAD.le) zero_le
    exact hρvolD.trans hm'
  · exact map_restrict_shift_eq_bind hQ μ h hb
