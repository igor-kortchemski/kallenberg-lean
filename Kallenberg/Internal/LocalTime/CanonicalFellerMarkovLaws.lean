/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Internal.Feller.PathMeasurability
public import Kallenberg.Internal.Feller.FellerPathChecks
public import Kallenberg.Internal.Feller.CanonicalFellerLaws
public import Kallenberg.Internal.Feller.StrongMarkovProperty
public import Kallenberg.Martingale.OptionalTimes

/-! # Auxiliary results: The canonical Feller laws as a Markov family

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.MarkovFamilies`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty ProbabilityTheory

namespace Kallenberg.Internal.LocalTime

/-- For a Markov family, a measurable set of paths `N` which is null under every law `P_y` has null
shift-preimage `θ_s⁻¹ N` under every `P_x`. This is the Markov property at the deterministic time
`s`, integrated against `P_x`. -/
theorem measure_preimage_shift_eq_zero_of_isMarkovFamily {E Ω : Type*} [MeasurableSpace E]
    {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → E} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω}
    {P : Kernel E Ω} (h : IsMarkovFamily X 𝓕 θ P) {N : Set Ω} (hN : MeasurableSet N)
    (hzero : ∀ y, P y N = 0) (x : E) (s : ℝ≥0) : P x (θ s ⁻¹' N) = 0 := by
  have : IsProbabilityMeasure (P x) := h.isMarkovKernel.isProbabilityMeasure x
  have hA : MeasurableSet (θ s ⁻¹' N) := (h.measurable_shift s) hN
  have hcond := h.condProb_shift x s hN
  have hzero_real : ∀ᵐ ω ∂P x, (P (X s ω)).real N = 0 := by
    filter_upwards with ω
    have : IsProbabilityMeasure (P (X s ω)) := h.isMarkovKernel.isProbabilityMeasure (X s ω)
    exact (measureReal_eq_zero_iff (μ := P (X s ω))).2 (hzero (X s ω))
  have hcond_zero : (P x)⟦θ s ⁻¹' N | 𝓕 s⟧ =ᵐ[P x] 0 := by
    filter_upwards [hcond, hzero_real] with ω hω hωzero
    exact hω.trans hωzero
  have hInt := integral_condExp (m := 𝓕 s) (μ := P x)
    (f := (θ s ⁻¹' N).indicator fun _ ↦ (1 : ℝ)) (𝓕.le s)
  have hInt0 : ∫ ω, ((P x)⟦θ s ⁻¹' N | 𝓕 s⟧) ω ∂P x = 0 := by
    rw [integral_congr_ae hcond_zero]
    simp
  have hreal : (P x).real (θ s ⁻¹' N) = 0 := by
    have h1 : (P x).real (θ s ⁻¹' N) =
        ∫ ω, (θ s ⁻¹' N).indicator (fun _ ↦ (1 : ℝ)) ω ∂P x :=
      (integral_indicator_one hA).symm
    rw [h1, ← hInt, hInt0]
  exact (measureReal_eq_zero_iff (μ := P x)).1 hreal

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- For the canonical Feller family, the conditional law of the shift at a deterministic time `t` is
the canonical law at the current state. -/
private lemma condProb_shift_of_isFellerFamily (hQ : IsFellerFamily T Q) (x : OnePoint S) (t : ℝ≥0)
    {B : Set (FellerPath S)} (hB : MeasurableSet B) :
    (Q x)⟦FellerPath.shift t ⁻¹' B | fellerFiltration S t⟧ =ᵐ[Q x]
      fun ω ↦ (Q (ω.1 t)).real B := by
  let τ : FellerPath S → WithTop ℝ≥0 := fun _ ↦ (t : WithTop ℝ≥0)
  let σ : FellerPath S → ℝ≥0 := fun _ ↦ t
  have hτ : IsStoppingTime (fellerFiltration S) τ := isStoppingTime_const (fellerFiltration S) t
  have hτ_amb : hτ.ambientSpace = fellerFiltration S t := by
    obtain ⟨h, hh⟩ := Kallenberg.ambientSpace_const (fellerFiltration S) t
    exact hh
  have hσ : ∀ y, τ y ≠ ⊤ → τ y = σ y := by
    intro y _
    rfl
  let ξ : FellerPath S → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  have hξ : Measurable ξ := measurable_const.indicator hB
  have hbdd : ∃ C, ∀ y, |ξ y| ≤ C := by
    refine ⟨1, fun y ↦ ?_⟩
    by_cases hy : y ∈ B <;> simp [ξ, hy]
  have hsm := Kallenberg.Internal.Feller.condExp_comp_fellerShift_ae_eq (T := T) (Q := Q) hQ (Measure.dirac x) hτ hσ hξ hbdd
  rw [Measure.dirac_bind Q.measurable] at hsm
  have hfun : ({y : FellerPath S | τ y ≠ ⊤}.indicator fun y ↦ ξ (y.shift (σ y))) =
      (FellerPath.shift t ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
    funext y
    have hy : y ∈ {y : FellerPath S | τ y ≠ ⊤} := by
      show (t : WithTop ℝ≥0) ≠ ⊤
      exact WithTop.coe_ne_top
    rw [Set.indicator_of_mem hy]
    have hσy : σ y = t := rfl
    rw [hσy]
    by_cases hmem : y.shift t ∈ B
    · have hpre : y ∈ FellerPath.shift t ⁻¹' B := hmem
      rw [Set.indicator_of_mem hpre]
      simp [ξ, hmem]
    · have hpre : y ∉ FellerPath.shift t ⁻¹' B := hmem
      rw [Set.indicator_of_notMem hpre]
      simp [ξ, hmem]
  rw [hfun, hτ_amb] at hsm
  filter_upwards [hsm] with y hy
  have hyne : τ y ≠ ⊤ := WithTop.coe_ne_top
  have h := hy hyne
  have h' : ∫ z, ξ z ∂Q (y.1 (σ y)) = (Q (y.1 (σ y))).real B := by
    change ∫ z, B.indicator (1 : FellerPath S → ℝ) z ∂Q (y.1 (σ y)) = _
    exact integral_indicator_one hB
  rw [h'] at h
  simpa [σ] using h

omit [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The terminal time of a Feller path is added to the terminal time of its shift, on the event that
the path is still alive at the shift time. -/
private lemma terminalTime_eq_add_terminalTime_shift (x : FellerPath S) (t : ℝ≥0)
    (ht : (t : WithTop ℝ≥0) < terminalTime x.1) :
    terminalTime x.1 = (t : WithTop ℝ≥0) + terminalTime (x.shift t).1 := by
  set ζ := terminalTime x.1
  set ζ' := terminalTime (x.shift t).1
  have hsh : ∀ s : ℝ≥0, (x.shift t).1 s = x.1 (s + t) := fun s ↦ Kallenberg.Internal.Feller.fellerShift_apply x t s
  have hinf : ∀ s : ℝ≥0, ((x.shift t).1 s = OnePoint.infty ↔ ζ' ≤ (s : WithTop ℝ≥0)) :=
    fun s ↦ (Kallenberg.Internal.Feller.eq_infty_iff_terminalTime_le (x.shift t) s).1
  have hinfx : ∀ r : ℝ≥0, (x.1 r = OnePoint.infty ↔ ζ ≤ (r : WithTop ℝ≥0)) :=
    fun r ↦ (Kallenberg.Internal.Feller.eq_infty_iff_terminalTime_le x r).1
  by_cases htop : ζ' = ⊤
  · rw [htop, add_top]
    by_contra hζtop
    have hζne : ζ ≠ ⊤ := hζtop
    set r := ζ.untop hζne with hrdef
    have hζr : ζ = (r : WithTop ℝ≥0) := (WithTop.coe_untop ζ hζne).symm
    have htr : t < r := by
      have h := ht
      rw [hζr] at h
      exact WithTop.coe_lt_coe.mp h
    have hr_inf : x.1 r = OnePoint.infty := (hinfx r).2 (by rw [hζr])
    set s := r - t with hsdef
    have hst : s + t = r := tsub_add_cancel_of_le htr.le
    have hshift_inf : (x.shift t).1 s = OnePoint.infty := by
      rw [hsh s, hst]
      exact hr_inf
    have hle : ζ' ≤ (s : WithTop ℝ≥0) := (hinf s).1 hshift_inf
    rw [htop] at hle
    exact WithTop.not_top_le_coe s hle
  · have hζ's : ζ' = ((ζ'.untop htop : ℝ≥0) : WithTop ℝ≥0) :=
      (WithTop.coe_untop ζ' htop).symm
    set s := ζ'.untop htop with hsdef
    rw [hζ's, ← WithTop.coe_add]
    refine le_antisymm ?_ ?_
    · have hs_inf : (x.shift t).1 s = OnePoint.infty := (hinf s).2 (by rw [hζ's])
      have hx_inf : x.1 (s + t) = OnePoint.infty := by
        rw [← hsh s]
        exact hs_inf
      have hle : ζ ≤ ((s + t : ℝ≥0) : WithTop ℝ≥0) := (hinfx (s + t)).1 hx_inf
      rwa [add_comm s t] at hle
    · by_contra hnot
      have hlt : ζ < ((t + s : ℝ≥0) : WithTop ℝ≥0) := lt_of_not_ge hnot
      have hζne : ζ ≠ ⊤ := by
        intro hζtop
        rw [hζtop] at hlt
        exact WithTop.not_top_le_coe _ hlt.le
      set r := ζ.untop hζne with hrdef
      have hζr : ζ = (r : WithTop ℝ≥0) := (WithTop.coe_untop ζ hζne).symm
      have hrt : r < t + s := by
        rw [hζr] at hlt
        exact WithTop.coe_lt_coe.mp hlt
      have htr : t < r := by
        rw [hζr] at ht
        exact WithTop.coe_lt_coe.mp ht
      have hr_inf : x.1 r = OnePoint.infty := (hinfx r).2 (by rw [hζr])
      set u := r - t with hudef
      have hut : u + t = r := tsub_add_cancel_of_le htr.le
      have hus : u < s := by
        have h1 : u + t < s + t := by
          rw [hut, add_comm s t]
          exact hrt
        exact (add_lt_add_iff_right t).1 h1
      have hu_inf : (x.shift t).1 u = OnePoint.infty := by
        rw [hsh u, hut]
        exact hr_inf
      have hle' : ζ' ≤ (u : WithTop ℝ≥0) := (hinf u).1 hu_inf
      rw [hζ's] at hle'
      have hsu : s ≤ u := WithTop.coe_le_coe.mp hle'
      exact not_le_of_gt hus hsu

/-- The canonical Feller laws form a Markov family on `S ∪ {∞}` for the right-continuous filtration,
and `terminalTime` is a lifetime for it. -/
theorem isMarkovFamily_and_isTerminalTime_of_isFellerFamily (hQ : IsFellerFamily T Q) :
    IsMarkovFamily (fun t (ω : FellerPath S) ↦ ω.1 t) (fellerFiltration S) FellerPath.shift Q ∧
      IsTerminalTime (fellerFiltration S) FellerPath.shift fun ω : FellerPath S ↦ terminalTime ω.1 := by
  have hMK := Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ
  have hShiftMeas : ∀ t : ℝ≥0, Measurable (FellerPath.shift (S := S) t) := by
    intro t
    have h := (Kallenberg.Internal.Feller.measurable_eval_and_fellerShift (S := S)).2
    have hpair : Measurable fun ω : FellerPath S ↦ (t, ω) :=
      measurable_const.prodMk measurable_id
    simpa [Function.comp_def] using h.comp hpair
  have hShiftShift : ∀ (s t : ℝ≥0) (ω : FellerPath S),
      FellerPath.shift (S := S) s (FellerPath.shift (S := S) t ω) =
        FellerPath.shift (S := S) (s + t) ω := by
    intro s t ω
    refine Subtype.ext (funext fun u ↦ ?_)
    rw [Kallenberg.Internal.Feller.fellerShift_apply (S := S) (x := FellerPath.shift (S := S) t ω) (s := s) (t := u),
      Kallenberg.Internal.Feller.fellerShift_apply (S := S) (x := ω) (s := t) (t := u + s),
      Kallenberg.Internal.Feller.fellerShift_apply (S := S) (x := ω) (s := s + t) (t := u),
      add_assoc]
  have hMarkov : IsMarkovFamily (fun t (ω : FellerPath S) ↦ ω.1 t) (fellerFiltration S) FellerPath.shift Q :=
    { isMarkovKernel := hMK.1
      adapted := Kallenberg.Internal.Feller.adapted_eval
      measurable_shift := hShiftMeas
      shift_shift := hShiftShift
      eval_shift := fun s t ω ↦ Kallenberg.Internal.Feller.fellerShift_apply (S := S) ω t s
      ae_eval_zero := hMK.2
      condProb_shift := fun x t B hB ↦ condProb_shift_of_isFellerFamily hQ x t hB }
  refine ⟨hMarkov, ?_⟩
  refine { isStoppingTime := (Kallenberg.Internal.Feller.iSup_fellerFiltration_and_isStoppingTime_terminalTime (S := S)).2
           eq_add_shift := fun t ω ht ↦ ?_ }
  exact terminalTime_eq_add_terminalTime_shift ω t ht

end Feller

end Kallenberg.Internal.LocalTime
