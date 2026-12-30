/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Internal.LocalTime.EntryTimes
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Feller.StrongMarkov
public import Kallenberg.Feller.QuasiLeft
public import Kallenberg.Internal.Feller.CanonicalFellerLaws
public import Kallenberg.Internal.Feller.CanonicalFellerProcess
public import Kallenberg.Internal.Feller.PathMeasurability
public import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
public import Kallenberg.Internal.Feller.CharacteristicOperatorFormula
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Markov.StrongMarkov
public import Kallenberg.Internal.Markov.Shift
public import Kallenberg.Compensator.Definitions
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # Auxiliary results: The hitting time of a point; regular points

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RegularPoints`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

/-! ### Elementary facts about hitting times -/

/-- The hitting time of a set is bounded above by any positive time at which the process is in the
set. -/
private lemma hittingPos_le_of_mem {Ω S : Type*} {X : ℝ≥0 → Ω → S} {B : Set S} {ω : Ω} {r : ℝ≥0}
    (hr0 : 0 < r) (hrB : X r ω ∈ B) : hittingPos X B ω ≤ (r : WithTop ℝ≥0) :=
  sInf_le ⟨r, ⟨hr0, hrB⟩, rfl⟩

/-- The hitting time of a subset is at least the hitting time of the ambient set. -/
private lemma hittingPos_le_hittingPos_of_subset {Ω S : Type*} {X : ℝ≥0 → Ω → S} {B C : Set S}
    (hBC : B ⊆ C) (ω : Ω) : hittingPos X C ω ≤ hittingPos X B ω := by
  unfold hittingPos
  refine le_sInf ?_
  rintro _ ⟨r, hr, rfl⟩
  exact sInf_le ⟨r, ⟨hr.1, hBC hr.2⟩, rfl⟩

/-- At a finite hitting time of a set, a right-continuous path lies in the closure of the set. -/
private lemma mem_closure_of_hittingPos {Ω S : Type*} [TopologicalSpace S] {X : ℝ≥0 → Ω → S} {ω : Ω}
    (hrc : IsRightContinuous fun t ↦ X t ω) {B : Set S} {r : ℝ≥0}
    (h : hittingPos X B ω = (r : WithTop ℝ≥0)) : X r ω ∈ closure B := by
  by_contra hc
  have h1 : ContinuousWithinAt (fun t ↦ X t ω) (Set.Ici r) r :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc r)
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (h1.tendsto.eventually (isClosed_closure.isOpen_compl.mem_nhds hc))
  obtain ⟨s, hs0, hs, hsw⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1
    (h.trans_lt (WithTop.coe_lt_coe.2 hw))
  have hrs : (r : WithTop ℝ≥0) ≤ s := h ▸ sInf_le ⟨s, ⟨hs0, hs⟩, rfl⟩
  exact hsub ⟨WithTop.coe_le_coe.1 hrs, WithTop.coe_lt_coe.1 hsw⟩ (subset_closure hs)

/-- If the sets `B n` are antitone, their hitting times are monotone. -/
private lemma hittingPos_monotone_of_antitone {Ω S : Type*} {X : ℝ≥0 → Ω → S} {B : ℕ → Set S}
    (hB : Antitone B) (ω : Ω) : Monotone fun n ↦ hittingPos X (B n) ω :=
  fun _ _ hmn ↦ hittingPos_le_hittingPos_of_subset (hB hmn) ω

/-! ### Measurability of the stopped evaluation -/

section FellerMeasurability

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- A right-continuous process with values in a metric space, measurable at each time, is jointly
measurable up to each fixed time, with respect to the σ-field at that time. -/
private lemma measurable_uncurry_of_isRightContinuous {Ω E : Type*} {m : MeasurableSpace Ω} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {f : ℝ≥0 → Ω → E} {t : ℝ≥0} (hm : ∀ s ≤ t, Measurable (f s))
    (hrc : ∀ ω, IsRightContinuous fun s ↦ f s ω) :
    Measurable fun p : Set.Iic t × Ω ↦ f p.1 p.2 := by
  have hr (ω : Ω) : IsRightContinuous fun s ↦ f (min s t) ω := fun s ↦ by
    have h1 : ContinuousWithinAt (fun s ↦ f s ω) (Set.Ici (min s t)) (min s t) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hrc ω _)
    exact ContinuousWithinAt.comp (g := fun s ↦ f s ω) (f := fun s ↦ min s t) h1
      (continuous_id.min continuous_const).continuousWithinAt fun r hr ↦
        min_le_min_right t (Set.mem_Ioi.1 hr).le
  have h := Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
    (Y := fun s (p : Set.Iic t × Ω) ↦ f (min s t) p.2)
    (fun s ↦ (hm _ (min_le_right s t)).comp measurable_snd)
    (fun p ↦ hr p.2) (ρ := fun p ↦ (p.1 : ℝ≥0))
    (measurable_subtype_coe.comp measurable_fst)
  convert h using 2 with p
  exact congrArg (f · p.2) (min_eq_left (show (p.1 : ℝ≥0) ≤ t from p.1.2)).symm

/-- The canonical process is progressive for its right-continuous filtration. -/
private lemma isProgressive_eval : IsProgressive (fellerFiltration S) fun t (x : FellerPath S) ↦ x.1 t := by
  have hPol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  exact fun t ↦ measurable_uncurry_of_isRightContinuous (m := fellerFiltration S t)
    (fun s hs ↦ (Kallenberg.Internal.Feller.adapted_eval s).mono ((fellerFiltration S).mono hs) le_rfl)
    fun x ↦ x.2.isCadlag.isRightContinuous

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
/-- The event that an optional time is finite belongs to its σ-field. -/
private lemma measurableSet_ne_top {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (fellerFiltration S) τ) :
    MeasurableSet[hτ.ambientSpace] {x | τ x ≠ ⊤} :=
  measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl

/-- For an optional time `τ`, a function of `X_τ`, taken as `0` where `τ = ∞`, is `𝓕_τ`-measurable.
-/
private lemma measurable_indicator_eval {τ : FellerPath S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (fellerFiltration S) τ)
    {q : OnePoint S → ℝ} (hq : Measurable q) :
    Measurable[hτ.ambientSpace] ({x | τ x ≠ ⊤}.indicator fun x ↦ q (x.1 ((τ x).untopD 0))) := by
  let ρ : ℕ → FellerPath S → ℝ≥0 := fun n x ↦ (min (τ x) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0
  have hρ (n : ℕ) : (fun x ↦ (ρ n x : WithTop ℝ≥0)) = fun x ↦ min (τ x) ((n : ℝ≥0) : WithTop ℝ≥0) := by
    funext x
    exact (eq_coe_untopD (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))).symm
  have hs (n : ℕ) : IsStoppingTime (fellerFiltration S) fun x ↦ (ρ n x : WithTop ℝ≥0) := by
    rw [hρ n]
    exact hτ.min (isStoppingTime_const _ _)
  have hm (n : ℕ) : Measurable[hτ.ambientSpace] fun x ↦ q (x.1 (ρ n x)) :=
    hq.comp ((measurable_eval_of_isProgressive isProgressive_eval (hs n)).mono
      (Kallenberg.Internal.Martingale.ambientSpace_mono (hs n) hτ fun x ↦
        (congrFun (hρ n) x).trans_le (min_le_left _ _)) le_rfl)
  refine @measurable_of_tendsto_metrizable _ _ hτ.ambientSpace _ _ _ _ _ _
    (fun n ↦ (hm n).indicator (measurableSet_ne_top hτ)) (tendsto_pi_nhds.2 fun x ↦ ?_)
  by_cases hx : τ x = ⊤
  · simp [Set.indicator, hx]
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hx
  obtain ⟨N, hN⟩ := exists_nat_ge r
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : min (τ x) ((n : ℝ≥0) : WithTop ℝ≥0) = τ x := by
    rw [← hr]
    exact min_eq_left (WithTop.coe_le_coe.2 (hN.trans (Nat.cast_le.2 hn)))
  simp only [ρ, h1, Set.indicator]

end FellerMeasurability

/-! ### Strong Markov transfer of null sets -/

section StrongMarkovNull

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- Given a measurable set `B` that is null under `Q z`, after an optional time `τ` at which the
process is at `z`, the shifted path is almost surely outside `B`. -/
private theorem ae_shift_notMem_of_isStoppingTime_of_measure_eq_zero (hQ : IsFellerFamily T Q)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ)
    {B : Set (FellerPath S)} (hB : MeasurableSet B) {z : OnePoint S} (hB0 : Q z B = 0) :
    ∀ᵐ x ∂ν.bind Q, τ x ≠ ⊤ → x.1 ((τ x).untopD 0) = z → x.shift ((τ x).untopD 0) ∉ B := by
  classical
  have hP : IsProbabilityMeasure (ν.bind Q) := (Kallenberg.Internal.Feller.isFellerProcess_canonical hQ ν).1
  have hG : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (FellerPath S)) := fun _ h ↦ h.1
  let σ : FellerPath S → ℝ≥0 := fun x ↦ (τ x).untopD 0
  have hσ : ∀ x, τ x ≠ ⊤ → τ x = σ x := fun x hx ↦ eq_coe_untopD hx
  have hτm : Measurable τ := hτ.measurable'
  have hσm : Measurable σ := hτm.untopD 0
  have hτ_ne : MeasurableSet {x : FellerPath S | τ x ≠ ⊤} := hτm (measurableSet_singleton ⊤).compl
  let ξ : FellerPath S → ℝ≥0∞ := B.indicator (1 : FellerPath S → ℝ≥0∞)
  have hξ : Measurable ξ := measurable_const.indicator hB
  let F : FellerPath S → ℝ≥0∞ := {x | τ x ≠ ⊤}.indicator fun x ↦ ξ (x.shift (σ x))
  have hF : Measurable F :=
    (hξ.comp (Kallenberg.Internal.Feller.measurable_fellerPath_shift_comp hσm)).indicator hτ_ne
  have hsm := Kallenberg.Internal.Feller.condLExp_comp_fellerShift_ae_eq (T := T) (Q := Q) hQ ν hτ hσ hξ
  let E : Set (FellerPath S) := {x | τ x ≠ ⊤ ∧ x.1 (σ x) = z}
  have hE : MeasurableSet[hτ.ambientSpace] E := by
    let q : OnePoint S → ℝ := Set.indicator {z} fun _ ↦ (1 : ℝ)
    have hq : Measurable q := measurable_const.indicator (measurableSet_singleton z)
    have hf : Measurable[hτ.ambientSpace]
        ({x | τ x ≠ ⊤}.indicator fun x ↦ q (x.1 ((τ x).untopD 0))) :=
      measurable_indicator_eval hτ hq
    have hset : E = (fun x : FellerPath S ↦
        ({x | τ x ≠ ⊤}.indicator fun x ↦ q (x.1 ((τ x).untopD 0))) x) ⁻¹' {1} := by
      ext x
      by_cases hx : τ x = ⊤
      · simp [E, hx]
      · have hx' : (τ x).untopD 0 = σ x := rfl
        by_cases hX : x.1 (σ x) = z
        · simp [E, hx, hx', q, hX]
        · simp [E, hx, hx', q, hX]
    rw [hset]
    exact hf (measurableSet_singleton 1)
  have hInt : ∫⁻ x in E, F x ∂ν.bind Q = 0 := by
    rw [← setLIntegral_condLExp hG (ν.bind Q) F hE]
    have hcongr : ∫⁻ x in E, ((ν.bind Q)⁻[F | hτ.ambientSpace]) x ∂ν.bind Q =
        ∫⁻ x in E, (∫⁻ y, ξ y ∂Q (x.1 (σ x))) ∂ν.bind Q := by
      refine setLIntegral_congr_fun_ae (hG E hE) ?_
      filter_upwards [hsm] with x hx hxE
      exact hx hxE.1
    rw [hcongr]
    have hinner : ∀ x ∈ E, (∫⁻ y, ξ y ∂Q (x.1 (σ x))) = 0 := by
      intro x hxE
      have hval : x.1 (σ x) = z := hxE.2
      rw [hval]
      have hξint : ∫⁻ y, ξ y ∂Q z = Q z B := by
        dsimp [ξ]
        exact lintegral_indicator_one hB
      rw [hξint]
      exact hB0
    have hzero : ∫⁻ x in E, (∫⁻ y, ξ y ∂Q (x.1 (σ x))) ∂ν.bind Q = 0 := by
      rw [← lintegral_indicator (hG E hE)]
      have hfun : E.indicator (fun x : FellerPath S ↦ ∫⁻ y, ξ y ∂Q (x.1 (σ x))) = 0 := by
        funext x
        by_cases hxE : x ∈ E
        · simp [Set.indicator_of_mem hxE, hinner x hxE]
        · simp [Set.indicator_of_notMem hxE]
      rw [hfun]
      simp
    exact hzero
  have hE_amb : MeasurableSet E := hG E hE
  have hFzero : ∀ᵐ x ∂ν.bind Q, x ∈ E → F x = 0 := by
    have h1 : ∫⁻ x, E.indicator F x ∂ν.bind Q = 0 := by
      rw [lintegral_indicator hE_amb]
      exact hInt
    have h2 : ∀ᵐ x ∂ν.bind Q, E.indicator F x = 0 :=
      (lintegral_eq_zero_iff (hF.indicator hE_amb)).1 h1
    filter_upwards [h2] with x hx hxE
    simpa [Set.indicator_of_mem hxE] using hx
  filter_upwards [hFzero] with x hx hxne hX
  have hxE : x ∈ E := ⟨hxne, hX⟩
  have hzero := hx hxE
  have hFval : F x = ξ (x.shift (σ x)) := Set.indicator_of_mem hxne _
  rw [hFval] at hzero
  intro hmem
  have : ξ (x.shift (σ x)) = 1 := Set.indicator_of_mem hmem _
  rw [this] at hzero
  exact one_ne_zero hzero

end StrongMarkovNull

/-! ### The optional time obtained as the supremum of hitting times of neighbourhoods -/

section FellerHittingTimeSup

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- For a decreasing family of subsets `B n` of the state space, the supremum `⨆ n, τ_{B n}` of the
hitting times of the canonical Feller process. It is used to reduce the hitting time of a point to
hitting times of open neighbourhoods. -/
noncomputable def fellerHittingTimeSup (B : ℕ → Set (OnePoint S)) (ω : FellerPath S) : WithTop ℝ≥0 :=
  ⨆ n, hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) (B n) ω

/-- Step for `isRegularForItself_iff_ae_preperfect`: the supremum of the hitting times of open sets
`B n` by the canonical Feller process is an optional time. -/
theorem isStoppingTime_fellerHittingTimeSup_of_isOpen {B : ℕ → Set (OnePoint S)}
    (hBopen : ∀ n, IsOpen (B n)) :
    IsStoppingTime (fellerFiltration S) (fellerHittingTimeSup B) := by
  have : (fellerFiltration S).IsRightContinuous := by
    unfold fellerFiltration Filtration.pathRightCont
    infer_instance
  have hXad : Adapted (fellerFiltration S) (fun t (ω : FellerPath S) ↦ ω.1 t) :=
    Kallenberg.Internal.Feller.adapted_eval
  have hrc : ∀ ω : FellerPath S, IsRightContinuous fun t ↦ ω.1 t :=
    fun ω ↦ ω.2.isCadlag.isRightContinuous
  have hst : ∀ n, IsStoppingTime (fellerFiltration S)
      (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) (B n)) := by
    intro n
    have hw := Kallenberg.isWeaklyOptional_hittingPos_of_isOpen hXad hrc
      (hBopen n).measurableSet (hBopen n)
    have h := (Kallenberg.isWeaklyOptional_iff (𝓕 := fellerFiltration S)
      (τ := hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) (B n))).1 hw
    rwa [Filtration.IsRightContinuous.eq (𝓕 := fellerFiltration S)] at h
  exact Kallenberg.isStoppingTime_iSup hst

end FellerHittingTimeSup

/-! ### Tools for the supremum of hitting times of neighbourhoods -/

section FellerHittingTools

variable {S : Type*} [TopologicalSpace S]

/-- The hitting time of the `n`-th neighbourhood of the canonical process. -/
private noncomputable def fellerHit (B : ℕ → Set (OnePoint S)) (n : ℕ) (ω : FellerPath S) : WithTop ℝ≥0 :=
  hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) (B n) ω

private lemma fellerHittingTimeSup_eq_iSup (B : ℕ → Set (OnePoint S)) (ω : FellerPath S) :
    fellerHittingTimeSup B ω = ⨆ n, fellerHit B n ω := rfl

/-- If a sequence in the closures of `B n` converges to `a`, then the intersection of the closures
is `{a}`. -/
private lemma hBinter_of_tendsto [T2Space (OnePoint S)] {B : ℕ → Set (OnePoint S)} {a : OnePoint S}
    (hBmem : ∀ n, a ∈ B n)
    (hBconv : ∀ y : ℕ → OnePoint S, (∀ n, y n ∈ closure (B n)) → Tendsto y atTop (𝓝 a)) :
    (⋂ n, closure (B n)) = {a} := by
  ext y
  constructor
  · intro hy
    have hmem : ∀ n, (fun _ : ℕ ↦ y) n ∈ closure (B n) := fun n ↦ Set.mem_iInter.1 hy n
    have htend := hBconv (fun _ : ℕ ↦ y) hmem
    have hconst : Tendsto (fun _ : ℕ ↦ y) atTop (𝓝 y) := tendsto_const_nhds
    have hty : y = a := tendsto_nhds_unique hconst htend
    exact Set.mem_singleton_iff.2 hty
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact Set.mem_iInter.2 fun n ↦ subset_closure (hBmem n)

/-- The supremum of the hitting times of neighbourhoods of `a` is bounded by the hitting time of
`{a}`. -/
private lemma fellerHittingTimeSup_le_hittingPos {B : ℕ → Set (OnePoint S)} {a : OnePoint S}
    (hBmem : ∀ n, a ∈ B n) (ω : FellerPath S) :
    fellerHittingTimeSup B ω ≤ hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {a} ω := by
  rw [fellerHittingTimeSup_eq_iSup]
  refine iSup_le fun n ↦ ?_
  exact hittingPos_le_hittingPos_of_subset (by simpa using hBmem n) ω

/-- A pointwise description of `T_n < T = sup_m T_m`. -/
private lemma fellerHit_lt_sup_iff {B : ℕ → Set (OnePoint S)} (n : ℕ) (ω : FellerPath S) :
    fellerHit B n ω < fellerHittingTimeSup B ω ↔ ∃ m, fellerHit B n ω < fellerHit B m ω := by
  rw [fellerHittingTimeSup_eq_iSup, lt_iSup_iff]

/-- On the event where some `T_n` equals `T`, at the finite time `T` the process is at `a`. -/
private lemma eval_eq_of_exists_eq {B : ℕ → Set (OnePoint S)} {a : OnePoint S}
    (hBanti : Antitone B) (hBinter : (⋂ n, closure (B n)) = {a}) {ω : FellerPath S} {t : ℝ≥0}
    (ht : fellerHittingTimeSup B ω = (t : WithTop ℝ≥0))
    (hex : ∃ n, fellerHit B n ω = fellerHittingTimeSup B ω) : (fun s (ω : FellerPath S) ↦ ω.1 s) t ω = a := by
  obtain ⟨n0, hn0⟩ := hex
  have hmem : (fun s (ω : FellerPath S) ↦ ω.1 s) t ω ∈ ⋂ m, closure (B m) := by
    refine Set.mem_iInter.2 fun m ↦ ?_
    let k := max n0 m
    have hkn0 : fellerHit B n0 ω ≤ fellerHit B k ω :=
      hittingPos_monotone_of_antitone hBanti ω (le_max_left _ _)
    have hkT : fellerHit B k ω ≤ fellerHittingTimeSup B ω := by
      rw [fellerHittingTimeSup_eq_iSup]
      exact le_iSup (fun n ↦ fellerHit B n ω) k
    have hk_eq : fellerHit B k ω = fellerHittingTimeSup B ω :=
      le_antisymm hkT (hn0 ▸ hkn0)
    have hk_fin : fellerHit B k ω = (t : WithTop ℝ≥0) := by rw [hk_eq, ht]
    have hcl : (fun s (ω : FellerPath S) ↦ ω.1 s) t ω ∈ closure (B k) := by
      refine mem_closure_of_hittingPos (ω.2.isCadlag.isRightContinuous) hk_fin
    have hsub : B k ⊆ B m := hBanti (le_max_right _ _)
    exact closure_mono hsub hcl
  rw [hBinter] at hmem
  exact Set.mem_singleton_iff.1 hmem

end FellerHittingTools

section OptionalTimeOrder

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {σ τ : Ω → WithTop ℝ≥0}

/-- For optional times `σ, τ`, the event `{σ < τ}` belongs to the σ-field at `σ`. -/
private lemma measurableSet_lt_stoppingTime_ambientSpace
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[hσ.ambientSpace] {ω | σ ω < τ ω} := by
  have hle : MeasurableSet[hσ.ambientSpace] {ω | σ ω ≤ τ ω} :=
    Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hσ _
      (MeasureTheory.IsStoppingTime.measurableSet_le_stopping_time hσ hτ)
  have hge : MeasurableSet[hσ.ambientSpace] {ω | τ ω ≤ σ ω} := by
    have h1 : MeasurableSet[(hτ.min hσ).ambientSpace] {ω | τ ω ≤ σ ω} :=
      Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace (hτ.min hσ) _
        (MeasureTheory.IsStoppingTime.measurableSet_stopping_time_le_min hτ hσ)
    exact Kallenberg.Internal.Martingale.ambientSpace_mono (hτ.min hσ) hσ
      (fun ω ↦ min_le_right _ _) _ h1
  have hset : {ω | σ ω < τ ω} = {ω | σ ω ≤ τ ω} ∩ {ω | τ ω ≤ σ ω}ᶜ := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    exact lt_iff_le_not_ge
  rw [hset]
  exact hle.inter hge.compl

end OptionalTimeOrder

/-! ### Optionality of the time restricted to the strictly-below event -/

section FellerReducingTime

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- The `n`-th announcer of the reducing time: on `{T_n < T}` it is `min T_n n`, and off this event
it is `n`. -/
private noncomputable def fellerReducingAnnouncer (B : ℕ → Set (OnePoint S)) (n : ℕ) (ω : FellerPath S) : WithTop ℝ≥0 :=
  if fellerHit B n ω < fellerHittingTimeSup B ω then min (fellerHit B n ω) ((n : ℝ≥0) : WithTop ℝ≥0)
  else ((n : ℝ≥0) : WithTop ℝ≥0)

/-- The reducing time `T'`, equal to `T` on `{∀ n, T_n < T}` and to `⊤` elsewhere. -/
private noncomputable def fellerReducingTime (B : ℕ → Set (OnePoint S)) (ω : FellerPath S) : WithTop ℝ≥0 := by
  classical
  exact if ∀ n, fellerHit B n ω < fellerHittingTimeSup B ω then fellerHittingTimeSup B ω else ⊤

/-- Each hitting time of an open neighbourhood is optional. -/
private lemma isStoppingTime_fellerHit_of_isOpen {B : ℕ → Set (OnePoint S)} (hBopen : ∀ n, IsOpen (B n)) (n : ℕ) :
    IsStoppingTime (fellerFiltration S) (fellerHit B n) := by
  have : (fellerFiltration S).IsRightContinuous := by
    unfold fellerFiltration Filtration.pathRightCont
    infer_instance
  have hXad : Adapted (fellerFiltration S) (fun t (ω : FellerPath S) ↦ ω.1 t) :=
    Kallenberg.Internal.Feller.adapted_eval
  have hrc : ∀ ω : FellerPath S, IsRightContinuous fun t ↦ ω.1 t :=
    fun ω ↦ ω.2.isCadlag.isRightContinuous
  have hw := Kallenberg.isWeaklyOptional_hittingPos_of_isOpen hXad hrc
    (hBopen n).measurableSet (hBopen n)
  have h := (Kallenberg.isWeaklyOptional_iff (𝓕 := fellerFiltration S) (τ := fellerHit B n)).1 hw
  rwa [Filtration.IsRightContinuous.eq (𝓕 := fellerFiltration S)] at h

/-- For fixed `n` and `t`, the event `{T_n < T} ∩ {T_n ≤ t}` belongs to `𝓕_t`. -/
private lemma measurableSet_fellerHit_lt_sup_inter_le {B : ℕ → Set (OnePoint S)}
    (hBopen : ∀ n, IsOpen (B n)) (n : ℕ) (t : ℝ≥0) :
    MeasurableSet[fellerFiltration S t]
      ({ω | fellerHit B n ω < fellerHittingTimeSup B ω} ∩
        {ω | fellerHit B n ω ≤ (t : WithTop ℝ≥0)}) := by
  have hst := fun m ↦ isStoppingTime_fellerHit_of_isOpen hBopen m
  have hset : {ω | fellerHit B n ω < fellerHittingTimeSup B ω} ∩
      {ω | fellerHit B n ω ≤ (t : WithTop ℝ≥0)} =
      ⋃ m, ({ω | fellerHit B n ω < fellerHit B m ω} ∩
        {ω | fellerHit B n ω ≤ (t : WithTop ℝ≥0)}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [fellerHit_lt_sup_iff n ω]
    constructor
    · rintro ⟨⟨m, hm⟩, hle⟩
      exact ⟨m, hm, hle⟩
    · rintro ⟨m, hm, hle⟩
      exact ⟨⟨m, hm⟩, hle⟩
  rw [hset]
  refine MeasurableSet.iUnion fun m ↦ ?_
  exact (measurableSet_lt_stoppingTime_ambientSpace (hst n) (hst m)).2 t

/-- The announcers are optional times. -/
private lemma isStoppingTime_fellerReducingAnnouncer {B : ℕ → Set (OnePoint S)}
    (hBopen : ∀ n, IsOpen (B n)) (n : ℕ) :
    IsStoppingTime (fellerFiltration S) (fellerReducingAnnouncer B n) := by
  intro t
  by_cases htn : t < (n : ℝ≥0)
  · have hset : {ω | fellerReducingAnnouncer B n ω ≤ (t : WithTop ℝ≥0)} =
        {ω | fellerHit B n ω < fellerHittingTimeSup B ω} ∩
          {ω | fellerHit B n ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω
      simp only [fellerReducingAnnouncer, Set.mem_ofPred_eq, Set.mem_inter_iff]
      by_cases h : fellerHit B n ω < fellerHittingTimeSup B ω
      · rw [ite_eq_left h, min_le_iff, WithTop.coe_le_coe]
        constructor
        · rintro (h1 | h2)
          · exact ⟨h, h1⟩
          · exact (not_lt_of_ge h2 htn).elim
        · rintro ⟨-, h1⟩
          exact Or.inl h1
      · have hnle : ¬ ((n : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
          fun hle ↦ (not_lt_of_ge (WithTop.coe_le_coe.1 hle)) htn
        rw [ite_eq_right h]
        constructor
        · intro hle
          exact absurd hle hnle
        · intro hq
          exact (h hq.1).elim
    rw [hset]
    exact measurableSet_fellerHit_lt_sup_inter_le hBopen n t
  · have hset : {ω | fellerReducingAnnouncer B n ω ≤ (t : WithTop ℝ≥0)} = Set.univ := by
      ext ω
      simp only [fellerReducingAnnouncer, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases h : fellerHit B n ω < fellerHittingTimeSup B ω
      · rw [ite_eq_left h, min_le_iff]
        exact Or.inr (WithTop.coe_le_coe.2 (not_lt.1 htn))
      · rw [ite_eq_right h]
        exact WithTop.coe_le_coe.2 (not_lt.1 htn)
    rw [hset]
    exact MeasurableSet.univ

/-- The reducing time is optional. -/
private lemma isStoppingTime_fellerReducingTime {B : ℕ → Set (OnePoint S)}
    (hBopen : ∀ n, IsOpen (B n)) :
    IsStoppingTime (fellerFiltration S) (fellerReducingTime B) := by
  have hTstop : IsStoppingTime (fellerFiltration S) (fellerHittingTimeSup B) :=
    isStoppingTime_fellerHittingTimeSup_of_isOpen hBopen
  intro t
  have hset : {ω | fellerReducingTime B ω ≤ (t : WithTop ℝ≥0)} =
      (⋂ n, {ω | fellerHit B n ω < fellerHittingTimeSup B ω}) ∩
        {ω | fellerHittingTimeSup B ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [fellerReducingTime, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      by_cases hall : ∀ n, fellerHit B n ω < fellerHittingTimeSup B ω
      · rw [ite_eq_left hall] at h
        exact ⟨hall, h⟩
      · rw [ite_eq_right hall] at h
        exact absurd h (WithTop.not_top_le_coe _)
    · rintro ⟨hall, hle⟩
      rw [ite_eq_left hall]
      exact hle
  rw [hset]
  have hE2 : MeasurableSet[fellerFiltration S t]
      (⋂ n, ({ω | fellerHit B n ω < fellerHittingTimeSup B ω} ∩
        {ω | fellerHit B n ω ≤ (t : WithTop ℝ≥0)})) :=
    MeasurableSet.iInter fun n ↦ measurableSet_fellerHit_lt_sup_inter_le hBopen n t
  have hEq : (⋂ n, {ω | fellerHit B n ω < fellerHittingTimeSup B ω}) ∩
      {ω | fellerHittingTimeSup B ω ≤ (t : WithTop ℝ≥0)} =
      (⋂ n, ({ω | fellerHit B n ω < fellerHittingTimeSup B ω} ∩
        {ω | fellerHit B n ω ≤ (t : WithTop ℝ≥0)})) ∩
        {ω | fellerHittingTimeSup B ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun n ↦ ⟨h1 n, ?_⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun n ↦ (h1 n).1, h2⟩⟩
    exact (h1 n).le.trans h2
  rw [hEq]
  exact hE2.inter (hTstop t)

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The hitting times `T_n` are monotone when the sets `B n` are antitone. -/
private lemma fellerHit_monotone {B : ℕ → Set (OnePoint S)} (hBanti : Antitone B) (ω : FellerPath S) :
    Monotone fun n ↦ fellerHit B n ω :=
  hittingPos_monotone_of_antitone hBanti ω

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- Each announcer is bounded by `n`. -/
private lemma fellerReducingAnnouncer_le (B : ℕ → Set (OnePoint S)) (n : ℕ) (ω : FellerPath S) :
    fellerReducingAnnouncer B n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
  dsimp only [fellerReducingAnnouncer]
  by_cases h : fellerHit B n ω < fellerHittingTimeSup B ω
  · rw [ite_eq_left h]
    exact min_le_right _ _
  · rw [ite_eq_right h]

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The announcers are pointwise monotone. -/
private lemma monotone_fellerReducingAnnouncer {B : ℕ → Set (OnePoint S)} (hBanti : Antitone B) (ω : FellerPath S) :
    Monotone fun n ↦ fellerReducingAnnouncer B n ω := by
  intro n m hnm
  have hnm' : fellerHit B n ω ≤ fellerHit B m ω := fellerHit_monotone hBanti ω hnm
  have hnmW : ((n : ℝ≥0) : WithTop ℝ≥0) ≤ ((m : ℝ≥0) : WithTop ℝ≥0) :=
    WithTop.coe_le_coe.2 (by exact_mod_cast hnm)
  by_cases hm : fellerHit B m ω < fellerHittingTimeSup B ω
  · have hn : fellerHit B n ω < fellerHittingTimeSup B ω := lt_of_le_of_lt hnm' hm
    dsimp only [fellerReducingAnnouncer]
    rw [ite_eq_left hn, ite_eq_left hm]
    exact min_le_min hnm' hnmW
  · dsimp only [fellerReducingAnnouncer]
    rw [ite_eq_right hm]
    exact (fellerReducingAnnouncer_le B n ω).trans hnmW

/-- The sequence `n : WithTop ℝ≥0` tends to `⊤`. -/
private lemma tendsto_natCast_withTop_nnreal :
    Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) atTop (𝓝 (⊤ : WithTop ℝ≥0)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    cases a with
    | top => exact (not_lt_of_ge le_top ha).elim
    | coe r =>
      obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact WithTop.coe_lt_coe.2 (lt_of_lt_of_le (by exact_mod_cast hN) (by exact_mod_cast hn))
  · intro a ha
    exact (not_lt_of_ge le_top ha).elim

/-- If a monotone sequence `f n` has supremum `T`, then `min (f n) n` tends to `T`. -/
private lemma tendsto_min_atTop_of_iSup {f : ℕ → WithTop ℝ≥0} {T : WithTop ℝ≥0}
    (hf : Monotone f) (hT : T = ⨆ n, f n) :
    Tendsto (fun n ↦ min (f n) ((n : ℝ≥0) : WithTop ℝ≥0)) atTop (𝓝 T) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have haT : a < ⨆ n, f n := by rwa [← hT]
    obtain ⟨N1, hN1⟩ := lt_iSup_iff.1 haT
    cases a with
    | top => exact (not_lt_of_ge le_top ha).elim
    | coe r =>
      obtain ⟨N2, hN2⟩ := exists_nat_gt (r : ℝ)
      filter_upwards [eventually_ge_atTop (max N1 N2)] with n hn
      refine lt_min ?_ ?_
      · exact lt_of_lt_of_le hN1 (hf (le_trans (le_max_left _ _) hn))
      · exact WithTop.coe_lt_coe.2 (lt_of_lt_of_le (by exact_mod_cast hN2)
          (by exact_mod_cast (le_trans (le_max_right _ _) hn)))
  · intro a ha
    filter_upwards with n
    refine lt_of_le_of_lt ?_ ha
    exact le_trans (min_le_left _ _) (by rw [hT]; exact le_iSup f n)

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The reducing announcers tend pointwise to the reducing time. -/
private lemma tendsto_fellerReducingAnnouncer {B : ℕ → Set (OnePoint S)} (hBanti : Antitone B) (ω : FellerPath S) :
    Tendsto (fun n ↦ fellerReducingAnnouncer B n ω) atTop (𝓝 (fellerReducingTime B ω)) := by
  classical
  by_cases hall : ∀ n, fellerHit B n ω < fellerHittingTimeSup B ω
  · have hred : fellerReducingTime B ω = fellerHittingTimeSup B ω := by
      dsimp [fellerReducingTime]
      rw [ite_eq_left hall]
    rw [hred]
    have htend := tendsto_min_atTop_of_iSup (fellerHit_monotone hBanti ω)
      (fellerHittingTimeSup_eq_iSup B ω)
    refine htend.congr' ?_
    filter_upwards with n
    dsimp only [fellerReducingAnnouncer]
    rw [ite_eq_left (hall n)]
  · have hred : fellerReducingTime B ω = ⊤ := by
      dsimp [fellerReducingTime]
      rw [ite_eq_right hall]
    rw [hred]
    push Not at hall
    obtain ⟨N, hN⟩ := hall
    have hNeq : fellerHit B N ω = fellerHittingTimeSup B ω := by
      refine le_antisymm ?_ hN
      rw [fellerHittingTimeSup_eq_iSup]
      exact le_iSup (fun n ↦ fellerHit B n ω) N
    have hev : ∀ᶠ n in atTop, fellerReducingAnnouncer B n ω = ((n : ℝ≥0) : WithTop ℝ≥0) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hge : fellerHittingTimeSup B ω ≤ fellerHit B n ω := by
        rw [← hNeq]
        exact fellerHit_monotone hBanti ω hn
      have hnot : ¬ fellerHit B n ω < fellerHittingTimeSup B ω := not_lt.2 hge
      dsimp only [fellerReducingAnnouncer]
      rw [ite_eq_right hnot]
    exact tendsto_natCast_withTop_nnreal.congr' (hev.mono fun n hn ↦ hn.symm)

omit [BorelSpace (OnePoint S)] in
/-- For any measure `P`, a stopping time for the Feller filtration is a stopping time for its
completion. -/
private lemma isStoppingTime_completedFellerFiltration (P : Measure (FellerPath S))
    {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ) :
    IsStoppingTime (completedFellerFiltration P) τ := by
  intro t
  exact P.le_completionWithin (fellerFiltration S t) ((fellerFiltration S).le t) _ (hτ t)

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The announcers stay strictly below the reducing time. -/
private lemma fellerReducingAnnouncer_lt {B : ℕ → Set (OnePoint S)} (ω : FellerPath S) (n : ℕ) :
    fellerReducingAnnouncer B n ω < fellerReducingTime B ω := by
  classical
  by_cases hall : ∀ k, fellerHit B k ω < fellerHittingTimeSup B ω
  · have hred : fellerReducingTime B ω = fellerHittingTimeSup B ω := by
      dsimp [fellerReducingTime]
      rw [ite_eq_left hall]
    rw [hred]
    have hn : fellerHit B n ω < fellerHittingTimeSup B ω := hall n
    dsimp only [fellerReducingAnnouncer]
    rw [ite_eq_left hn]
    by_cases hlt : ((n : ℝ≥0) : WithTop ℝ≥0) < fellerHittingTimeSup B ω
    · exact lt_of_le_of_lt (min_le_right _ _) hlt
    · exact lt_of_le_of_lt (min_le_left _ _) hn
  · have hred : fellerReducingTime B ω = ⊤ := by
      dsimp [fellerReducingTime]
      rw [ite_eq_right hall]
    rw [hred]
    dsimp only [fellerReducingAnnouncer]
    by_cases h : fellerHit B n ω < fellerHittingTimeSup B ω
    · rw [ite_eq_left h]
      exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le h le_top)
    · rw [ite_eq_right h]
      exact WithTop.coe_lt_top _

/-- The reducing time is announced by the sequence of announcers. -/
private lemma isAnnouncedBy_fellerReducingTime (P : Measure (FellerPath S))
    {B : ℕ → Set (OnePoint S)} (hBopen : ∀ n, IsOpen (B n)) (hBanti : Antitone B) :
    IsAnnouncedBy (completedFellerFiltration P) P.completion (fellerReducingTime B)
      (fellerReducingAnnouncer B) where
  isStoppingTime n := isStoppingTime_completedFellerFiltration P
    (isStoppingTime_fellerReducingAnnouncer hBopen n)
  mono := Eventually.of_forall (monotone_fellerReducingAnnouncer hBanti)
  tendsto := Eventually.of_forall (tendsto_fellerReducingAnnouncer hBanti)
  lt := Eventually.of_forall fun ω _ n ↦ fellerReducingAnnouncer_lt ω n

/-- The reducing time is predictable when the sets `B n` are open and antitone. -/
private lemma isPredictableTime_fellerReducingTime (P : Measure (FellerPath S))
    {B : ℕ → Set (OnePoint S)} (hBopen : ∀ n, IsOpen (B n)) (hBanti : Antitone B) :
    IsPredictableTime (completedFellerFiltration P) P.completion (fellerReducingTime B) :=
  ⟨fellerReducingAnnouncer B, isAnnouncedBy_fellerReducingTime P hBopen hBanti⟩

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- On the event where all `T_n` are strictly below `T = t`, the left limit of the path at `t` is
`a`. -/
private lemma leftLim_eq_of_all_lt [T2Space (OnePoint S)] {B : ℕ → Set (OnePoint S)} {a : OnePoint S}
    (hBanti : Antitone B)
    (hBconv : ∀ y : ℕ → OnePoint S, (∀ n, y n ∈ closure (B n)) → Tendsto y atTop (𝓝 a))
    {ω : FellerPath S} {t : ℝ≥0}
    (ht : fellerHittingTimeSup B ω = (t : WithTop ℝ≥0))
    (hall : ∀ n, fellerHit B n ω < fellerHittingTimeSup B ω) :
    Function.leftLim (fun s ↦ (ω.1 s)) t = a := by
  have hfin : ∀ n, fellerHit B n ω ≠ ⊤ := by
    intro n
    exact ne_top_of_lt (lt_of_lt_of_le (hall n) le_top)
  let r : ℕ → ℝ≥0 := fun n ↦ (fellerHit B n ω).untop (hfin n)
  have hr_eq : ∀ n, ((r n : ℝ≥0) : WithTop ℝ≥0) = fellerHit B n ω := fun n ↦ WithTop.coe_untop _ (hfin n)
  have hr_lt : ∀ n, r n < t := by
    intro n
    have h : ((r n : ℝ≥0) : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := by
      rw [hr_eq n, ← ht]
      exact hall n
    exact WithTop.coe_lt_coe.1 h
  have hr_tend : Tendsto r atTop (𝓝 t) := by
    rw [tendsto_order]
    constructor
    · intro b hb
      have hbT : ((b : ℝ≥0) : WithTop ℝ≥0) < fellerHittingTimeSup B ω := by
        rw [ht]
        exact WithTop.coe_lt_coe.2 hb
      rw [fellerHittingTimeSup_eq_iSup] at hbT
      obtain ⟨n, hn⟩ := lt_iSup_iff.1 hbT
      refine eventually_atTop.2 ⟨n, fun m hm ↦ ?_⟩
      have h1 : ((b : ℝ≥0) : WithTop ℝ≥0) < ((r m : ℝ≥0) : WithTop ℝ≥0) := by
        rw [hr_eq m]
        exact lt_of_lt_of_le hn (fellerHit_monotone hBanti ω hm)
      exact WithTop.coe_lt_coe.1 h1
    · intro b hb
      filter_upwards with n
      exact lt_of_lt_of_le (hr_lt n) hb.le
  have hr_within : Tendsto r atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hr_tend, Eventually.of_forall fun n ↦ Set.mem_Iio.2 (hr_lt n)⟩
  have hlim1 : Tendsto (fun n ↦ (ω.1 (r n))) atTop (𝓝 (Function.leftLim (fun s ↦ (ω.1 s)) t)) :=
    (ω.2.isCadlag.tendsto_nhdsLT_leftLim t).comp hr_within
  have hcl : ∀ n, (ω.1 (r n)) ∈ closure (B n) := by
    intro n
    exact mem_closure_of_hittingPos (ω.2.isCadlag.isRightContinuous) (hr_eq n).symm
  have hlim2 : Tendsto (fun n ↦ (ω.1 (r n))) atTop (𝓝 a) := hBconv _ hcl
  exact tendsto_nhds_unique hlim1 hlim2

end FellerReducingTime

/-! ### The Markov property at a deterministic time for null sets -/

section FellerMarkovShift

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- The Markov property at a deterministic time `q`: a measurable set which is null under the law of
`X_q` followed by `Q` is avoided by the shifted path almost surely. -/
private lemma ae_shift_notMem_of_bind_eq_zero (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S))
    [IsProbabilityMeasure ν] (q : ℝ≥0) {N : Set (FellerPath S)} (hN : MeasurableSet N)
    (hN0 : ((ν.bind Q).map (fun ω : FellerPath S ↦ ω.1 q)).bind Q N = 0) :
    ∀ᵐ ω ∂ν.bind Q, ω.shift q ∉ N := by
  have hP : IsProbabilityMeasure (ν.bind Q) := (Kallenberg.Internal.Feller.isFellerProcess_canonical hQ ν).1
  have hτ : IsStoppingTime (fellerFiltration S) fun _ : FellerPath S ↦ (q : WithTop ℝ≥0) :=
    isStoppingTime_const (fellerFiltration S) q
  have hG : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (FellerPath S)) := fun _ h ↦ h.1
  let ξ : FellerPath S → ℝ≥0∞ := N.indicator (1 : FellerPath S → ℝ≥0∞)
  have hξ : Measurable ξ := measurable_const.indicator hN
  have hshift : Measurable fun x : FellerPath S ↦ x.shift q :=
    Kallenberg.Internal.Feller.measurable_fellerPath_shift_comp measurable_const
  have h := Kallenberg.Internal.Feller.condLExp_comp_fellerShift_ae_eq (T := T) (Q := Q) hQ ν hτ
    (σ := fun _ ↦ q) (fun _ _ ↦ rfl) hξ
  have huniv : {x : FellerPath S | (q : WithTop ℝ≥0) ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ WithTop.coe_ne_top
  rw [huniv, Set.indicator_univ] at h
  have h1 : ∫⁻ x, ξ (x.shift q) ∂ν.bind Q = 0 := by
    rw [← lintegral_condLExp hG]
    have h2 : ∫⁻ x, (∫⁻ y, ξ y ∂Q (x.1 q)) ∂ν.bind Q = 0 := by
      have hinner : ∀ x : FellerPath S, (∫⁻ y, ξ y ∂Q (x.1 q)) = Q (x.1 q) N := by
        intro x
        exact lintegral_indicator_one hN
      simp_rw [hinner]
      have hf : Measurable fun x : FellerPath S ↦ x.1 q :=
        (measurable_pi_apply q).comp measurable_subtype_coe
      have hg : Measurable fun z : OnePoint S ↦ Q z N := Q.measurable_coe hN
      rw [← lintegral_map hg hf]
      rw [← Measure.bind_apply hN Q.aemeasurable]
      exact hN0
    rw [← h2]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with x hx
    exact hx WithTop.coe_ne_top
  filter_upwards [(lintegral_eq_zero_iff (hξ.comp hshift)).1 h1] with x hx hmem
  have h1val : ξ (x.shift q) = 1 := by
    dsimp [ξ]
    exact Set.indicator_of_mem hmem _
  exact one_ne_zero (h1val.symm.trans hx)

end FellerMarkovShift

/-! ### Almost sure value of the process at the reducing time -/

section FellerHittingAe

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- Step for `isRegularForItself_iff_ae_preperfect`: for open sets `B n` that decrease to the point
`a`, the canonical Feller process is at `a` at the time `fellerHittingTimeSup B`, almost surely on
the event that this time is finite, under every initial law. -/
theorem ae_eval_fellerHittingTimeSup_eq (hQ : IsFellerFamily T Q) (a : S)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {B : ℕ → Set (OnePoint S)} (hBopen : ∀ n, IsOpen (B n)) (hBanti : Antitone B)
    (hBmem : ∀ n, (a : OnePoint S) ∈ B n)
    (hBconv : ∀ y : ℕ → OnePoint S, (∀ n, y n ∈ closure (B n)) → Tendsto y atTop (𝓝 (a : OnePoint S))) :
    ∀ᵐ ω ∂ν.bind Q, ∀ t : ℝ≥0, fellerHittingTimeSup B ω = (t : WithTop ℝ≥0) →
      (fun s (ω : FellerPath S) ↦ ω.1 s) t ω = (a : OnePoint S) := by
  have hP : IsProbabilityMeasure (ν.bind Q) := (Kallenberg.Internal.Feller.isFellerProcess_canonical hQ ν).1
  have hT'stop : IsStoppingTime (completedFellerFiltration (ν.bind Q)) (fellerReducingTime B) :=
    isStoppingTime_completedFellerFiltration (ν.bind Q)
      (isStoppingTime_fellerReducingTime hBopen)
  have hPred : IsPredictableTime (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion
      (fellerReducingTime B) :=
    isPredictableTime_fellerReducingTime (ν.bind Q) hBopen hBanti
  have hql := ((Kallenberg.isPredictableTime_tfae_leftLim_eq hQ ν hT'stop).out 1 3).mp hPred
  have hBinter : (⋂ n, closure (B n)) = {(a : OnePoint S)} := hBinter_of_tendsto hBmem hBconv
  filter_upwards [hql] with ω hleft t ht
  by_cases hex : ∃ n, fellerHit B n ω = fellerHittingTimeSup B ω
  · exact eval_eq_of_exists_eq hBanti hBinter ht hex
  · have hall : ∀ n, fellerHit B n ω < fellerHittingTimeSup B ω := by
      intro n
      refine lt_of_le_of_ne ?_ ?_
      · rw [fellerHittingTimeSup_eq_iSup]
        exact le_iSup (fun n ↦ fellerHit B n ω) n
      · intro hEq
        exact hex ⟨n, hEq⟩
    have hred : fellerReducingTime B ω = (t : WithTop ℝ≥0) := by
      dsimp [fellerReducingTime]
      rw [ite_eq_left hall]
      exact ht
    have hleft_a : Function.leftLim (fun s ↦ ω.1 s) t = (a : OnePoint S) :=
      leftLim_eq_of_all_lt hBanti hBconv ht hall
    have hleft_x : Function.leftLim (fun s ↦ ω.1 s) t = ω.1 t := hleft t hred
    change ω.1 t = (a : OnePoint S)
    rw [← hleft_x, hleft_a]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- On the event where the reducing time vanishes, the process starts at `a`. -/
private lemma eval_zero_of_fellerHittingTimeSup_eq_zero {B : ℕ → Set (OnePoint S)} {a : OnePoint S}
    (hBanti : Antitone B) (hBinter : (⋂ n, closure (B n)) = {a}) {ω : FellerPath S}
    (h : fellerHittingTimeSup B ω = 0) : (fun s (ω : FellerPath S) ↦ ω.1 s) 0 ω = a := by
  have hall : ∀ n, fellerHit B n ω = fellerHittingTimeSup B ω := by
    intro n
    have h1 : fellerHit B n ω ≤ fellerHittingTimeSup B ω := by
      rw [fellerHittingTimeSup_eq_iSup]
      exact le_iSup (fun n ↦ fellerHit B n ω) n
    have hle : fellerHit B n ω ≤ (0 : WithTop ℝ≥0) := by simpa [h] using h1
    have h0 : fellerHit B n ω = 0 := le_antisymm hle bot_le
    rw [h, h0]
  have ht : fellerHittingTimeSup B ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := by simpa using h
  simpa using eval_eq_of_exists_eq hBanti hBinter ht ⟨0, hall 0⟩

/-- Step for `isRegularForItself_iff_ae_preperfect`: if `a` is regular for itself and the open sets
`B n` decrease to `a`, then `fellerHittingTimeSup B` is the hitting time of `a`, almost surely under
every initial law. -/
theorem ae_eq_hittingPos_singleton_of_isRegularForItself (hQ : IsFellerFamily T Q) (a : S)
    (hreg : IsRegularForItself Q (fun t (ω : FellerPath S) ↦ ω.1 t) (a : OnePoint S))
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {B : ℕ → Set (OnePoint S)} (hBopen : ∀ n, IsOpen (B n)) (hBanti : Antitone B)
    (hBmem : ∀ n, (a : OnePoint S) ∈ B n)
    (hBconv : ∀ y : ℕ → OnePoint S, (∀ n, y n ∈ closure (B n)) → Tendsto y atTop (𝓝 (a : OnePoint S))) :
    ∀ᵐ ω ∂ν.bind Q, fellerHittingTimeSup B ω =
      hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω := by
  let X : ℝ≥0 → FellerPath S → OnePoint S := fun t ω ↦ ω.1 t
  let τ : FellerPath S → WithTop ℝ≥0 := hittingPos X {(a : OnePoint S)}
  let T' : FellerPath S → WithTop ℝ≥0 := fellerHittingTimeSup B
  let P := ν.bind Q
  have hP : IsProbabilityMeasure P := (Kallenberg.Internal.Feller.isFellerProcess_canonical hQ ν).1
  have hTstop : IsStoppingTime (fellerFiltration S) T' :=
    isStoppingTime_fellerHittingTimeSup_of_isOpen hBopen
  have hBinter : (⋂ n, closure (B n)) = {(a : OnePoint S)} := hBinter_of_tendsto hBmem hBconv
  have hXT := ae_eval_fellerHittingTimeSup_eq hQ a ν hBopen hBanti hBmem hBconv
  -- Step 1: the event `{T = 0 ∧ τ ≠ 0}` has measure zero.
  have hT0_subset : {ω : FellerPath S | T' ω = 0} ⊆ {ω : FellerPath S | X 0 ω = (a : OnePoint S)} := by
    intro ω hω
    exact eval_zero_of_fellerHittingTimeSup_eq_zero hBanti hBinter hω
  have hreg_ne : Q (a : OnePoint S) {ω : FellerPath S | τ ω ≠ 0} = 0 :=
    MeasureTheory.ae_iff.mp hreg
  obtain ⟨N, hsubN, hNmeas, hN0⟩ :=
    MeasureTheory.exists_measurable_superset_iff_measure_eq_zero.2 hreg_ne
  let A : Set (FellerPath S) := {ω : FellerPath S | T' ω = 0} ∩ N
  have hT0_meas : MeasurableSet {ω : FellerPath S | T' ω = 0} :=
    hTstop.measurable' (measurableSet_singleton (0 : WithTop ℝ≥0))
  have hAmeas : MeasurableSet A := hT0_meas.inter hNmeas
  have hX0_meas_fun : Measurable fun ω : FellerPath S ↦ ω.1 (0 : ℝ≥0) :=
    (measurable_pi_apply (0 : ℝ≥0)).comp measurable_subtype_coe
  have hX0meas : ∀ x : OnePoint S, MeasurableSet {ω : FellerPath S | X 0 ω = x} := by
    intro x
    exact hX0_meas_fun (measurableSet_singleton x)
  have hMQ : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have hQx0 : ∀ x : OnePoint S, Q x {ω : FellerPath S | X 0 ω = x} = 1 := by
    intro x
    have : IsProbabilityMeasure (Q x) := hMQ.isProbabilityMeasure x
    have hx0 : ∀ᵐ ω ∂Q x, X 0 ω = x := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).2 x
    have hcompl0 : Q x {ω : FellerPath S | X 0 ω = x}ᶜ = 0 := by
      have hne : Q x {ω : FellerPath S | ¬ X 0 ω = x} = 0 := MeasureTheory.ae_iff.mp hx0
      simpa [Set.compl_ofPred] using hne
    exact (MeasureTheory.prob_compl_eq_zero_iff (hX0meas x)).1 hcompl0
  have hQA : ∀ x : OnePoint S, Q x A = 0 := by
    intro x
    have : IsProbabilityMeasure (Q x) := hMQ.isProbabilityMeasure x
    by_cases hx : x = (a : OnePoint S)
    · subst hx
      exact measure_mono_null Set.inter_subset_right hN0
    · have hsub : A ⊆ {ω : FellerPath S | X 0 ω = x}ᶜ := by
        intro ω hω
        have hX0a : X 0 ω = (a : OnePoint S) := hT0_subset hω.1
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
        intro hXx
        exact hx (hXx.symm.trans hX0a)
      have hcompl0 : Q x {ω : FellerPath S | X 0 ω = x}ᶜ = 0 :=
        (MeasureTheory.prob_compl_eq_zero_iff (hX0meas x)).2 (hQx0 x)
      exact measure_mono_null hsub hcompl0
  have hPA : P A = 0 := by
    rw [Measure.bind_apply hAmeas Q.aemeasurable]
    have hfun : (fun x : OnePoint S ↦ Q x A) = fun _ ↦ (0 : ℝ≥0∞) := funext hQA
    rw [hfun]
    simp
  have hzero_bad : P {ω : FellerPath S | T' ω = 0 ∧ τ ω ≠ 0} = 0 := by
    refine measure_mono_null ?_ hPA
    intro ω hω
    exact ⟨hω.1, hsubN hω.2⟩
  -- Step 2: on `{T ≠ 0}`, `T < τ` is impossible outside a null set.
  have hbad : ∀ᵐ ω ∂P, ¬ (T' ω ≠ 0 ∧ T' ω < τ ω) := by
    filter_upwards [hXT] with ω hXTω hbad
    have hTfin : T' ω < ⊤ := lt_of_lt_of_le hbad.2 le_top
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hTfin)
    have htpos : 0 < t := by
      by_contra hle
      have h0 : t = 0 := le_antisymm (not_lt.1 hle) zero_le
      have hT0 : T' ω = 0 := by
        rw [← ht, h0]
        simp
      exact hbad.1 hT0
    have hXt : X t ω = (a : OnePoint S) := hXTω t ht.symm
    have hτle : τ ω ≤ T' ω := by
      rw [← ht]
      exact hittingPos_le_of_mem htpos (by simpa using hXt)
    exact not_lt_of_ge hτle hbad.2
  have hbad_tau : P {ω : FellerPath S | T' ω ≠ 0 ∧ T' ω < τ ω} = 0 := by
    have := MeasureTheory.ae_iff.mp hbad
    simpa using this
  -- Step 3: combine, using `T ≤ τ`.
  have hle : ∀ ω, T' ω ≤ τ ω := fellerHittingTimeSup_le_hittingPos hBmem
  have hlt_zero : P {ω : FellerPath S | T' ω < τ ω} = 0 := by
    have hsub : {ω : FellerPath S | T' ω < τ ω} ⊆
        {ω : FellerPath S | T' ω = 0 ∧ τ ω ≠ 0} ∪
          {ω : FellerPath S | T' ω ≠ 0 ∧ T' ω < τ ω} := by
      intro ω hω
      by_cases h0 : T' ω = 0
      · left
        exact ⟨h0, fun hτ0 ↦ (lt_irrefl (0 : WithTop ℝ≥0) (by simp [Set.mem_ofPred_eq, h0, hτ0] at hω))⟩
      · right
        exact ⟨h0, hω⟩
    exact measure_mono_null hsub (measure_union_null hzero_bad hbad_tau)
  have hneq : P {ω : FellerPath S | ¬ (T' ω = τ ω)} = 0 := by
    have hset : {ω : FellerPath S | ¬ (T' ω = τ ω)} = {ω : FellerPath S | T' ω < τ ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun hne ↦ lt_of_le_of_ne (hle ω) hne,
        fun hlt hEq ↦ (lt_irrefl (τ ω)) (hEq ▸ hlt)⟩
    rw [hset]
    exact hlt_zero
  exact MeasureTheory.ae_iff.2 hneq

/-- At an optional time where the process is at `a`, if `a` is regular for itself, then returns to
`a` occur arbitrarily soon after that time, almost surely under `Q a`. -/
private theorem ae_exists_mem_Ioo_of_isStoppingTime (hQ : IsFellerFamily T Q) (a : S)
    (hreg : IsRegularForItself Q (fun t (ω : FellerPath S) ↦ ω.1 t) (a : OnePoint S))
    {B : ℕ → Set (OnePoint S)} (hBopen : ∀ n, IsOpen (B n)) (hBanti : Antitone B)
    (hBmem : ∀ n, (a : OnePoint S) ∈ B n)
    (hBconv : ∀ y : ℕ → OnePoint S, (∀ n, y n ∈ closure (B n)) → Tendsto y atTop (𝓝 (a : OnePoint S)))
    {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ)
    (hXτ : ∀ᵐ ω ∂Q (a : OnePoint S), τ ω ≠ ⊤ →
      (fun s (ω : FellerPath S) ↦ ω.1 s) ((τ ω).untopD 0) ω = (a : OnePoint S))
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∀ᵐ ω ∂Q (a : OnePoint S), τ ω ≠ ⊤ →
      ∃ t : ℝ≥0, (τ ω).untopD 0 < t ∧ t < (τ ω).untopD 0 + ε ∧
        (fun s (ω : FellerPath S) ↦ ω.1 s) t ω = (a : OnePoint S) := by
  let X : ℝ≥0 → FellerPath S → OnePoint S := fun t ω ↦ ω.1 t
  let T' : FellerPath S → WithTop ℝ≥0 := fellerHittingTimeSup B
  let P : Measure (FellerPath S) := Q (a : OnePoint S)
  have hMQ : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have hP : IsProbabilityMeasure P := hMQ.isProbabilityMeasure (a : OnePoint S)
  have hTτ : ∀ᵐ ω ∂P, T' ω = hittingPos X {(a : OnePoint S)} ω := by
    have h := ae_eq_hittingPos_singleton_of_isRegularForItself hQ a hreg
      (Measure.dirac (a : OnePoint S)) hBopen hBanti hBmem hBconv
    rwa [Measure.dirac_bind Q.measurable] at h
  have hTstop : IsStoppingTime (fellerFiltration S) T' :=
    isStoppingTime_fellerHittingTimeSup_of_isOpen hBopen
  have hTlt_ae : ∀ᵐ ω ∂P, T' ω < (ε : WithTop ℝ≥0) := by
    filter_upwards [hTτ, hreg] with ω hT h0
    rw [hT, h0]
    exact WithTop.coe_lt_coe.2 hε
  have hTlt_compl : P {ω : FellerPath S | ¬ T' ω < (ε : WithTop ℝ≥0)} = 0 :=
    MeasureTheory.ae_iff.mp hTlt_ae
  have hTlt_meas : MeasurableSet {ω : FellerPath S | T' ω < (ε : WithTop ℝ≥0)} :=
    hTstop.measurable' measurableSet_Iio
  have hbad_ne : P {ω : FellerPath S | T' ω ≠ hittingPos X {(a : OnePoint S)} ω} = 0 :=
    MeasureTheory.ae_iff.mp hTτ
  obtain ⟨N, hsubN, hNmeas, hN0⟩ :=
    MeasureTheory.exists_measurable_superset_iff_measure_eq_zero.2 hbad_ne
  let C : Set (FellerPath S) := {ω : FellerPath S | T' ω < (ε : WithTop ℝ≥0)} \ N
  have hCmeas : MeasurableSet C := hTlt_meas.diff hNmeas
  have hCcompl0 : P Cᶜ = 0 := by
    have hset : Cᶜ = {ω : FellerPath S | ¬ T' ω < (ε : WithTop ℝ≥0)} ∪ N := by
      ext ω
      simp only [C, Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
      tauto
    rw [hset]
    exact measure_union_null hTlt_compl hN0
  have hshift := ae_shift_notMem_of_isStoppingTime_of_measure_eq_zero (T := T) (Q := Q)
    hQ (Measure.dirac (a : OnePoint S)) hτ hCmeas.compl (z := (a : OnePoint S)) hCcompl0
  rw [Measure.dirac_bind Q.measurable] at hshift
  filter_upwards [hshift, hXτ] with ω hshiftω hXτω hτne
  have hXω : X ((τ ω).untopD 0) ω = (a : OnePoint S) := hXτω hτne
  have hnotC : ω.shift ((τ ω).untopD 0) ∉ Cᶜ := hshiftω hτne hXω
  have hmemC : ω.shift ((τ ω).untopD 0) ∈ C := not_not.1 hnotC
  have hTlt : T' (ω.shift ((τ ω).untopD 0)) < (ε : WithTop ℝ≥0) := hmemC.1
  have hnotN : ω.shift ((τ ω).untopD 0) ∉ N := hmemC.2
  have hTeq : T' (ω.shift ((τ ω).untopD 0)) = hittingPos X {(a : OnePoint S)} (ω.shift ((τ ω).untopD 0)) := by
    by_contra hne
    exact hnotN (hsubN hne)
  have hhitlt : hittingPos X {(a : OnePoint S)} (ω.shift ((τ ω).untopD 0)) < (ε : WithTop ℝ≥0) := by
    rwa [← hTeq]
  obtain ⟨s, hs0, hsX, hslt⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 hhitlt
  refine ⟨s + (τ ω).untopD 0, ?_, ?_, ?_⟩
  · exact lt_add_of_pos_left ((τ ω).untopD 0) hs0
  · have hslt' : s < ε := WithTop.coe_lt_coe.1 hslt
    have h := add_lt_add_of_lt_of_le hslt' (le_refl ((τ ω).untopD 0))
    simpa [add_comm] using h
  · have hshift_apply : (ω.shift ((τ ω).untopD 0)).1 s = ω.1 (s + (τ ω).untopD 0) :=
      Kallenberg.Internal.Feller.fellerShift_apply ω ((τ ω).untopD 0) s
    rw [← hshift_apply]
    exact hsX

/-- After a deterministic shift `q`, the reducing time equals the hitting time of `a`, and the
process is at `a` when the reducing time is finite, almost surely under `Q a`. -/
private theorem ae_shift_fellerHittingTimeSup_props (hQ : IsFellerFamily T Q) (a : S)
    (hreg : IsRegularForItself Q (fun t (ω : FellerPath S) ↦ ω.1 t) (a : OnePoint S))
    {B : ℕ → Set (OnePoint S)} (hBopen : ∀ n, IsOpen (B n)) (hBanti : Antitone B)
    (hBmem : ∀ n, (a : OnePoint S) ∈ B n)
    (hBconv : ∀ y : ℕ → OnePoint S, (∀ n, y n ∈ closure (B n)) → Tendsto y atTop (𝓝 (a : OnePoint S)))
    (q : ℝ≥0) :
    (∀ᵐ ω ∂Q (a : OnePoint S), fellerHittingTimeSup B (ω.shift q) =
        hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} (ω.shift q)) ∧
      (∀ᵐ ω ∂Q (a : OnePoint S), fellerHittingTimeSup B (ω.shift q) ≠ ⊤ →
        (fun s (ω : FellerPath S) ↦ ω.1 s) ((fellerHittingTimeSup B (ω.shift q)).untopD 0) (ω.shift q)
          = (a : OnePoint S)) := by
  let X : ℝ≥0 → FellerPath S → OnePoint S := fun t ω ↦ ω.1 t
  let T' : FellerPath S → WithTop ℝ≥0 := fellerHittingTimeSup B
  let τ : FellerPath S → WithTop ℝ≥0 := hittingPos X {(a : OnePoint S)}
  let νq : Measure (OnePoint S) := (Q (a : OnePoint S)).map (fun ω : FellerPath S ↦ ω.1 q)
  have hMQ : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have hmeasq : AEMeasurable (fun ω : FellerPath S ↦ ω.1 q) (Q (a : OnePoint S)) :=
    ((measurable_pi_apply q).comp measurable_subtype_coe).aemeasurable
  have hνq : IsProbabilityMeasure νq :=
    (Measure.isProbabilityMeasure_map_iff hmeasq).2 (hMQ.isProbabilityMeasure (a : OnePoint S))
  have hTτ_q : ∀ᵐ ω ∂νq.bind Q, T' ω = τ ω := by
    have h := ae_eq_hittingPos_singleton_of_isRegularForItself hQ a hreg νq hBopen hBanti hBmem hBconv
    simpa [T', τ, X] using h
  have hXT_q : ∀ᵐ ω ∂νq.bind Q, ∀ t : ℝ≥0, T' ω = (t : WithTop ℝ≥0) → X t ω = (a : OnePoint S) := by
    have h := ae_eval_fellerHittingTimeSup_eq hQ a νq hBopen hBanti hBmem hBconv
    simpa [T', X] using h
  let BadXT : Set (FellerPath S) :=
    {ω : FellerPath S | T' ω ≠ ⊤ ∧ X ((T' ω).untopD 0) ω ≠ (a : OnePoint S)}
  have hTstop : IsStoppingTime (fellerFiltration S) T' :=
    isStoppingTime_fellerHittingTimeSup_of_isOpen hBopen
  have hXTmeas : Measurable fun ω : FellerPath S ↦ X ((T' ω).untopD 0) ω :=
    Kallenberg.Internal.Feller.measurable_fellerPath_eval_comp
      ((hTstop.measurable'.untopD 0))
  have hBadXTmeas : MeasurableSet BadXT := by
    have h1 : MeasurableSet {ω : FellerPath S | T' ω ≠ ⊤} :=
      hTstop.measurable' (measurableSet_singleton ⊤).compl
    have h2 : MeasurableSet {ω : FellerPath S | X ((T' ω).untopD 0) ω ≠ (a : OnePoint S)} :=
      (hXTmeas (measurableSet_singleton (a : OnePoint S))).compl
    exact h1.inter h2
  have hBadXT0 : (νq.bind Q) BadXT = 0 := by
    have hae : ∀ᵐ ω ∂νq.bind Q, ¬ (ω ∈ BadXT) := by
      filter_upwards [hXT_q] with ω hω hmem
      have hne : T' ω ≠ ⊤ := hmem.1
      have hX : X ((T' ω).untopD 0) ω = (a : OnePoint S) := by
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
        have h1 : (T' ω).untopD 0 = t := by
          rw [← ht]
          rfl
        rw [h1]
        exact hω t ht.symm
      exact hmem.2 hX
    have := MeasureTheory.ae_iff.mp hae
    simpa [BadXT] using this
  have hbad_ne : (νq.bind Q) {ω : FellerPath S | T' ω ≠ τ ω} = 0 := by
    have := MeasureTheory.ae_iff.mp hTτ_q
    simpa using this
  obtain ⟨Nτ, hsubNτ, hNτmeas, hNτ0⟩ :=
    MeasureTheory.exists_measurable_superset_iff_measure_eq_zero.2 hbad_ne
  let N : Set (FellerPath S) := Nτ ∪ BadXT
  have hNmeas : MeasurableSet N := hNτmeas.union hBadXTmeas
  have hN0 : (νq.bind Q) N = 0 := measure_union_null hNτ0 hBadXT0
  have hshift0 : ((Measure.dirac (a : OnePoint S)).bind Q).map (fun ω : FellerPath S ↦ ω.1 q) = νq := by
    rw [Measure.dirac_bind Q.measurable]
  have hN0' : (((Measure.dirac (a : OnePoint S)).bind Q).map (fun ω : FellerPath S ↦ ω.1 q)).bind Q N = 0 := by
    rw [hshift0]
    exact hN0
  have hshift := ae_shift_notMem_of_bind_eq_zero (T := T) (Q := Q) hQ
    (Measure.dirac (a : OnePoint S)) q hNmeas hN0'
  rw [Measure.dirac_bind Q.measurable] at hshift
  constructor
  · filter_upwards [hshift] with ω hω
    by_contra hne
    exact hω (Or.inl (hsubNτ hne))
  · filter_upwards [hshift] with ω hω hTne
    by_contra hXne
    exact hω (Or.inr ⟨hTne, hXne⟩)

end FellerHittingAe

/-! ### A convenient family of shrinking balls -/

section ShrinkingBalls

/-- The radius `1 / (n + 1)` used for the shrinking neighbourhoods. -/
private noncomputable def ballRadius (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

private lemma ballRadius_pos (n : ℕ) : 0 < ballRadius n := by
  dsimp [ballRadius]
  positivity

private lemma ballRadius_antitone : Antitone ballRadius := by
  intro n m hnm
  dsimp [ballRadius]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]

/-- For the one-point compactification of `S`, there is a decreasing family of open balls around any
point whose closures shrink to the point in the strong sense that any sequence in the closures
converges to it. -/
private lemma exists_ball_family (a : OnePoint S) :
    ∃ B : ℕ → Set (OnePoint S),
      (∀ n, IsOpen (B n)) ∧ Antitone B ∧ (∀ n, a ∈ B n) ∧
      (∀ y : ℕ → OnePoint S, (∀ n, y n ∈ closure (B n)) → Tendsto y atTop (𝓝 a)) := by
  have hPol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  let B : ℕ → Set (OnePoint S) := fun n ↦ Metric.ball a (ballRadius n : ℝ)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro n
    exact Metric.isOpen_ball
  · intro n m hnm
    apply Metric.ball_subset_ball
    exact NNReal.coe_le_coe.2 (ballRadius_antitone hnm)
  · intro n
    exact Metric.mem_ball_self (NNReal.coe_pos.2 (ballRadius_pos n))
  · intro y hy
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : ballRadius n ≤ ballRadius N := ballRadius_antitone hn
    have hcl : y n ∈ Metric.closedBall a (ballRadius n : ℝ) :=
      Metric.closure_ball_subset_closedBall (hy n)
    have hdist : dist (y n) a ≤ (ballRadius n : ℝ) := Metric.mem_closedBall.1 hcl
    have hleR : (ballRadius n : ℝ) ≤ (ballRadius N : ℝ) := NNReal.coe_le_coe.2 hle
    have hNeq : (ballRadius N : ℝ) = 1 / ((N : ℝ) + 1) := by
      dsimp [ballRadius]
      push_cast
      rfl
    have hNlt : (1 : ℝ) / ((N : ℝ) + 1) < ε := by simpa using hN
    exact lt_of_le_of_lt (hdist.trans (hleR.trans_eq hNeq)) hNlt

end ShrinkingBalls

/-- From a vanishing hitting time, the process hits `a` at a positive time in any interval `(0, ε)`.
-/
private lemma exists_mem_Ioo_of_hittingPos_eq_zero {Ω S : Type*} {X : ℝ≥0 → Ω → S} {a : S} {ω : Ω}
    (hτ : hittingPos X {a} ω = 0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ s : ℝ≥0, 0 < s ∧ s < ε ∧ X s ω = a := by
  have hlt : hittingPos X {a} ω < (ε : WithTop ℝ≥0) := by
    rw [hτ]
    exact WithTop.coe_lt_coe.2 hε
  obtain ⟨s, hs0, hsX, hslt⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 hlt
  exact ⟨s, hs0, WithTop.coe_lt_coe.1 hslt, hsX⟩

/-- For any positive real `δ`, some ball radius is smaller than `δ`. -/
private lemma exists_ballRadius_lt {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, (ballRadius n : ℝ) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, ?_⟩
  dsimp [ballRadius]
  push_cast
  exact hn

/-- If `0` is an accumulation point of itself in the zero set of `X`, then the hitting time of the
zero is `0`. -/
private lemma hittingPos_eq_zero_of_preperfect {Ω S : Type*} {X : ℝ≥0 → Ω → S} {a : S} {ω : Ω}
    (h0 : X 0 ω = a) (hpre : Preperfect {t : ℝ≥0 | X t ω = a}) :
    hittingPos X {a} ω = 0 := by
  have h0mem : (0 : ℝ≥0) ∈ {t : ℝ≥0 | X t ω = a} := h0
  have hlt_all : ∀ n : ℕ, hittingPos X {a} ω < ((ballRadius n : ℝ≥0) : WithTop ℝ≥0) := by
    intro n
    have hε : (0 : ℝ≥0) < ballRadius n := ballRadius_pos n
    have hU : Set.Iio (ballRadius n) ∈ 𝓝 (0 : ℝ≥0) := isOpen_Iio.mem_nhds hε
    obtain ⟨y, ⟨hyU, hyC⟩, hyNe⟩ := (preperfect_iff_nhds.1 hpre) 0 h0mem (Set.Iio (ballRadius n)) hU
    have hy0 : 0 < y := lt_of_le_of_ne zero_le (Ne.symm hyNe)
    have hyX : X y ω = a := hyC
    exact lt_of_le_of_lt (hittingPos_le_of_mem hy0 hyX) (WithTop.coe_lt_coe.2 hyU)
  by_contra hne
  have hpos : (0 : WithTop ℝ≥0) < hittingPos X {a} ω := lt_of_le_of_ne bot_le (Ne.symm hne)
  cases hτ : hittingPos X {a} ω with
  | top =>
    have := hlt_all 0
    rw [hτ] at this
    exact not_top_lt this
  | coe r =>
    have hr : 0 < r := WithTop.coe_lt_coe.1 (by simpa [hτ] using hpos)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr)
    have hτlt := hlt_all n
    rw [hτ] at hτlt
    have h1 : r < ballRadius n := WithTop.coe_lt_coe.1 hτlt
    have hlt_r : (ballRadius n : ℝ) < (r : ℝ) := by
      dsimp [ballRadius]
      push_cast
      exact hn
    have h2 : ballRadius n < r := by
      exact_mod_cast hlt_r
    exact (lt_asymm h1 h2)

/-! ### Hitting times after a deterministic shift -/

section ShiftedHitting

variable {S : Type*} [TopologicalSpace S] [T2Space (OnePoint S)] [MeasurableSpace (OnePoint S)]

/-- The reducing time applied after a deterministic time `q`: `q + T ∘ θ_q`. -/
private noncomputable def fellerShiftedHittingTimeSup (B : ℕ → Set (OnePoint S)) (q : ℝ≥0)
    (ω : FellerPath S) : WithTop ℝ≥0 :=
  (q : WithTop ℝ≥0) + fellerHittingTimeSup B (ω.shift q)

/-- The reducing time after a deterministic time is optional. -/
private lemma isStoppingTime_fellerShiftedHittingTimeSup [LocallyCompactSpace S] [SecondCountableTopology S]
    [T2Space S] [BorelSpace (OnePoint S)] {B : ℕ → Set (OnePoint S)} (hBopen : ∀ n, IsOpen (B n)) (q : ℝ≥0) :
    IsStoppingTime (fellerFiltration S) (fellerShiftedHittingTimeSup B q) := by
  have hPol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  have hTstop : IsStoppingTime (fellerFiltration S) (fellerHittingTimeSup B) :=
    isStoppingTime_fellerHittingTimeSup_of_isOpen hBopen
  have hC : ∀ x : ℝ≥0 → OnePoint S, IsFellerPath x → IsRightContinuous x :=
    fun _ hx ↦ hx.isCadlag.isRightContinuous
  have hθ : ∀ t (x : FellerPath S), (FellerPath.shift t x).1 = shiftPath t x.1 := fun _ _ ↦ rfl
  have hqstop : IsStoppingTime (fellerFiltration S) (fun _ : FellerPath S ↦ (q : WithTop ℝ≥0)) :=
    isStoppingTime_const _ _
  have hst := Kallenberg.Internal.Markov.isStoppingTime_iteratedTime_of_isRightContinuous
    (C := IsFellerPath) hC hθ hqstop hTstop
  have hfun : MeasureTheory.iteratedTime FellerPath.shift
      (fun _ : FellerPath S ↦ (q : WithTop ℝ≥0)) (fellerHittingTimeSup B) =
      fellerShiftedHittingTimeSup B q := by
    funext ω
    exact Kallenberg.Internal.Markov.iteratedTime_of_eq_coe FellerPath.shift (fellerHittingTimeSup B) rfl
  rw [hfun] at hst
  exact hst

omit [MeasurableSpace (OnePoint S)] in
/-- If there is no hit of `a` strictly between `q` and `t`, and `t` is a hit, then the shifted
reducing time is `t`. -/
private lemma fellerShiftedHittingTimeSup_eq_of_no_intermediate_hit
    {B : ℕ → Set (OnePoint S)} {a : OnePoint S} {ω : FellerPath S} {q t : ℝ≥0}
    (hq_lt : q < t)
    (hTτ : fellerHittingTimeSup B (ω.shift q) =
      hittingPos (fun s (ω : FellerPath S) ↦ ω.1 s) {a} (ω.shift q))
    (ht_hit : (fun s (ω : FellerPath S) ↦ ω.1 s) t ω = a)
    (hno : ∀ s : ℝ≥0, q < s → s < t → (fun s (ω : FellerPath S) ↦ ω.1 s) s ω ≠ a) :
    fellerShiftedHittingTimeSup B q ω = (t : WithTop ℝ≥0) := by
  let X : ℝ≥0 → FellerPath S → OnePoint S := fun s ω ↦ ω.1 s
  have hτ_le : hittingPos X {a} (ω.shift q) ≤ ((t - q : ℝ≥0) : WithTop ℝ≥0) := by
    refine hittingPos_le_of_mem ?_ ?_
    · exact tsub_pos_of_lt hq_lt
    · simp only [Set.mem_singleton_iff, X]
      rw [Kallenberg.Internal.Feller.fellerShift_apply]
      have hsub : (t - q) + q = t := tsub_add_cancel_of_le hq_lt.le
      rw [hsub]
      exact ht_hit
  have hτ_ge : ((t - q : ℝ≥0) : WithTop ℝ≥0) ≤ hittingPos X {a} (ω.shift q) := by
    apply le_sInf
    rintro _ ⟨r, ⟨hr0, hrX⟩, rfl⟩
    by_contra hlt
    push Not at hlt
    have hlt' : r < t - q := WithTop.coe_lt_coe.1 hlt
    have hrq_gt : q < r + q := by
      simpa [add_comm] using lt_add_of_pos_left q hr0
    have hrq_lt : r + q < t := by
      have h := add_lt_add_left hlt' q
      rwa [tsub_add_cancel_of_le hq_lt.le] at h
    have hXrq : X (r + q) ω = a := by
      have hshift := Kallenberg.Internal.Feller.fellerShift_apply ω q r
      -- (ω.shift q).1 r = ω.1 (r + q)
      have : X r (ω.shift q) = X (r + q) ω := hshift
      rw [← this]
      exact hrX
    exact hno (r + q) hrq_gt hrq_lt hXrq
  have hτ_eq : hittingPos X {a} (ω.shift q) = ((t - q : ℝ≥0) : WithTop ℝ≥0) :=
    le_antisymm hτ_le hτ_ge
  calc fellerShiftedHittingTimeSup B q ω
      = (q : WithTop ℝ≥0) + fellerHittingTimeSup B (ω.shift q) := rfl
    _ = (q : WithTop ℝ≥0) + hittingPos X {a} (ω.shift q) := by rw [hTτ]
    _ = (q : WithTop ℝ≥0) + ((t - q : ℝ≥0) : WithTop ℝ≥0) := by rw [hτ_eq]
    _ = ((q + (t - q) : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_add q (t - q)
    _ = (t : WithTop ℝ≥0) := by rw [add_tsub_cancel_of_le hq_lt.le]

end ShiftedHitting

section Main

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- [kallenberg2021], before Theorem 29.24: the point `a ∈ S` is regular for itself iff, almost
surely under `P_a`, the set `{t ≥ 0 ; X_t = a}` has no isolated point. -/
theorem isRegularForItself_iff_ae_preperfect (hQ : IsFellerFamily T Q) (a : S) :
    IsRegularForItself Q (fun t (ω : FellerPath S) ↦ ω.1 t) (a : OnePoint S) ↔
      ∀ᵐ ω ∂Q a, Preperfect {t | ω.1 t = (a : OnePoint S)} := by
  let X : ℝ≥0 → FellerPath S → OnePoint S := fun t ω ↦ ω.1 t
  let ta : OnePoint S := (a : OnePoint S)
  let τ : FellerPath S → WithTop ℝ≥0 := hittingPos X {ta}
  obtain ⟨B, hBopen, hBanti, hBmem, hBconv⟩ := exists_ball_family ta
  have hBinter : (⋂ n, closure (B n)) = {ta} := hBinter_of_tendsto hBmem hBconv
  have hTstop : IsStoppingTime (fellerFiltration S) (fellerHittingTimeSup B) :=
    isStoppingTime_fellerHittingTimeSup_of_isOpen hBopen
  have hMQ : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have hX0_ae : ∀ᵐ ω ∂Q ta, X 0 ω = ta := by
    have h := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).2 ta
    simpa [X] using h
  constructor
  · -- regularity implies preperfectness
    intro hreg
    have hshift_ae : ∀ᵐ ω ∂Q ta, ∀ q : ℚ≥0,
        fellerHittingTimeSup B (ω.shift (q : ℝ≥0)) =
          hittingPos X {ta} (ω.shift (q : ℝ≥0)) := by
      rw [MeasureTheory.ae_all_iff]
      intro q
      exact (ae_shift_fellerHittingTimeSup_props hQ a hreg hBopen hBanti hBmem hBconv (q : ℝ≥0)).1
    have hXT_shift_ae : ∀ᵐ ω ∂Q ta, ∀ q : ℚ≥0,
        fellerHittingTimeSup B (ω.shift (q : ℝ≥0)) ≠ ⊤ →
          X ((fellerHittingTimeSup B (ω.shift (q : ℝ≥0))).untopD 0) (ω.shift (q : ℝ≥0)) = ta := by
      rw [MeasureTheory.ae_all_iff]
      intro q
      exact (ae_shift_fellerHittingTimeSup_props hQ a hreg hBopen hBanti hBmem hBconv (q : ℝ≥0)).2
    have hX_Tq_ae : ∀ᵐ ω ∂Q ta, ∀ q : ℚ≥0,
        fellerShiftedHittingTimeSup B (q : ℝ≥0) ω ≠ ⊤ →
          X ((fellerShiftedHittingTimeSup B (q : ℝ≥0) ω).untopD 0) ω = ta := by
      filter_upwards [hXT_shift_ae] with ω hω q hTqne
      have hTne : fellerHittingTimeSup B (ω.shift (q : ℝ≥0)) ≠ ⊤ := by
        intro htop
        apply hTqne
        dsimp [fellerShiftedHittingTimeSup]
        rw [htop]
        exact WithTop.add_eq_top.2 (Or.inr rfl)
      have hX := hω q hTne
      have hTq_eq : fellerShiftedHittingTimeSup B (q : ℝ≥0) ω =
          (((q : ℝ≥0) + (fellerHittingTimeSup B (ω.shift (q : ℝ≥0))).untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
        dsimp [fellerShiftedHittingTimeSup]
        have hT : fellerHittingTimeSup B (ω.shift (q : ℝ≥0)) =
            (((fellerHittingTimeSup B (ω.shift (q : ℝ≥0))).untopD 0 : ℝ≥0) : WithTop ℝ≥0) :=
          eq_coe_untopD hTne
        rw [hT]
        exact (WithTop.coe_add (q : ℝ≥0) ((fellerHittingTimeSup B (ω.shift (q : ℝ≥0))).untopD 0)).symm
      have hTq0 : (fellerShiftedHittingTimeSup B (q : ℝ≥0) ω).untopD 0 =
          (q : ℝ≥0) + (fellerHittingTimeSup B (ω.shift (q : ℝ≥0))).untopD 0 := by
        rw [hTq_eq]
        exact WithTop.untopD_coe 0 _
      have hshift_eq : X ((fellerShiftedHittingTimeSup B (q : ℝ≥0) ω).untopD 0) ω =
          X ((fellerHittingTimeSup B (ω.shift (q : ℝ≥0))).untopD 0) (ω.shift (q : ℝ≥0)) := by
        rw [hTq0, add_comm]
        exact (Kallenberg.Internal.Feller.fellerShift_apply ω (q : ℝ≥0)
          ((fellerHittingTimeSup B (ω.shift (q : ℝ≥0))).untopD 0)).symm
      rw [hshift_eq]
      exact hX
    have hret_ae : ∀ᵐ ω ∂Q ta, ∀ q : ℚ≥0, ∀ n : ℕ,
        fellerShiftedHittingTimeSup B (q : ℝ≥0) ω ≠ ⊤ →
          ∃ t : ℝ≥0, (fellerShiftedHittingTimeSup B (q : ℝ≥0) ω).untopD 0 < t ∧
            t < (fellerShiftedHittingTimeSup B (q : ℝ≥0) ω).untopD 0 + ballRadius n ∧ X t ω = ta := by
      rw [MeasureTheory.ae_all_iff]
      intro q
      have hTqstop : IsStoppingTime (fellerFiltration S) (fellerShiftedHittingTimeSup B (q : ℝ≥0)) :=
        isStoppingTime_fellerShiftedHittingTimeSup hBopen (q : ℝ≥0)
      have hXτ_q : ∀ᵐ ω ∂Q ta, fellerShiftedHittingTimeSup B (q : ℝ≥0) ω ≠ ⊤ →
          X ((fellerShiftedHittingTimeSup B (q : ℝ≥0) ω).untopD 0) ω = ta := by
        filter_upwards [hX_Tq_ae] with ω hω
        exact hω q
      rw [MeasureTheory.ae_all_iff]
      intro n
      exact ae_exists_mem_Ioo_of_isStoppingTime hQ a hreg hBopen hBanti hBmem hBconv
        hTqstop hXτ_q (ballRadius n) (ballRadius_pos n)
    filter_upwards [hX0_ae, hreg, hshift_ae, hX_Tq_ae, hret_ae] with ω hX0ω hregω hshiftω hX_Tqω hretω
    rw [preperfect_iff_nhds]
    intro t ht U hU
    by_cases ht0 : t = 0
    · subst ht0
      obtain ⟨δ, hδpos, hballU⟩ := Metric.mem_nhds_iff.1 hU
      obtain ⟨n, hn⟩ := exists_ballRadius_lt hδpos
      obtain ⟨s, hs0, hslt, hsX⟩ := exists_mem_Ioo_of_hittingPos_eq_zero hregω (ballRadius_pos n)
      refine ⟨s, ⟨?_, ?_⟩, hs0.ne'⟩
      · apply hballU
        rw [Metric.mem_ball, NNReal.dist_eq]
        rw [NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg s)]
        exact lt_of_lt_of_le (by exact_mod_cast hslt) hn.le
      · exact hsX
    · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
      have htX : X t ω = ta := ht
      by_contra hnoExist
      push Not at hnoExist
      obtain ⟨δ, hδpos, hballU⟩ := Metric.mem_nhds_iff.1 hU
      have hmax_lt : max (0 : ℝ) ((t : ℝ) - δ) < (t : ℝ) := by
        exact max_lt (by exact_mod_cast htpos) (by linarith)
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hmax_lt
      have hq_nonneg : (0 : ℚ) ≤ q := by
        have h0 : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq_gt)
        exact_mod_cast h0
      let q' : ℚ≥0 := ⟨q, hq_nonneg⟩
      have hq'_lt_R : (q' : ℝ) < (t : ℝ) := hq_lt
      have hq'_lt : (q' : ℝ≥0) < t := by exact_mod_cast hq'_lt_R
      have hq'_gt : (t : ℝ) - δ < (q' : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_gt
      have hno_between : ∀ s : ℝ≥0, (q' : ℝ≥0) < s → s < t → X s ω ≠ ta := by
        intro s hqs hst hsX
        have hs_mem : s ∈ U ∩ {t : ℝ≥0 | X t ω = ta} := by
          refine ⟨?_, hsX⟩
          apply hballU
          rw [Metric.mem_ball, NNReal.dist_eq]
          have hqsR : (q' : ℝ) < (s : ℝ) := by exact_mod_cast hqs
          have hstR : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
          rw [abs_of_neg (by linarith)]
          linarith
        have h_eq_t := hnoExist s hs_mem
        exact (ne_of_lt hst) h_eq_t
      have hTq_eq : fellerShiftedHittingTimeSup B (q' : ℝ≥0) ω = (t : WithTop ℝ≥0) :=
        fellerShiftedHittingTimeSup_eq_of_no_intermediate_hit hq'_lt (hshiftω q') htX hno_between
      obtain ⟨n, hn⟩ := exists_ballRadius_lt hδpos
      have hTq_ne : fellerShiftedHittingTimeSup B (q' : ℝ≥0) ω ≠ ⊤ := by
        rw [hTq_eq]
        exact WithTop.coe_ne_top
      obtain ⟨s, hts, hst, hsX⟩ := hretω q' n hTq_ne
      have hTq0 : (fellerShiftedHittingTimeSup B (q' : ℝ≥0) ω).untopD 0 = t := by
        rw [hTq_eq]
        exact WithTop.untopD_coe 0 t
      rw [hTq0] at hts hst
      have hs_mem : s ∈ U ∩ {t : ℝ≥0 | X t ω = ta} := by
        refine ⟨?_, hsX⟩
        apply hballU
        rw [Metric.mem_ball, NNReal.dist_eq]
        have htsR : (t : ℝ) < (s : ℝ) := by exact_mod_cast hts
        have hstR : (s : ℝ) < (t : ℝ) + (ballRadius n : ℝ) := by exact_mod_cast hst
        rw [abs_of_pos (by linarith)]
        linarith
      have h_eq_t := hnoExist s hs_mem
      exact (ne_of_gt hts) h_eq_t
  · -- preperfectness implies regularity
    intro hpre
    filter_upwards [hpre, hX0_ae] with ω hpreω hX0ω
    exact hittingPos_eq_zero_of_preperfect hX0ω hpreω

end Main

end Kallenberg.Internal.LocalTime
