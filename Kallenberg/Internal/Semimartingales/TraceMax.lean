/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics

/-! # Auxiliary results: Weak maximal bound by a common square compensation

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialMaxima`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.TraceMax

/-- The total supremum exceeds a finite level `a` iff the norm exceeds `a` at some time. -/
private lemma lt_totalSup_iff {Ω F : Type*} [NormedAddCommGroup F] (Z : ℝ≥0 → Ω → F) (ω : Ω) (a : ℝ≥0) :
    a < totalSup Z ω ↔ ∃ t : ℝ≥0, a < ‖Z t ω‖₊ := by
  unfold totalSup
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have hle : (⨆ t, ‖Z t ω‖ₑ) ≤ (a : ℝ≥0∞) := iSup_le fun t ↦ ?_
    · exact not_lt.2 hle h
    · rw [enorm_eq_nnnorm]
      exact ENNReal.coe_le_coe.2 (h' t)
  · rintro ⟨t, ht⟩
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ht) (le_iSup (fun t ↦ ‖Z t ω‖ₑ) t)

section HittingPosNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- For a càdlàg path, the first strictly positive time where its norm exceeds `a` is finite iff the
norm exceeds `a` at some time. -/
private lemma hittingPos_norm_lt_top_iff {x : ℝ≥0 → E} (hx : IsCadlag x) {a : ℝ≥0} :
    hittingPos (fun t (_ : Unit) ↦ ‖x t‖₊) (Set.Ioi a) () < ⊤ ↔ ∃ t : ℝ≥0, a < ‖x t‖₊ := by
  constructor
  · intro h
    obtain ⟨y, hy, -⟩ := sInf_lt_iff.1 h
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨t, ht.2⟩
  · rintro ⟨t, ht⟩
    by_cases ht0 : t = 0
    · subst t
      have hcont : ContinuousWithinAt (fun s : ℝ≥0 ↦ ‖x s‖₊) (Set.Ioi 0) 0 :=
        (hx.isRightContinuous.continuous_comp continuous_nnnorm) 0
      have hev : ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, a < ‖x s‖₊ :=
        hcont.eventually (lt_mem_nhds ht)
      obtain ⟨u, hu0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
      have hs : 0 < u / 2 := half_pos hu0
      have hsn : a < ‖x (u / 2)‖₊ := hsub ⟨hs, half_lt_self hu0⟩
      refine lt_of_le_of_lt (sInf_le ⟨u / 2, ⟨hs, hsn⟩, rfl⟩) (WithTop.coe_lt_top _)
    · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
      exact lt_of_le_of_lt (sInf_le ⟨t, ⟨htpos, ht⟩, rfl⟩) (WithTop.coe_lt_top _)

/-- Before the first strictly positive time where a càdlàg path exceeds `a`, its norm is at most
`a`. -/
private lemma norm_le_of_lt_hittingPos {x : ℝ≥0 → E} (hx : IsCadlag x) {a : ℝ≥0} {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < hittingPos (fun s (_ : Unit) ↦ ‖x s‖₊) (Set.Ioi a) ()) :
    ‖x t‖₊ ≤ a := by
  by_contra hle
  have hlt : a < ‖x t‖₊ := lt_of_not_ge hle
  by_cases ht0 : t = 0
  · subst t
    have hτpos : (0 : WithTop ℝ≥0) < hittingPos (fun s (_ : Unit) ↦ ‖x s‖₊) (Set.Ioi a) () := ht
    obtain ⟨δ, hδpos, hδτ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧
        (δ : WithTop ℝ≥0) < hittingPos (fun s (_ : Unit) ↦ ‖x s‖₊) (Set.Ioi a) () := by
      by_cases htop : hittingPos (fun s (_ : Unit) ↦ ‖x s‖₊) (Set.Ioi a) () = ⊤
      · exact ⟨1, one_pos, by rw [htop]; exact WithTop.coe_lt_top _⟩
      · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 htop
        have hrpos : 0 < r := by
          rw [← hr] at hτpos
          exact WithTop.coe_lt_coe.1 (by simpa using hτpos)
        exact ⟨r / 2, half_pos hrpos, by rw [← hr, WithTop.coe_lt_coe]; exact half_lt_self hrpos⟩
    have hev : ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, ‖x s‖₊ ≤ a := by
      filter_upwards [Ioo_mem_nhdsGT hδpos] with s hs
      have hsτ : (s : WithTop ℝ≥0) < hittingPos (fun s (_ : Unit) ↦ ‖x s‖₊) (Set.Ioi a) () :=
        (WithTop.coe_lt_coe.2 hs.2).trans hδτ
      by_contra hsa
      have hsS : (s : WithTop ℝ≥0) ∈ (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) ''
          {t : ℝ≥0 | 0 < t ∧ a < ‖x t‖₊} :=
        ⟨s, ⟨hs.1, lt_of_not_ge hsa⟩, rfl⟩
      exact not_lt.2 (sInf_le hsS) hsτ
    have hrc : Tendsto (fun s : ℝ≥0 ↦ ‖x s‖₊) (𝓝[>] 0) (𝓝 (‖x 0‖₊)) :=
      (hx.isRightContinuous.continuous_comp continuous_nnnorm) 0
    exact not_lt.2 (le_of_tendsto hrc hev) hlt
  · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
    have hsS : (t : WithTop ℝ≥0) ∈ (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) ''
        {t : ℝ≥0 | 0 < t ∧ a < ‖x t‖₊} :=
      ⟨t, ⟨htpos, hlt⟩, rfl⟩
    exact not_lt.2 (sInf_le hsS) ht

/-- At the first strictly positive time where a càdlàg path exceeds `a`, its norm is at least `a`.
-/
private lemma le_norm_of_hittingPos_eq {x : ℝ≥0 → E} (hx : IsCadlag x) {a : ℝ≥0} {t : ℝ≥0}
    (ht : hittingPos (fun s (_ : Unit) ↦ ‖x s‖₊) (Set.Ioi a) () = (t : WithTop ℝ≥0)) :
    a ≤ ‖x t‖₊ := by
  by_contra hle
  have hlt : ‖x t‖₊ < a := lt_of_not_ge hle
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ ‖x s‖₊) (Set.Ioi t) t :=
    (hx.isRightContinuous.continuous_comp continuous_nnnorm) t
  have hev : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, ‖x s‖₊ < a :=
    hrc.eventually (Iio_mem_nhds hlt)
  obtain ⟨u, htu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hsu : hittingPos (fun s (_ : Unit) ↦ ‖x s‖₊) (Set.Ioi a) () < (u : WithTop ℝ≥0) := by
    rw [ht]
    exact WithTop.coe_lt_coe.2 htu
  obtain ⟨y, hyS, hyu⟩ := sInf_lt_iff.1 hsu
  obtain ⟨s, hsS, rfl⟩ := hyS
  have hsu' : s < u := WithTop.coe_lt_coe.1 hyu
  have ht_notS : ¬ (0 < t ∧ a < ‖x t‖₊) := fun h ↦ not_lt.2 h.2.le hlt
  have hst : s < t := by
    rcases lt_trichotomy s t with h | h | h
    · exact h
    · subst s
      exact absurd hsS ht_notS
    · exact absurd (hsub ⟨h, hsu'⟩) (not_lt.2 hsS.2.le)
  have hle' : hittingPos (fun s (_ : Unit) ↦ ‖x s‖₊) (Set.Ioi a) () ≤ (s : WithTop ℝ≥0) :=
    sInf_le ⟨s, hsS, rfl⟩
  rw [ht] at hle'
  exact not_lt.2 (WithTop.coe_le_coe.1 hle') hst

/-- At the first strictly positive time where a càdlàg path exceeds `a`, the norm of its left limit
is at most `a`. -/
private lemma leftLim_norm_le_of_hittingPos_eq {x : ℝ≥0 → E} (hx : IsCadlag x) {a : ℝ≥0} {t : ℝ≥0}
    (ht : hittingPos (fun s (_ : Unit) ↦ ‖x s‖₊) (Set.Ioi a) () = (t : WithTop ℝ≥0)) (htpos : 0 < t) :
    ‖Function.leftLim x t‖₊ ≤ a := by
  have hlim : Tendsto (fun s : ℝ≥0 ↦ ‖x s‖₊) (𝓝[<] t) (𝓝 (‖Function.leftLim x t‖₊)) :=
    (continuous_nnnorm.tendsto _).comp (hx.tendsto_nhdsLT_leftLim t)
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hst : (s : WithTop ℝ≥0) < hittingPos (fun s (_ : Unit) ↦ ‖x s‖₊) (Set.Ioi a) () := by
    rw [ht]
    exact WithTop.coe_lt_coe.2 hs
  exact norm_le_of_lt_hittingPos hx hst

end HittingPosNorm

/-- Stopping a càdlàg path at a fixed time, in an arbitrary topological space, preserves the càdlàg
property. -/
private lemma isCadlag_stoppedProcess_generic {Ω E : Type*} [TopologicalSpace E]
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hX : IsCadlag fun t ↦ X t ω) (τ : Ω → WithTop ℝ≥0) :
    IsCadlag fun t ↦ stoppedProcess X τ t ω := by
  constructor
  · exact Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess hX.isRightContinuous τ
  · intro t
    by_cases h : (t : WithTop ℝ≥0) ≤ τ ω
    · obtain ⟨l, hl⟩ := hX.tendsto_nhdsLT t
      refine ⟨l, ?_⟩
      refine hl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hst : (s : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe (a := t) (b := s)).2 hs.le |>.trans h
      have hval : stoppedProcess X τ s ω = X (min (s : WithTop ℝ≥0) (τ ω)).untopA ω := rfl
      rw [min_eq_left hst] at hval
      rw [WithTop.untopA_eq_untop (by exact WithTop.coe_ne_top)] at hval
      exact hval.symm
    · have hτlt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge h
      obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hτlt)
      have hct : c < t := by
        rw [← hc] at hτlt
        exact WithTop.coe_lt_coe.1 hτlt
      refine ⟨X c ω, ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hct] with s hs
      have hmin : min (s : WithTop ℝ≥0) (τ ω) = τ ω := by
        rw [← hc]
        exact min_eq_right (WithTop.coe_le_coe.2 hs.1.le)
      have hval : stoppedProcess X τ s ω = X c ω := by
        simp only [stoppedProcess]
        rw [hmin, ← hc]
        rfl
      exact hval.symm

/-- A path stopped at a fixed time has its first strict crossing no later than the stopping time. -/
private lemma hittingPos_stoppedPath_le {E : Type*} [NormedAddCommGroup E] (x : ℝ≥0 → E)
    (τ : WithTop ℝ≥0) {a : ℝ≥0}
    (hfin : hittingPos (fun (t : ℝ≥0) (_ : Unit) ↦ ‖x (min (t : WithTop ℝ≥0) τ).untopA‖₊) (Set.Ioi a) () < ⊤) :
    hittingPos (fun (t : ℝ≥0) (_ : Unit) ↦ ‖x (min (t : WithTop ℝ≥0) τ).untopA‖₊) (Set.Ioi a) () ≤ τ := by
  classical
  let S : Set ℝ≥0 := {t : ℝ≥0 | 0 < t ∧ a < ‖x (min (t : WithTop ℝ≥0) τ).untopA‖₊}
  have hσeq : hittingPos (fun (t : ℝ≥0) (_ : Unit) ↦ ‖x (min (t : WithTop ℝ≥0) τ).untopA‖₊) (Set.Ioi a) ()
      = sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' S) := rfl
  by_contra hle
  have hτlt : τ < sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' S) := by
    rw [← hσeq]; exact lt_of_not_ge hle
  obtain ⟨y, hyT, -⟩ := sInf_lt_iff.1 hfin
  obtain ⟨t0, ht0S, -⟩ := hyT
  have hSne : S.Nonempty := ⟨t0, ht0S⟩
  obtain ⟨s0, hs0S⟩ := hSne
  have hσs0 : sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' S) ≤ (s0 : WithTop ℝ≥0) :=
    sInf_le ⟨s0, hs0S, rfl⟩
  have hτs0 : τ < (s0 : WithTop ℝ≥0) := hτlt.trans_le hσs0
  have hmin0 : min (s0 : WithTop ℝ≥0) τ = τ := min_eq_right hτs0.le
  have hax : a < ‖x τ.untopA‖₊ := by
    have h := hs0S.2
    simp only [hmin0] at h
    exact h
  have hbound : ∀ v : ℝ≥0, τ < (v : WithTop ℝ≥0) →
      sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' S) ≤ (v : WithTop ℝ≥0) := by
    intro v hv
    have hvpos : 0 < v := by
      have h0 : (0 : WithTop ℝ≥0) ≤ τ := bot_le
      have : (0 : WithTop ℝ≥0) < (v : WithTop ℝ≥0) := lt_of_le_of_lt h0 hv
      exact WithTop.coe_lt_coe.1 this
    have hmin : min (v : WithTop ℝ≥0) τ = τ := min_eq_right hv.le
    have hvS : v ∈ S := by
      refine ⟨hvpos, ?_⟩
      simpa only [hmin] using hax
    exact sInf_le ⟨v, hvS, rfl⟩
  have hσfin : sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' S) < ⊤ := by
    rw [← hσeq]; exact hfin
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hσfin)
  by_cases hτtop : τ = ⊤
  · rw [hτtop] at hτlt
    exact absurd hτlt (not_lt.2 le_top)
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hτtop
    have hrs : r < s := by
      rw [← hr, ← hs] at hτlt
      exact WithTop.coe_lt_coe.1 hτlt
    let v : ℝ≥0 := (r + s) / 2
    have hrv : r < v := by
      dsimp [v]
      rw [lt_div_iff₀ (show (0 : ℝ≥0) < 2 by norm_num)]
      calc r * 2 = r + r := by ring
        _ < r + s := add_lt_add_right hrs r
    have hvs : v < s := by
      dsimp [v]
      rw [div_lt_iff₀ (show (0 : ℝ≥0) < 2 by norm_num)]
      calc r + s < s + s := add_lt_add_left hrs s
        _ = s * 2 := by ring
    have hτv : τ < (v : WithTop ℝ≥0) := by
      rw [← hr]; exact WithTop.coe_lt_coe.2 hrv
    have hb := hbound v hτv
    rw [← hs] at hb
    exact not_lt.2 (WithTop.coe_le_coe.1 hb) hvs

/-- Exit time from the ball of radius `a` for a càdlàg process: the first strictly positive
time where the norm exceeds `a`, with its finiteness and boundary properties. -/
theorem exit {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hf : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → E} (hz : Adapted 𝓕 Z)
    (hc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω) (a : ℝ≥0) :
    ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ ∧ ∀ᵐ ω ∂P,
      (τ ω < ⊤ ↔ a < totalSup Z ω) ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ‖Z t ω‖₊ ≤ a) ∧
      ∀ t : ℝ≥0, τ ω = t → a ≤ ‖Z t ω‖₊ ∧
        (0 < t → ‖Function.leftLim (fun s ↦ Z s ω) t‖₊ ≤ a) := by
  have hZstrong : StronglyAdapted 𝓕 Z := hz.stronglyAdapted
  obtain ⟨Z', hZ'strong, hZ'cad, hZZ'⟩ :=
    Kallenberg.Internal.StochasticCalculus.exists_indistinguishable_of_ae hf hZstrong
      (p := fun x : ℝ≥0 → E ↦ IsCadlag x) IsCadlag.const hc
  let τ : Ω → WithTop ℝ≥0 := hittingPos (fun t ω ↦ ‖Z' t ω‖₊) (Set.Ioi a)
  have hτ : IsStoppingTime 𝓕 τ := by
    refine Kallenberg.isStoppingTime_hittingPos_Ioi ?_ ?_ a
    · exact fun t ↦ continuous_nnnorm.measurable.comp (hZ'strong t).measurable
    · exact fun ω ↦ (hZ'cad ω).isRightContinuous.continuous_comp continuous_nnnorm
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [hZZ'] with ω hω
  have hpath : hittingPos (fun t (_ : Unit) ↦ ‖Z' t ω‖₊) (Set.Ioi a) () = τ ω := rfl
  have htot : totalSup Z ω = totalSup Z' ω := by
    unfold totalSup
    refine iSup_congr fun t ↦ ?_
    rw [hω t]
  refine ⟨?_, ?_, ?_⟩
  · rw [htot, lt_totalSup_iff Z' ω a]
    have h1 := hittingPos_norm_lt_top_iff (x := fun t ↦ Z' t ω) (hZ'cad ω) (a := a)
    rw [hpath] at h1
    rw [h1]
  · intro t ht
    have ht' : (t : WithTop ℝ≥0) < hittingPos (fun s (_ : Unit) ↦ ‖Z' s ω‖₊) (Set.Ioi a) () := by
      rw [hpath]; exact ht
    have hle := norm_le_of_lt_hittingPos (x := fun s ↦ Z' s ω) (hZ'cad ω) ht'
    simpa only [hω t] using hle
  · intro t ht
    have ht' : hittingPos (fun s (_ : Unit) ↦ ‖Z' s ω‖₊) (Set.Ioi a) () = (t : WithTop ℝ≥0) := by
      rw [hpath]; exact ht
    have hle := le_norm_of_hittingPos_eq (x := fun s ↦ Z' s ω) (hZ'cad ω) ht'
    refine ⟨by simpa only [hω t] using hle, fun htpos ↦ ?_⟩
    have hll := leftLim_norm_le_of_hittingPos_eq (x := fun s ↦ Z' s ω) (hZ'cad ω) ht' htpos
    have hfun : (fun s ↦ Z s ω) = fun s ↦ Z' s ω := funext hω
    rw [hfun]
    exact hll

/-- The difference of `p`-th powers of the norms of two paths is càdlàg if both paths are. -/
private lemma isCadlag_norm_pow_sub {Ω E : Type*} [NormedAddCommGroup E]
    {U V : ℝ≥0 → Ω → E} {ω : Ω}
    (hU : IsCadlag fun t ↦ U t ω) (hV : IsCadlag fun t ↦ V t ω) (p : ℕ) :
    IsCadlag fun t ↦ ‖U t ω‖ ^ p - ‖V t ω‖ ^ p :=
  ((hU.continuous_comp continuous_norm).continuous_comp (continuous_pow p)).fun_sub
    ((hV.continuous_comp continuous_norm).continuous_comp (continuous_pow p))

/-- If a real process agrees with the norm of a normed process, then after stopping at the same
time, `toNNReal` gives the `NNReal`-norm of the stopped process. -/
private lemma toNNReal_stoppedProcess_eq {Ω E : Type*} [NormedAddCommGroup E]
    {W : ℝ≥0 → Ω → ℝ} {U : ℝ≥0 → Ω → E} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : ∀ t, W t ω = ‖U t ω‖) (t : ℝ≥0) :
    (stoppedProcess W τ t ω).toNNReal = ‖stoppedProcess U τ t ω‖₊ := by
  simp only [stoppedProcess]
  rw [h]
  exact norm_toNNReal

/-- Weak maximal bound by a common `p`-th power compensation: if `‖U‖^p - ‖V‖^p` is a local
martingale and `V` stopped at `τ` is bounded by `b`, then `x^p P {(U^τ)^* > x} ≤ b^p`. -/
theorem maximal {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hf : 𝓕.IsCompleteFor P) {U V : ℝ≥0 → Ω → E} (hu : Adapted 𝓕 U) (hv : Adapted 𝓕 V)
    (hp : ∀ᵐ ω ∂P, U 0 ω = 0 ∧ V 0 ω = 0 ∧ IsCadlag (fun t ↦ U t ω) ∧ IsCadlag (fun t ↦ V t ω))
    {p : ℕ} (hpos : 0 < p)
    (hm : IsLocalMartingale 𝓕 P (fun t ω ↦ ‖U t ω‖ ^ p - ‖V t ω‖ ^ p))
    {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime 𝓕 τ) {b x : ℝ≥0} (hx : 0 < x)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖stoppedProcess V τ t ω‖₊ ≤ b) :
    (x : ℝ≥0∞) ^ p * P {ω | x < totalSup (stoppedProcess U τ) ω} ≤ (b : ℝ≥0∞) ^ p := by
  classical
  by_cases hbx : b < x
  swap
  · have hxb : (x : ℝ≥0∞) ≤ (b : ℝ≥0∞) := by
      exact_mod_cast le_of_not_gt hbx
    have hPle : P {ω | x < totalSup (stoppedProcess U τ) ω} ≤ 1 := by
      calc P {ω | x < totalSup (stoppedProcess U τ) ω} ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    calc (x : ℝ≥0∞) ^ p * P {ω | x < totalSup (stoppedProcess U τ) ω}
        ≤ (x : ℝ≥0∞) ^ p * 1 := by gcongr
      _ = (x : ℝ≥0∞) ^ p := mul_one _
      _ ≤ (b : ℝ≥0∞) ^ p := by gcongr
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ ‖U t ω‖ ^ p - ‖V t ω‖ ^ p
  have hmZ : IsLocalMartingale 𝓕 P Z := hm
  have hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω := by
    filter_upwards [hp] with ω hω
    exact (isCadlag_norm_pow_sub hω.2.2.1 hω.2.2.2 p).isRightContinuous
  let W0 : ℝ≥0 → Ω → ℝ := fun t ω ↦ ‖U t ω‖
  have hW0ad : Adapted 𝓕 W0 := fun t ↦ continuous_norm.measurable.comp (hu t)
  have hW0rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ W0 t ω := by
    filter_upwards [hp] with ω hω
    exact hω.2.2.1.isRightContinuous.continuous_comp continuous_norm
  obtain ⟨⟨W1, hW1ad, hW1rc, hWW1⟩, -⟩ :=
    Kallenberg.Internal.Compensator.exists_isRightContinuous_indistinguishable hf hW0ad hW0rc
  have hW1strong : StronglyAdapted 𝓕 W1 := hW1ad.stronglyAdapted
  have hW1stop : StronglyAdapted 𝓕 (stoppedProcess W1 τ) :=
    Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc hf hW1strong
      (Filter.Eventually.of_forall hW1rc) ht
  let W2 : ℝ≥0 → Ω → ℝ≥0 := fun t ω ↦ (stoppedProcess W1 τ t ω).toNNReal
  have hW2ad : Adapted 𝓕 W2 := fun t ↦
    continuous_real_toNNReal.measurable.comp (hW1stop.adapted t)
  have hW2rc : ∀ ω, IsRightContinuous fun t ↦ W2 t ω := fun ω ↦
    (Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess (hW1rc ω) τ).continuous_comp
      continuous_real_toNNReal
  let σ : Ω → WithTop ℝ≥0 := hittingPos W2 (Set.Ioi x)
  have hσ : IsStoppingTime 𝓕 σ := Kallenberg.isStoppingTime_hittingPos_Ioi hW2ad hW2rc x
  let V0 : ℝ≥0 → Ω → ℝ := fun t ω ↦ ‖V t ω‖
  have hV0ad : Adapted 𝓕 V0 := fun t ↦ continuous_norm.measurable.comp (hv t)
  have hV0rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ V0 t ω := by
    filter_upwards [hp] with ω hω
    exact hω.2.2.2.isRightContinuous.continuous_comp continuous_norm
  obtain ⟨⟨V1, hV1ad, hV1rc, hVV1⟩, -⟩ :=
    Kallenberg.Internal.Compensator.exists_isRightContinuous_indistinguishable hf hV0ad hV0rc
  have hV1strong : StronglyAdapted 𝓕 V1 := hV1ad.stronglyAdapted
  obtain ⟨ρ, hρ, hmart⟩ := hmZ.exists_localizing
  let α : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦
    min (min (τ ω) (σ ω)) (min (ρ n ω) ((n : ℝ≥0) : WithTop ℝ≥0))
  have hα_stop : ∀ n, IsStoppingTime 𝓕 (α n) := fun n ↦
    (ht.min hσ).min ((hρ.isStoppingTime n).min (isStoppingTime_const 𝓕 (n : ℝ≥0)))
  have hα_le_ρ : ∀ n, α n ≤ ρ n := fun n ω ↦
    (min_le_right _ _).trans (min_le_left _ _)
  have hα_le_n : ∀ n, α n ≤ fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0) := fun n ω ↦
    (min_le_right _ _).trans (min_le_right _ _)
  have hα_le_τ : ∀ n, α n ≤ τ := fun n ω ↦
    (min_le_left _ _).trans (min_le_left _ _)
  have hα_le_σ : ∀ n, α n ≤ σ := fun n ω ↦
    (min_le_left _ _).trans (min_le_right _ _)
  have hmart_α : ∀ n, Martingale (fun t ω ↦ stoppedProcess Z (α n) t ω - Z 0 ω) 𝓕 P := fun n ↦
    Kallenberg.Internal.StochasticCalculus.martingale_stoppedProcess_sub_initial_of_le hf hZrc (hmart n)
      (hα_stop n) (hα_le_ρ n)
  let G : Set Ω := {ω | (U 0 ω = 0 ∧ V 0 ω = 0 ∧ IsCadlag (fun t ↦ U t ω) ∧ IsCadlag (fun t ↦ V t ω)) ∧
    (∀ t, W0 t ω = W1 t ω) ∧ (∀ t, V0 t ω = V1 t ω) ∧
    Monotone (fun n ↦ ρ n ω) ∧ Tendsto (fun n ↦ ρ n ω) atTop (𝓝 ⊤)}
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hp, hWW1, hVV1, hρ.mono, hρ.tendsto_top] with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hGcompl : P Gᶜ = 0 := ae_iff.1 hGae
  have hGmeas : MeasurableSet G := by
    have hGc : MeasurableSet[𝓕 0] Gᶜ := hf.measurableSet_of_null 0 Gᶜ hGcompl
    have hGc' : MeasurableSet Gᶜ := (𝓕.le 0) Gᶜ hGc
    simpa using hGc'.compl
  let E : ℕ → Set Ω := fun n ↦ {ω | σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) ∧ σ ω ≤ ρ n ω}
  let F : ℕ → Set Ω := fun n ↦ E n ∩ G
  have hEmeas : ∀ n, MeasurableSet (E n) := fun n ↦ by
    have h1 : MeasurableSet {ω | σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} :=
      (𝓕.le (n : ℝ≥0)) _ (hσ.measurableSet_le (n : ℝ≥0))
    have h2 : MeasurableSet {ω | σ ω ≤ ρ n ω} :=
      (hρ.isStoppingTime n).measurableSpace_le _
        (IsStoppingTime.measurableSet_stopping_time_le hσ (hρ.isStoppingTime n))
    exact h1.inter h2
  have hFmeas : ∀ n, MeasurableSet (F n) := fun n ↦ (hEmeas n).inter hGmeas
  have hpern : ∀ n, (x : ℝ≥0∞) ^ p * P (E n) ≤ (b : ℝ≥0∞) ^ p := by
    intro n
    let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess Z (α n) t ω - Z 0 ω
    have hMmart : Martingale M 𝓕 P := hmart_α n
    have hM0 : ∀ ω, M 0 ω = 0 := fun ω ↦ by
      simp [M, Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time]
    have hMint0 : ∫ ω, M (n : ℝ≥0) ω ∂P = 0 := by
      have h := hMmart.setIntegral_eq (i := 0) (j := (n : ℝ≥0)) (by positivity)
        (s := Set.univ) MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at h
      rw [← h]
      simp [hM0]
    let gU : Ω → ℝ := fun ω ↦ ‖stoppedProcess U (α n) (n : ℝ≥0) ω‖ ^ p
    let gV : Ω → ℝ := fun ω ↦ ‖stoppedProcess V (α n) (n : ℝ≥0) ω‖ ^ p
    have hW1stop_α : StronglyAdapted 𝓕 (stoppedProcess W1 (α n)) :=
      Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc hf hW1strong
        (Filter.Eventually.of_forall hW1rc) (hα_stop n)
    have hV1stop_α : StronglyAdapted 𝓕 (stoppedProcess V1 (α n)) :=
      Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc hf hV1strong
        (Filter.Eventually.of_forall hV1rc) (hα_stop n)
    have hgU_meas : AEStronglyMeasurable gU P := by
      let gU1 : Ω → ℝ := fun ω ↦ (stoppedProcess W1 (α n) (n : ℝ≥0) ω) ^ p
      have hgU1 : AEStronglyMeasurable gU1 P :=
        (((hW1stop_α (n : ℝ≥0)).pow p).mono (𝓕.le (n : ℝ≥0))).aestronglyMeasurable
      refine hgU1.congr ?_
      filter_upwards [hWW1] with ω hω
      have hstop : stoppedProcess W1 (α n) (n : ℝ≥0) ω = ‖stoppedProcess U (α n) (n : ℝ≥0) ω‖ := by
        have h1 : stoppedProcess W1 (α n) (n : ℝ≥0) ω = stoppedProcess W0 (α n) (n : ℝ≥0) ω :=
          (hω ((min ((n : ℝ≥0) : WithTop ℝ≥0) (α n ω)).untopA)).symm
        rw [h1]
        rfl
      simp only [gU, gU1, hstop]
    have hgV_meas : AEStronglyMeasurable gV P := by
      let gV1 : Ω → ℝ := fun ω ↦ (stoppedProcess V1 (α n) (n : ℝ≥0) ω) ^ p
      have hgV1 : AEStronglyMeasurable gV1 P :=
        (((hV1stop_α (n : ℝ≥0)).pow p).mono (𝓕.le (n : ℝ≥0))).aestronglyMeasurable
      refine hgV1.congr ?_
      filter_upwards [hVV1] with ω hω
      have hstop : stoppedProcess V1 (α n) (n : ℝ≥0) ω = ‖stoppedProcess V (α n) (n : ℝ≥0) ω‖ := by
        have h1 : stoppedProcess V1 (α n) (n : ℝ≥0) ω = stoppedProcess V0 (α n) (n : ℝ≥0) ω :=
          (hω ((min ((n : ℝ≥0) : WithTop ℝ≥0) (α n ω)).untopA)).symm
        rw [h1]
        rfl
      simp only [gV, gV1, hstop]
    have hgV_bound : ∀ᵐ ω ∂P, gV ω ≤ (b : ℝ) ^ p := by
      filter_upwards [hb] with ω hω
      have hbound : ‖stoppedProcess V (α n) (n : ℝ≥0) ω‖ ≤ (b : ℝ) := by
        have h1 : stoppedProcess V (α n) = stoppedProcess (stoppedProcess V τ) (α n) := by
          rw [stoppedProcess_stoppedProcess, inf_eq_left.2 (hα_le_τ n)]
        have h2 : stoppedProcess V (α n) (n : ℝ≥0) ω =
            stoppedProcess V τ ((min ((n : ℝ≥0) : WithTop ℝ≥0) (α n ω)).untopA) ω := by
          rw [h1]
          rfl
        rw [h2]
        exact_mod_cast hω _
      exact pow_le_pow_left₀ (norm_nonneg _) hbound p
    have hgV_int : Integrable gV P := by
      refine Integrable.of_bound hgV_meas ((b : ℝ) ^ p) ?_
      filter_upwards [hgV_bound] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) p)]
      exact hω
    have hUV_M : (fun ω ↦ gU ω - gV ω) =ᵐ[P] M (n : ℝ≥0) := by
      filter_upwards [hp] with ω hω
      have hαn : α n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := hα_le_n n ω
      have hUstop := stoppedProcess_eq_of_ge (u := U) (τ := α n) (i := (n : ℝ≥0)) (ω := ω) hαn
      have hVstop := stoppedProcess_eq_of_ge (u := V) (τ := α n) (i := (n : ℝ≥0)) (ω := ω) hαn
      have hZstop := stoppedProcess_eq_of_ge (u := Z) (τ := α n) (i := (n : ℝ≥0)) (ω := ω) hαn
      have hZ0 : Z 0 ω = 0 := by
        have hp0 : p ≠ 0 := Nat.ne_of_gt hpos
        simp [Z, hω.1, hω.2.1, hp0]
      simp only [gU, gV, M, hUstop, hVstop, hZstop, Z, hZ0, sub_zero]
    have hMint : Integrable (M (n : ℝ≥0)) P := hMmart.integrable _
    have hgU_int : Integrable gU P := by
      have hdiff : Integrable (fun ω ↦ gU ω - gV ω) P := hMint.congr hUV_M.symm
      have hsum : Integrable (fun ω ↦ (gU ω - gV ω) + gV ω) P := hdiff.add hgV_int
      refine hsum.congr ?_
      filter_upwards with ω
      ring
    have hInt_eq : ∫ ω, gU ω ∂P = ∫ ω, gV ω ∂P := by
      have hzero : ∫ ω, (gU ω - gV ω) ∂P = 0 := by
        rw [integral_congr_ae hUV_M]
        exact hMint0
      rw [integral_sub hgU_int hgV_int] at hzero
      exact sub_eq_zero.1 hzero
    have hIntV_le : ∫ ω, gV ω ∂P ≤ (b : ℝ) ^ p := by
      have hconst_int : Integrable (fun _ : Ω ↦ (b : ℝ) ^ p) P := integrable_const _
      calc ∫ ω, gV ω ∂P ≤ ∫ _, (b : ℝ) ^ p ∂P := integral_mono_ae hgV_int hconst_int hgV_bound
        _ = (b : ℝ) ^ p := by simp [integral_const]
    have hpoint : ∀ᵐ ω ∂P, (x : ℝ≥0∞) ^ p * (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
        ENNReal.ofReal (gU ω) := by
      filter_upwards [hGae] with ω hωG
      by_cases hωE : ω ∈ E n
      · rw [Set.indicator_of_mem hωE, mul_one]
        have hW2eq : ∀ t : ℝ≥0, W2 t ω = ‖stoppedProcess U τ t ω‖₊ := by
          intro t
          have h1 : stoppedProcess W1 τ t ω = stoppedProcess W0 τ t ω := by
            simp only [stoppedProcess]
            rw [← hωG.2.1]
          simp only [W2, h1]
          exact toNNReal_stoppedProcess_eq (W := W0) (U := U) (τ := τ) (ω := ω) (fun s ↦ rfl) t
        have hσeq_path : σ ω = hittingPos (fun t (_ : Unit) ↦ ‖stoppedProcess U τ t ω‖₊) (Set.Ioi x) () := by
          have hset : {t : ℝ≥0 | 0 < t ∧ W2 t ω ∈ Set.Ioi x} =
              {t : ℝ≥0 | 0 < t ∧ ‖stoppedProcess U τ t ω‖₊ ∈ Set.Ioi x} := by
            ext t
            simp only [Set.mem_ofPred_eq]
            rw [hW2eq t]
          simp only [σ, hittingPos]
          rw [hset]
        have hσfin : σ ω < ⊤ := lt_of_le_of_lt hωE.1 (WithTop.coe_lt_top _)
        have hσfin' : hittingPos (fun (t : ℝ≥0) (_ : Unit) ↦ ‖stoppedProcess U τ t ω‖₊) (Set.Ioi x) () < ⊤ := by
          rwa [← hσeq_path]
        have hστ : σ ω ≤ τ ω := by
          rw [hσeq_path]
          exact hittingPos_stoppedPath_le (fun t ↦ U t ω) (τ ω) (by simpa only [stoppedProcess] using hσfin')
        obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hσfin)
        have hσpath_eq : hittingPos (fun t (_ : Unit) ↦ ‖stoppedProcess U τ t ω‖₊) (Set.Ioi x) () = (s : WithTop ℝ≥0) := by
          rw [← hσeq_path]; exact hs.symm
        have hUcad : IsCadlag (fun t : ℝ≥0 ↦ stoppedProcess U τ t ω) :=
          isCadlag_stoppedProcess_generic hωG.1.2.2.1 τ
        have hle_sigma : x ≤ ‖stoppedProcess U τ s ω‖₊ := by
          have hle := le_norm_of_hittingPos_eq (x := fun t ↦ stoppedProcess U τ t ω) hUcad hσpath_eq
          simpa using hle
        have hα_eq_sigma : α n ω = σ ω := by
          have hmin1 : min (τ ω) (σ ω) = σ ω := min_eq_right hστ
          have hmin2 : σ ω ≤ min (ρ n ω) ((n : ℝ≥0) : WithTop ℝ≥0) :=
            le_min hωE.2 hωE.1
          simp only [α, hmin1]
          exact min_eq_left hmin2
        have hUα_eq : stoppedProcess U (α n) (n : ℝ≥0) ω = stoppedProcess U τ s ω := by
          have hαn : α n ω = (s : WithTop ℝ≥0) := by rw [hα_eq_sigma, ← hs]
          have hminα : min ((n : ℝ≥0) : WithTop ℝ≥0) (α n ω) = (s : WithTop ℝ≥0) := by
            rw [hαn]
            exact min_eq_right (by rw [hs]; exact hωE.1)
          have hminτ : min (s : WithTop ℝ≥0) (τ ω) = (s : WithTop ℝ≥0) := by
            rw [hs]
            exact min_eq_left hστ
          simp only [stoppedProcess, hminα, hminτ]
        have hxle : x ≤ ‖stoppedProcess U (α n) (n : ℝ≥0) ω‖₊ := by
          rwa [hUα_eq]
        have hxleR : (x : ℝ) ≤ ‖stoppedProcess U (α n) (n : ℝ≥0) ω‖ := by
          exact_mod_cast hxle
        have hpow_le : (x : ℝ) ^ p ≤ ‖stoppedProcess U (α n) (n : ℝ≥0) ω‖ ^ p :=
          pow_le_pow_left₀ (by positivity) hxleR p
        have hxpow : (x : ℝ≥0∞) ^ p = ENNReal.ofReal ((x : ℝ) ^ p) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_pow (show 0 ≤ (x : ℝ) by positivity) p).symm
        rw [hxpow]
        exact ENNReal.ofReal_le_ofReal hpow_le
      · rw [Set.indicator_of_notMem hωE, mul_zero]
        exact bot_le
    have hlintegral_le : (x : ℝ≥0∞) ^ p * P (E n) ≤ ∫⁻ ω, ENNReal.ofReal (gU ω) ∂P := by
      calc (x : ℝ≥0∞) ^ p * P (E n)
          = ∫⁻ ω, (x : ℝ≥0∞) ^ p * (E n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
              rw [lintegral_const_mul _ ((measurable_const : Measurable fun _ : Ω ↦ (1 : ℝ≥0∞)).indicator (hEmeas n))]
              rw [lintegral_indicator_const (hEmeas n) (1 : ℝ≥0∞), one_mul]
        _ ≤ ∫⁻ ω, ENNReal.ofReal (gU ω) ∂P := lintegral_mono_ae hpoint
    have hofReal_eq : ∫⁻ ω, ENNReal.ofReal (gU ω) ∂P = ENNReal.ofReal (∫ ω, gU ω ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hgU_int
        (Filter.Eventually.of_forall fun ω ↦ pow_nonneg (norm_nonneg _) p)).symm
    calc (x : ℝ≥0∞) ^ p * P (E n)
        ≤ ∫⁻ ω, ENNReal.ofReal (gU ω) ∂P := hlintegral_le
      _ = ENNReal.ofReal (∫ ω, gU ω ∂P) := hofReal_eq
      _ = ENNReal.ofReal (∫ ω, gV ω ∂P) := by rw [hInt_eq]
      _ ≤ ENNReal.ofReal ((b : ℝ) ^ p) := ENNReal.ofReal_le_ofReal hIntV_le
      _ = (b : ℝ≥0∞) ^ p := by
          rw [ENNReal.ofReal_pow (show 0 ≤ (b : ℝ) by positivity),
            ENNReal.ofReal_coe_nnreal]
  have hFmono : Monotone F := by
    intro m n hmn ω hω
    rcases hω with ⟨⟨hσm, hσρm⟩, hωG⟩
    refine ⟨⟨?_, ?_⟩, hωG⟩
    · refine hσm.trans ?_
      exact WithTop.coe_le_coe.2 (by exact_mod_cast hmn)
    · exact hσρm.trans (hωG.2.2.2.1 hmn)
  have hFbound : ∀ n, (x : ℝ≥0∞) ^ p * P (F n) ≤ (b : ℝ≥0∞) ^ p := fun n ↦ by
    calc (x : ℝ≥0∞) ^ p * P (F n) ≤ (x : ℝ≥0∞) ^ p * P (E n) := by
          gcongr
          exact fun ω hω ↦ hω.1
      _ ≤ (b : ℝ≥0∞) ^ p := hpern n
  have hFunion : (⋃ n, F n) = {ω | σ ω < ⊤} ∩ G := by
    ext ω
    constructor
    · intro hω
      rw [Set.mem_iUnion] at hω
      obtain ⟨n, hωn⟩ := hω
      exact ⟨lt_of_le_of_lt hωn.1.1 (WithTop.coe_lt_top _), hωn.2⟩
    · rintro ⟨hσfin, hωG⟩
      have hσfin' : σ ω < ⊤ := hσfin
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hσfin')
      obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1
        (hωG.2.2.2.2.eventually (Ioi_mem_nhds hσfin'))
      obtain ⟨N2, hN2⟩ := exists_nat_ge (s : ℝ)
      have hN2' : s ≤ (N2 : ℝ≥0) := by exact_mod_cast hN2
      let n := max N1 N2
      refine Set.mem_iUnion.2 ⟨n, ⟨⟨?_, ?_⟩, hωG⟩⟩
      · have hle : (N2 : ℝ≥0) ≤ (n : ℝ≥0) := by
          dsimp [n]
          exact Nat.cast_le.mpr (le_max_right N1 N2)
        rw [← hs]
        exact (WithTop.coe_le_coe (a := (n : ℝ≥0)) (b := s)).2 (hN2'.trans hle)
      · exact (hN1 n (le_max_left _ _)).le
  have hmeasure_F_iUnion : P {ω | σ ω < ⊤} = P (⋃ n, F n) := by
    have hae : ({ω | σ ω < ⊤} : Set Ω) =ᵐ[P] (⋃ n, F n) := by
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · refine measure_mono_null ?_ hGcompl
        intro ω hω hωG
        have hmem : ω ∈ (⋃ n, F n) := by
          rw [hFunion]
          exact ⟨hω.1, hωG⟩
        exact hω.2 hmem
      · have hempty : ((⋃ n, F n) : Set Ω) \ {ω | σ ω < ⊤} = ∅ := by
          apply Set.eq_empty_of_subset_empty
          intro ω hω
          have hmem : ω ∈ {ω | σ ω < ⊤} ∩ G := by
            rw [← hFunion]
            exact hω.1
          exact hω.2 hmem.1
        rw [hempty, measure_empty]
    exact measure_congr hae
  have hF_iUnion_le : (x : ℝ≥0∞) ^ p * P {ω | σ ω < ⊤} ≤ (b : ℝ≥0∞) ^ p := by
    rw [hmeasure_F_iUnion, hFmono.measure_iUnion, ENNReal.mul_iSup]
    exact iSup_le hFbound
  have hG_equiv : ∀ ω ∈ G, (x < totalSup (stoppedProcess U τ) ω ↔ σ ω < ⊤) := by
    intro ω hωG
    have hW2eq : ∀ t : ℝ≥0, W2 t ω = ‖stoppedProcess U τ t ω‖₊ := by
      intro t
      have h1 : stoppedProcess W1 τ t ω = stoppedProcess W0 τ t ω := by
        simp only [stoppedProcess]
        rw [← hωG.2.1]
      simp only [W2, h1]
      exact toNNReal_stoppedProcess_eq (W := W0) (U := U) (τ := τ) (ω := ω) (fun s ↦ rfl) t
    constructor
    · intro htot
      obtain ⟨t, ht⟩ := (lt_totalSup_iff (stoppedProcess U τ) ω x).1 htot
      by_cases ht0 : t = 0
      · subst t
        have hU0 : stoppedProcess U τ 0 ω = 0 := by
          rw [Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time, hωG.1.1]
        rw [hU0] at ht
        simp at ht
      · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
        have hmem : (t : WithTop ℝ≥0) ∈ (fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) ''
            {s : ℝ≥0 | 0 < s ∧ W2 s ω ∈ Set.Ioi x} := by
          refine ⟨t, ⟨htpos, ?_⟩, rfl⟩
          simpa [hW2eq t] using ht
        have hσle : σ ω ≤ (t : WithTop ℝ≥0) := sInf_le hmem
        exact lt_of_le_of_lt hσle (WithTop.coe_lt_top t)
    · intro hσfin
      obtain ⟨y, hy, -⟩ := sInf_lt_iff.1 hσfin
      obtain ⟨t, ht, rfl⟩ := hy
      have ht' : x < ‖stoppedProcess U τ t ω‖₊ := by
        simpa [hW2eq t] using ht.2
      exact (lt_totalSup_iff (stoppedProcess U τ) ω x).2 ⟨t, ht'⟩
  have hSet_ae : {ω | x < totalSup (stoppedProcess U τ) ω} =ᵐ[P] {ω | σ ω < ⊤} := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · refine measure_mono_null ?_ hGcompl
      intro ω hω hωG
      exact hω.2 ((hG_equiv ω hωG).1 hω.1)
    · refine measure_mono_null ?_ hGcompl
      intro ω hω hωG
      exact hω.2 ((hG_equiv ω hωG).2 hω.1)
  have hP_eq : P {ω | x < totalSup (stoppedProcess U τ) ω} = P {ω | σ ω < ⊤} := measure_congr hSet_ae
  rw [hP_eq]
  exact hF_iUnion_le

end Kallenberg.Internal.Semimartingales.TraceMax
