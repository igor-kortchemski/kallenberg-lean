/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.SkorohodSpace
import Kallenberg.Internal.FunctionalConvergence.CutSets
import Kallenberg.Internal.FunctionalConvergence.ModulusContinuityChecks
import Kallenberg.Internal.LevyProcesses.CadlagPaths

/-! # Auxiliary results: Ordinary modulus and both boundary jumps

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathCompactness`. -/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

namespace JumpBounds

/-- A bound for `edist (x r) (x y)` on `[r, c)` passes to the left limit at `c`. -/
private lemma leftLim_edist_le_of_le {S : Type*} [PseudoMetricSpace S] {x : ℝ≥0 → S}
    (hx : IsCadlag x) {r c : ℝ≥0} (hrc : r < c) {B : ℝ≥0∞}
    (h : ∀ y : ℝ≥0, r ≤ y → y < c → edist (x r) (x y) ≤ B) :
    edist (x r) (Function.leftLim x c) ≤ B := by
  have hcpos : 0 < c := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ r) hrc
  have hne : (𝓝[<] c).NeBot := Kallenberg.Internal.LevyProcesses.nhdsLT_neBot_of_pos hcpos
  have htend : Tendsto (fun y : ℝ≥0 => edist (x r) (x y)) (𝓝[<] c)
      (𝓝 (edist (x r) (Function.leftLim x c))) :=
    tendsto_const_nhds.edist (hx.tendsto_nhdsLT_leftLim c)
  have hev : ∀ᶠ y in 𝓝[<] c, edist (x r) (x y) ≤ B := by
    have hIci : Set.Ici r ∈ 𝓝[<] c :=
      nhdsWithin_le_nhds (mem_of_superset (isOpen_Ioi.mem_nhds hrc) Set.Ioi_subset_Ici_self)
    filter_upwards [hIci, self_mem_nhdsWithin] with y hy hy'
    exact h y hy hy'
  exact le_of_tendsto htend hev

/-- There is a strict bound `b` above `M` at which the quantity `2 * b + 2 * J` is still strictly
below `w`, when this holds at `M`. -/
private lemma exists_lt_two_mul_add {M J w : ℝ≥0∞} (h : 2 * M + 2 * J < w) :
    ∃ b : ℝ≥0∞, M < b ∧ 2 * b + 2 * J < w := by
  have hMtop : M ≠ ⊤ := by
    intro hM
    rw [hM] at h
    simp at h
  have hJtop : J ≠ ⊤ := by
    intro hJ
    rw [hJ] at h
    simp at h
  rcases eq_or_ne w ⊤ with hw | hw
  · refine ⟨M + 1, ?_, ?_⟩
    · exact ENNReal.lt_add_right hMtop one_ne_zero
    · rw [hw]
      have hM1 : M + 1 < ⊤ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hMtop, ENNReal.one_lt_top⟩
      have h2b : 2 * (M + 1) < ⊤ := ENNReal.mul_lt_top (by norm_num) hM1
      have h2J : 2 * J < ⊤ := ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.2 hJtop)
      exact ENNReal.add_lt_top.2 ⟨h2b, h2J⟩
  · have hwlt : w < ⊤ := lt_top_iff_ne_top.2 hw
    have hleft_lt : 2 * M + 2 * J < ⊤ := lt_of_lt_of_le h hwlt.le
    have h2M : 2 * M < ⊤ := (ENNReal.add_lt_top.mp hleft_lt).1
    have h2J : 2 * J < ⊤ := (ENNReal.add_lt_top.mp hleft_lt).2
    have h2Mne : 2 * M ≠ ⊤ := ne_of_lt h2M
    have h2Jne : 2 * J ≠ ⊤ := ne_of_lt h2J
    have hRlt : (2 * M + 2 * J).toReal < w.toReal :=
      (ENNReal.toReal_lt_toReal (ne_of_lt hleft_lt) hw).mpr h
    have hto : (2 * M + 2 * J).toReal = 2 * M.toReal + 2 * J.toReal := by
      rw [ENNReal.toReal_add h2Mne h2Jne, ENNReal.toReal_mul, ENNReal.toReal_mul]
      norm_num
    have hmj : 2 * M.toReal + 2 * J.toReal < w.toReal := by
      rwa [hto] at hRlt
    let bR : ℝ := M.toReal + (w.toReal - 2 * M.toReal - 2 * J.toReal) / 4
    have hbRpos : 0 < (w.toReal - 2 * M.toReal - 2 * J.toReal) / 4 := by linarith
    have hbRnonneg : 0 ≤ bR := by
      have h0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
      dsimp only [bR]
      linarith
    refine ⟨ENNReal.ofReal bR, ?_, ?_⟩
    · rw [ENNReal.lt_ofReal_iff_toReal_lt hMtop]
      dsimp only [bR]
      linarith
    · have hb_lt : ENNReal.ofReal bR < ⊤ := ENNReal.ofReal_lt_top
      have h2bneq : 2 * ENNReal.ofReal bR ≠ ⊤ :=
        ne_of_lt (ENNReal.mul_lt_top (by norm_num) hb_lt)
      have hsum_ne : 2 * ENNReal.ofReal bR + 2 * J ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨h2bneq, h2Jne⟩
      refine (ENNReal.toReal_lt_toReal hsum_ne hw).mp ?_
      rw [ENNReal.toReal_add h2bneq h2Jne, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hbRnonneg]
      dsimp only [bR]
      norm_num
      linarith

/-- Under cuts `C` with oscillation at most `a ≤ b`, two times in `[0, t]` at distance at most `h`
are at distance at most `2 * b + 2` times the largest jump up to `t`. -/
private lemma edist_le_of_cuts {S : Type*} [PseudoMetricSpace S] {x : ℝ≥0 → S}
    (hx : IsCadlag x) {t : ℝ≥0} {h : ℝ} {a b : ℝ≥0∞} {C : Finset ℝ≥0}
    (hc : CutSets.Fits t h C) (hq : CutSets.Quiet x t C a) (hab : a ≤ b)
    {r s : ℝ≥0} (hs : s ≤ t) (hrs : r < s) (hdist : dist r s ≤ h) :
    edist (x r) (x s) ≤
      2 * b + 2 * ⨆ u ∈ Set.Iic t, edist (Function.leftLim x u) (x u) := by
  set J : ℝ≥0∞ := ⨆ u ∈ Set.Iic t, edist (Function.leftLim x u) (x u) with hJ
  change edist (x r) (x s) ≤ 2 * b + 2 * J
  have hsub : (s : ℝ) - (r : ℝ) ≤ h := by
    have hdist_eq : dist r s = (s : ℝ) - (r : ℝ) := by
      change dist (r : ℝ) (s : ℝ) = (s : ℝ) - (r : ℝ)
      rw [Real.dist_eq, abs_of_nonpos]
      · ring
      · exact sub_nonpos.2 (by exact_mod_cast hrs.le)
    rwa [hdist_eq] at hdist
  have unique_cut : ∀ d₁ ∈ C, ∀ d₂ ∈ C, r < d₁ → d₁ ≤ s → r < d₂ → d₂ ≤ s → d₁ = d₂ := by
    intro d₁ hd₁ d₂ hd₂ h1 h2 h3 h4
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep := hc.2.2 d₁ hd₁ d₂ hd₂ hlt
      have hlt' : (d₂ : ℝ) - (d₁ : ℝ) < (s : ℝ) - (r : ℝ) := by
        have h2' : (d₂ : ℝ) ≤ (s : ℝ) := by exact_mod_cast h4
        have h1' : (r : ℝ) < (d₁ : ℝ) := by exact_mod_cast h1
        linarith
      linarith
    · have hsep := hc.2.2 d₂ hd₂ d₁ hd₁ hgt
      have hlt' : (d₁ : ℝ) - (d₂ : ℝ) < (s : ℝ) - (r : ℝ) := by
        have h2' : (d₁ : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2
        have h1' : (r : ℝ) < (d₂ : ℝ) := by exact_mod_cast h3
        linarith
      linarith
  by_cases hcut : ∃ c ∈ C, r < c ∧ c ≤ s
  · obtain ⟨c, hcC, hrc, hcs⟩ := hcut
    have hct : c ≤ t := le_trans hcs hs
    have hstep1 : edist (x r) (Function.leftLim x c) ≤ a := by
      apply leftLim_edist_le_of_le hx hrc
      intro y hry hyc
      have hyt : y < t := lt_of_lt_of_le hyc (le_trans hcs hs)
      have hrt : r < t := lt_of_lt_of_le hrc (le_trans hcs hs)
      have hcond : ∀ d ∈ C, d ≤ r ↔ d ≤ y := by
        intro d hd
        constructor
        · intro hdr; exact le_trans hdr hry
        · intro hdy
          by_contra hnd
          have hrd : r < d := lt_of_not_ge hnd
          have hdc : d < c := lt_of_le_of_lt hdy hyc
          have hds : d ≤ s := le_trans hdc.le hcs
          have hdc_eq : d = c := unique_cut d hd c hcC hrd hds hrc hcs
          exact lt_irrefl c (hdc_eq ▸ hdc)
      exact hq r y hrt hyt hcond
    have hjc : edist (Function.leftLim x c) (x c) ≤ J := by
      rw [hJ]
      exact le_iSup₂ (f := fun u _ => edist (Function.leftLim x u) (x u)) c hct
    have hstep2 : edist (x r) (x c) ≤ a + J :=
      calc edist (x r) (x c)
          ≤ edist (x r) (Function.leftLim x c) + edist (Function.leftLim x c) (x c) :=
            edist_triangle _ _ _
        _ ≤ a + J := add_le_add hstep1 hjc
    rcases lt_or_eq_of_le hs with hst | hseq
    · have hstep3 : edist (x c) (x s) ≤ a := by
        have hct' : c < t := lt_of_le_of_lt hcs hst
        have hcond : ∀ d ∈ C, d ≤ c ↔ d ≤ s := by
          intro d hd
          constructor
          · intro hdc; exact le_trans hdc hcs
          · intro hds
            by_contra hnc
            have hcd : c < d := lt_of_not_ge hnc
            have hrd : r < d := lt_trans hrc hcd
            have hcd_eq : d = c := unique_cut d hd c hcC hrd hds hrc hcs
            exact lt_irrefl c (hcd_eq ▸ hcd)
        exact hq c s hct' hst hcond
      have hcomb : edist (x r) (x s) ≤ (a + J) + a :=
        (edist_triangle _ _ _).trans (add_le_add hstep2 hstep3)
      have h1 : (a + J) + a = (a + a) + J := by ac_rfl
      refine hcomb.trans ?_
      rw [h1]
      calc (a + a) + J ≤ (b + b) + (J + J) :=
            add_le_add (add_le_add hab hab) le_self_add
        _ = 2 * b + 2 * J := by rw [two_mul, two_mul]
    · rcases eq_or_lt_of_le hct with hceq | hclt
      · have hcs_eq : c = s := by rw [hseq, hceq]
        rw [← hcs_eq]
        refine hstep2.trans ?_
        have hb2 : b ≤ 2 * b := by rw [two_mul]; exact le_self_add
        have hJ2 : J ≤ 2 * J := by rw [two_mul]; exact le_self_add
        exact add_le_add (hab.trans hb2) hJ2
      · have hstep3 : edist (x c) (Function.leftLim x t) ≤ a := by
          apply leftLim_edist_le_of_le hx hclt
          intro y hcy hyt
          have hcond : ∀ d ∈ C, d ≤ c ↔ d ≤ y := by
            intro d hd
            constructor
            · intro hdc; exact le_trans hdc hcy
            · intro hdy
              by_contra hnc
              have hcd : c < d := lt_of_not_ge hnc
              have hrd : r < d := lt_trans hrc hcd
              have hds : d ≤ s := by
                rw [hseq]
                exact le_of_lt (lt_of_le_of_lt hdy hyt)
              have hcd_eq : d = c := unique_cut d hd c hcC hrd hds hrc hcs
              exact lt_irrefl c (hcd_eq ▸ hcd)
          exact hq c y hclt hyt hcond
        have hjt : edist (Function.leftLim x t) (x t) ≤ J := by
          rw [hJ]
          exact le_iSup₂ (f := fun u _ => edist (Function.leftLim x u) (x u)) t le_rfl
        have hstep3' : edist (x c) (x t) ≤ a + J :=
          calc edist (x c) (x t)
              ≤ edist (x c) (Function.leftLim x t) + edist (Function.leftLim x t) (x t) :=
                edist_triangle _ _ _
            _ ≤ a + J := add_le_add hstep3 hjt
        have hcomb : edist (x r) (x t) ≤ (a + J) + (a + J) :=
          (edist_triangle _ _ _).trans (add_le_add hstep2 hstep3')
        rw [hseq]
        refine hcomb.trans ?_
        have h1 : (a + J) + (a + J) = (a + a) + (J + J) := by ac_rfl
        rw [h1]
        calc (a + a) + (J + J) ≤ (b + b) + (J + J) :=
              add_le_add (add_le_add hab hab) le_rfl
          _ = 2 * b + 2 * J := by rw [two_mul, two_mul]
  · have hnocut : ∀ d ∈ C, d ≤ s → d ≤ r := by
      intro d hd hds
      by_contra hnr
      exact hcut ⟨d, hd, lt_of_not_ge hnr, hds⟩
    rcases lt_or_eq_of_le hs with hst | hseq
    · have hcond : ∀ d ∈ C, d ≤ r ↔ d ≤ s := by
        intro d hd
        exact ⟨fun hdr => le_trans hdr hrs.le, fun hds => hnocut d hd hds⟩
      have hrt : r < t := lt_of_lt_of_le hrs hst.le
      have hle : edist (x r) (x s) ≤ a := hq r s hrt hst hcond
      refine hle.trans ?_
      have hb2 : b ≤ 2 * b := by rw [two_mul]; exact le_self_add
      calc a ≤ b := hab
        _ ≤ 2 * b := hb2
        _ ≤ 2 * b + 2 * J := le_self_add
    · have hrt : r < t := by rw [← hseq]; exact hrs
      have hstep : edist (x r) (Function.leftLim x t) ≤ a := by
        apply leftLim_edist_le_of_le hx hrt
        intro y hry hyt
        have hcond : ∀ d ∈ C, d ≤ r ↔ d ≤ y := by
          intro d hd
          constructor
          · intro hdr; exact le_trans hdr hry
          · intro hdy
            by_contra hnr
            have hrd : r < d := lt_of_not_ge hnr
            have hds : d ≤ s := by
              rw [hseq]
              exact le_of_lt (lt_of_le_of_lt hdy hyt)
            exact (not_lt_of_ge (hnocut d hd hds)) hrd
        exact hq r y hrt hyt hcond
      have hjt : edist (Function.leftLim x t) (x t) ≤ J := by
        rw [hJ]
        exact le_iSup₂ (f := fun u _ => edist (Function.leftLim x u) (x u)) t le_rfl
      have hstep' : edist (x r) (x t) ≤ a + J :=
        calc edist (x r) (x t)
            ≤ edist (x r) (Function.leftLim x t) + edist (Function.leftLim x t) (x t) :=
              edist_triangle _ _ _
          _ ≤ a + J := add_le_add hstep hjt
      rw [hseq]
      refine hstep'.trans ?_
      have hb2 : b ≤ 2 * b := by rw [two_mul]; exact le_self_add
      have hJ2 : J ≤ 2 * J := by rw [two_mul]; exact le_self_add
      exact add_le_add (hab.trans hb2) hJ2

/-- Under cuts `C` with oscillation at most `a ≤ b`, the modulus of continuity on `[0, t]` is at
most `2 * b + 2` times the largest jump up to `t`. -/
private lemma modulusOfContinuityOn_le_of_cuts {S : Type*} [PseudoMetricSpace S]
    {x : ℝ≥0 → S} (hx : IsCadlag x) {t : ℝ≥0} {h : ℝ} {a b : ℝ≥0∞} {C : Finset ℝ≥0}
    (hc : CutSets.Fits t h C) (hq : CutSets.Quiet x t C a) (hab : a ≤ b) :
    modulusOfContinuityOn (Set.Iic t) x h ≤
      2 * b + 2 * ⨆ s ∈ Set.Iic t, edist (Function.leftLim x s) (x s) := by
  unfold modulusOfContinuityOn
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun s => iSup_le fun hs =>
    iSup_le fun hdist => ?_
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · exact edist_le_of_cuts hx hc hq hab hs hrs hdist
  · simp
  · rw [edist_comm]
    exact edist_le_of_cuts hx hc hq hab hr hsr (by rwa [dist_comm] at hdist)

end JumpBounds

open JumpBounds

/-- In the setting of [kallenberg2021], Chapter 23, formula (12), let `x` be a càdlàg path in a
pseudometric space and let `J = sup_{s ≤ t} ρ (x (s-), x s)` be the supremum of its jump sizes up to
and including `t`. For `h > 0`, `w̃_t (x, h) ∨ J ≤ w_t (x, h) ≤ 2 w̃_t (x, h) + 2 J`, where `w_t` is
the ordinary modulus on `[0, t]`. For an example with a jump at `t` and
`2 w̃_t (x, h) + J < w_t (x, h)`, see `exists_two_mul_modifiedModulus_add_lt_modulusOfContinuityOn`.
-/
theorem modifiedModulus_sup_le_modulusOfContinuityOn_le {S : Type*} [PseudoMetricSpace S] (x : CadlagMap ℝ≥0 S) (t : ℝ≥0) {h : ℝ}
    (hh : 0 < h) :
    modifiedModulus x t h ⊔ ⨆ s ∈ Set.Iic t, edist (Function.leftLim x s) (x s) ≤ modulusOfContinuityOn (Set.Iic t) x h ∧
      modulusOfContinuityOn (Set.Iic t) x h ≤
        2 * modifiedModulus x t h + 2 * ⨆ s ∈ Set.Iic t, edist (Function.leftLim x s) (x s) := by
  let h' : ℝ≥0 := ⟨h, hh.le⟩
  have hh'pos : 0 < h' := hh
  have hh'real : (h' : ℝ) = h := rfl
  constructor
  · refine sup_le ?_ ?_
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | htpos
      · rw [← ht0, CutSets.modifiedModulus_zero]
        exact zero_le
      · let N : ℕ := Nat.floor ((t : ℝ) / h) + 1
        let C : Finset ℝ≥0 :=
          ((Finset.range N).filter (fun k : ℕ => (k : ℝ≥0) * h' < t)).image
            (fun k : ℕ => (k : ℝ≥0) * h')
        have hmem_k : ∀ k : ℕ, k < N → (k : ℝ≥0) * h' < t → ((k : ℝ≥0) * h') ∈ C := by
          intro k hkN hkt
          exact Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hkN, hkt⟩, rfl⟩
        have hfits : CutSets.Fits t h C := by
          refine ⟨?_, ?_, ?_⟩
          · have h0N : 0 < N := Nat.succ_pos _
            have h0t : ((0 : ℕ) : ℝ≥0) * h' < t := by simpa using htpos
            simpa using hmem_k 0 h0N h0t
          · intro c hc
            simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hc
            obtain ⟨k, ⟨_, hkt⟩, rfl⟩ := hc
            exact hkt
          · intro a ha b hb hab
            simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at ha hb
            obtain ⟨j, _, rfl⟩ := ha
            obtain ⟨l, _, rfl⟩ := hb
            have habR : (j : ℝ) * h < (l : ℝ) * h := by
              have h1 : ((j : ℝ≥0) * h' : ℝ) < ((l : ℝ≥0) * h' : ℝ) := by exact_mod_cast hab
              simpa [hh'real] using h1
            have hjl : j < l := by
              have : (j : ℝ) < (l : ℝ) := by nlinarith [habR, hh]
              exact_mod_cast this
            have hjl1 : (1 : ℝ) ≤ (l : ℝ) - (j : ℝ) := by
              have : (j : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hjl
              linarith
            have hdiff : h ≤ ((l : ℝ) - (j : ℝ)) * h := by nlinarith [hjl1, hh]
            calc h ≤ ((l : ℝ) - (j : ℝ)) * h := hdiff
              _ = ((l : ℝ≥0) * h' : ℝ) - ((j : ℝ≥0) * h' : ℝ) := by
                    simp only [NNReal.coe_natCast, hh'real]
                    ring
        have hquiet : CutSets.Quiet x t C (modulusOfContinuityOn (Set.Iic t) x h) := by
          suffices key : ∀ r s : ℝ≥0, r < t → s < t → r < s →
              (∀ c ∈ C, c ≤ r ↔ c ≤ s) →
              edist (x r) (x s) ≤ modulusOfContinuityOn (Set.Iic t) x h by
            intro r s hrt hst hcond
            rcases lt_trichotomy r s with hrs | rfl | hsr
            · exact key r s hrt hst hrs hcond
            · simp
            · rw [edist_comm]
              exact key s r hst hrt hsr (fun c hc => (hcond c hc).symm)
          intro r s hrt hst hrs hcond
          have hsub : (s : ℝ) - (r : ℝ) ≤ h := by
            by_contra hge
            have hgt : h < (s : ℝ) - (r : ℝ) := lt_of_not_ge hge
            let k : ℕ := Nat.floor ((r : ℝ) / h) + 1
            have hrk : (r : ℝ) < (k : ℝ) * h := by
              have h1 : (r : ℝ) / h < (k : ℝ) := by
                simpa [k] using Nat.lt_floor_add_one ((r : ℝ) / h)
              exact (div_lt_iff₀ hh).mp h1
            have hk_le : (k : ℝ) * h ≤ (r : ℝ) + h := by
              have h2 : ((Nat.floor ((r : ℝ) / h) : ℕ) : ℝ) ≤ (r : ℝ) / h :=
                Nat.floor_le (div_nonneg r.coe_nonneg hh.le)
              have h3 : ((Nat.floor ((r : ℝ) / h) : ℕ) : ℝ) * h ≤ (r : ℝ) := by
                rwa [le_div_iff₀ hh] at h2
              have hk_eq : (k : ℝ) = (Nat.floor ((r : ℝ) / h) : ℕ) + 1 := by
                simp [k]
              rw [hk_eq, add_mul, one_mul]
              linarith
            have hks : (k : ℝ) * h < (s : ℝ) := by linarith
            have hkt : (k : ℝ) * h < (t : ℝ) := lt_trans hks hst
            have hkN : k < N := by
              have hN : (t : ℝ) / h < (N : ℝ) := by
                simpa [N] using Nat.lt_floor_add_one ((t : ℝ) / h)
              have htN : (t : ℝ) < (N : ℝ) * h := (div_lt_iff₀ hh).mp hN
              have : (k : ℝ) < (N : ℝ) := by nlinarith [hkt, htN, hh]
              exact_mod_cast this
            have hmem : ((k : ℝ≥0) * h') ∈ C := by
              apply hmem_k k hkN
              have : ((k : ℝ≥0) * h' : ℝ) < (t : ℝ) := by
                simpa [hh'real] using hkt
              exact_mod_cast this
            have hrc : r < (k : ℝ≥0) * h' := by
              have : (r : ℝ) < ((k : ℝ≥0) * h' : ℝ) := by
                simpa [hh'real] using hrk
              exact_mod_cast this
            have hcs : (k : ℝ≥0) * h' < s := by
              have : ((k : ℝ≥0) * h' : ℝ) < (s : ℝ) := by
                simpa [hh'real] using hks
              exact_mod_cast this
            have hle_r : (k : ℝ≥0) * h' ≤ r := (hcond _ hmem).mpr hcs.le
            exact (not_le_of_gt hrc) hle_r
          have hdist : dist r s ≤ h := by
            have hdist_eq : dist r s = (s : ℝ) - (r : ℝ) := by
              change dist (r : ℝ) (s : ℝ) = (s : ℝ) - (r : ℝ)
              rw [Real.dist_eq, abs_of_nonpos]
              · ring
              · exact sub_nonpos.2 (by exact_mod_cast hrs.le)
            rwa [hdist_eq]
          exact edist_le_modulusOfContinuityOn (x := (fun u => x u)) (K := Set.Iic t)
            (s := r) (t := s) (h := h) hrt.le hst.le hdist
        exact CutSets.bound hfits hquiet
    · refine iSup₂_le fun s hs => ?_
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with hs0 | hspos
      · rw [← hs0]
        have hleft : Function.leftLim (fun u : ℝ≥0 => x u) 0 = x 0 :=
          leftLim_eq_of_isBot (f := fun u : ℝ≥0 => x u) (a := 0) (fun _ => zero_le)
        rw [hleft, edist_self]
        exact zero_le
      · have hxd : IsCadlag (fun u : ℝ≥0 => x u) := x.isCadlag
        have hne : (𝓝[<] s).NeBot := Kallenberg.Internal.LevyProcesses.nhdsLT_neBot_of_pos hspos
        have htend : Tendsto (fun y : ℝ≥0 => edist (x y) (x s)) (𝓝[<] s)
            (𝓝 (edist (Function.leftLim (fun u : ℝ≥0 => x u) s) (x s))) :=
          (hxd.tendsto_nhdsLT_leftLim s).edist tendsto_const_nhds
        have hev : ∀ᶠ y in 𝓝[<] s,
            edist (x y) (x s) ≤ modulusOfContinuityOn (Set.Iic t) x h := by
          have hhlt : s - h' < s := tsub_lt_self hspos hh'pos
          have hIci : Set.Ici (s - h') ∈ 𝓝[<] s :=
            nhdsWithin_le_nhds (mem_of_superset (isOpen_Ioi.mem_nhds hhlt) Set.Ioi_subset_Ici_self)
          filter_upwards [hIci, self_mem_nhdsWithin] with y hy hy'
          have hdy : (s : ℝ) - (y : ℝ) ≤ h := by
            rcases le_total h' s with hle | hlt
            · have hys : (s - h' : ℝ≥0) + h' = s := by
                rw [add_comm]
                exact add_tsub_cancel_of_le hle
              have hle' : (s : ℝ≥0) ≤ y + h' := by
                rw [← hys]
                exact add_le_add hy le_rfl
              have hle'' : (s : ℝ) ≤ (y : ℝ) + h := by
                have hc : ((s : ℝ≥0) : ℝ) ≤ ((y + h' : ℝ≥0) : ℝ) := by exact_mod_cast hle'
                simpa [hh'real] using hc
              linarith
            · have hsle : (s : ℝ) ≤ h := by exact_mod_cast hlt
              have hy0 : (0 : ℝ) ≤ (y : ℝ) := y.coe_nonneg
              linarith
          have hdist : dist y s ≤ h := by
            have hdist_eq : dist y s = (s : ℝ) - (y : ℝ) := by
              change dist (y : ℝ) (s : ℝ) = (s : ℝ) - (y : ℝ)
              rw [Real.dist_eq, abs_of_nonpos]
              · ring
              · have : (y : ℝ) ≤ (s : ℝ) := by exact_mod_cast hy'.le
                linarith
            rwa [hdist_eq]
          have hyt : y ≤ t := le_of_lt (lt_of_lt_of_le hy' hs)
          exact edist_le_modulusOfContinuityOn (x := (fun u => x u)) (K := Set.Iic t)
            (s := y) (t := s) (h := h) hyt hs hdist
        exact le_of_tendsto htend hev
  · set M : ℝ≥0∞ := modifiedModulus x t h with hM
    set J : ℝ≥0∞ := ⨆ s ∈ Set.Iic t, edist (Function.leftLim x s) (x s) with hJ
    set w : ℝ≥0∞ := modulusOfContinuityOn (Set.Iic t) x h with hw
    by_contra hnot
    have hlt : 2 * M + 2 * J < w := lt_of_not_ge hnot
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | htpos
    · have hw0 : w = 0 := by
        rw [hw, ← ht0]
        unfold modulusOfContinuityOn
        apply le_antisymm ?_ (zero_le)
        refine iSup_le fun r => iSup_le fun hr => iSup_le fun s => iSup_le fun hs =>
          iSup_le fun _ => ?_
        have hr0 : r = 0 := le_antisymm hr zero_le
        have hs0 : s = 0 := le_antisymm hs zero_le
        simp [hr0, hs0]
      rw [hw0] at hlt
      exact (not_lt_of_ge zero_le) hlt
    · obtain ⟨b, hMb, hbw⟩ := exists_lt_two_mul_add hlt
      obtain ⟨C, hfits, a, hab, hquiet⟩ :=
        CutSets.exists_finset_of_modifiedModulus_lt (x := (fun u => x u)) (t := t) (h := h) (b := b) htpos (hM ▸ hMb)
      have hmod : w ≤ 2 * b + 2 * J := by
        rw [hw]
        exact modulusOfContinuityOn_le_of_cuts x.isCadlag hfits hquiet hab.le
      exact (not_lt_of_ge hmod) hbw

end Kallenberg.Internal.FunctionalConvergence
