/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.FunctionalConvergence.CutSets
public import Kallenberg.Internal.FunctionalConvergence.SmallCuts
public import Kallenberg.Internal.FunctionalConvergence.BallBasis
public import Kallenberg.FunctionalConvergence.SkorohodSpace

import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Auxiliary results: Transport, clipping and uniform oscillation

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathCompactness`. -/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence.PartitionTransport

variable {S : Type*} [PseudoMetricSpace S]

/-- The modified modulus is monotone in the endpoint and in the mesh size. -/
theorem modifiedModulus_mono (x : ℝ≥0 → S) {s t : ℝ≥0} (hst : s ≤ t) {h k : ℝ} (hh : h ≤ k) :
    modifiedModulus x s h ≤ modifiedModulus x t k := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [CutSets.modifiedModulus_zero]
    exact zero_le
  have hspos : 0 < s := lt_of_le_of_ne zero_le (Ne.symm hs0)
  have htpos : 0 < t := hspos.trans_le hst
  by_contra hle
  have hgt : modifiedModulus x t k < modifiedModulus x s h := not_le.mp hle
  obtain ⟨C₀, ⟨h0C₀, hltC₀, hsepC₀⟩, a, ha_lt, hquiet⟩ :=
    CutSets.exists_finset_of_modifiedModulus_lt (x := x) (t := t) (h := k) (b := modifiedModulus x s h) htpos hgt
  let C : Finset ℝ≥0 := C₀.filter fun c => c < s
  have hfits : CutSets.Fits s h C := by
    refine ⟨Finset.mem_filter.2 ⟨h0C₀, hspos⟩, fun c hc => (Finset.mem_filter.1 hc).2, ?_⟩
    intro a ha b hb hab
    exact hh.trans (hsepC₀ a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab)
  have hquiet' : CutSets.Quiet x s C a := by
    intro r r' hr hr' heq
    refine hquiet r r' (hr.trans_le hst) (hr'.trans_le hst) fun c hc => ?_
    by_cases hcs : c < s
    · exact heq c (Finset.mem_filter.2 ⟨hc, hcs⟩)
    · have hcr : ¬ c ≤ r := fun hcr => hcs (hcr.trans_lt hr)
      have hcr' : ¬ c ≤ r' := fun hcr' => hcs (hcr'.trans_lt hr')
      exact iff_of_false hcr hcr'
  exact (not_lt_of_ge (CutSets.bound hfits hquiet')) ha_lt

/-- The modified modulus of a càdlàg path at a fixed time is locally bounded by any prescribed
positive bound, uniformly on a Skorohod neighbourhood of the path. -/
theorem exists_pos_eventually_modifiedModulus_le (x : CadlagMap ℝ≥0 S) (t : ℝ≥0) {e : ℝ≥0∞} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ (y : CadlagMap ℝ≥0 S) in 𝓝 x, modifiedModulus y t d ≤ e := by
  classical
  by_cases ht : t = 0
  · subst ht
    refine ⟨1, zero_lt_one, Filter.Eventually.of_forall fun y => ?_⟩
    rw [CutSets.modifiedModulus_zero]
    exact zero_le
  have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
  obtain ⟨η, hηpos, hηe⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal (3 * η) ≤ e := by
    by_cases htop : e = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · have hpos : 0 < e.toReal := ENNReal.toReal_pos (ne_of_gt he) htop
      refine ⟨e.toReal / 6, by positivity, ?_⟩
      have h3 : 3 * (e.toReal / 6) = e.toReal / 2 := by ring
      rw [h3, ENNReal.ofReal_le_iff_le_toReal htop]
      linarith [ENNReal.toReal_nonneg (a := e)]
  let L : ℝ := (t : ℝ) + 1
  have hdist (u : ℝ≥0) : dist u (⊥ : ℝ≥0) = (u : ℝ) := by
    simp [NNReal.dist_eq]
  obtain ⟨C₀, h0C₀, -, hC₀⟩ := SmallCuts.cuts (T := ℝ≥0) (ClockFit.axis_nnreal).1 x L η hηpos
  let C : Finset ℝ≥0 := C₀.filter fun c => c ≤ t + 1
  have h0C : (0 : ℝ≥0) ∈ C := Finset.mem_filter.2 ⟨h0C₀, zero_le⟩
  have hCle : ∀ c ∈ C, c ≤ t + 1 := fun c hc => (Finset.mem_filter.1 hc).2
  have hC : ∀ a b : ℝ≥0, dist a (⊥ : ℝ≥0) ≤ L → dist b (⊥ : ℝ≥0) ≤ L →
      (∀ c ∈ C, c ≤ a ↔ c ≤ b) → dist (x a) (x b) ≤ η := by
    intro a b haL hbL hCab
    refine hC₀ a b haL hbL fun c hc₀ => ?_
    by_cases hct : c ≤ t + 1
    · exact hCab c (Finset.mem_filter.2 ⟨hc₀, hct⟩)
    · have ha_le : a ≤ t + 1 := by
        rw [← NNReal.coe_le_coe]
        rw [hdist] at haL
        simpa [L, NNReal.coe_add, NNReal.coe_one] using haL
      have hb_le : b ≤ t + 1 := by
        rw [← NNReal.coe_le_coe]
        rw [hdist] at hbL
        simpa [L, NNReal.coe_add, NNReal.coe_one] using hbL
      have hca : ¬ c ≤ a := fun h => hct (h.trans ha_le)
      have hcb : ¬ c ≤ b := fun h => hct (h.trans hb_le)
      exact iff_of_false hca hcb
  obtain ⟨g, hgpos, hgsep⟩ := LogWindows.exists_pos_le_dist C
  let d : ℝ := min (g / 4) (1 / 2)
  have hdpos : 0 < d := lt_min (by positivity) (by norm_num)
  have hdsep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 4 * d ≤ |(b : ℝ) - a| := by
    intro a ha b hb hab
    have h := hgsep a ha b hb hab
    rw [NNReal.dist_eq, abs_sub_comm] at h
    have h4 : 4 * d ≤ g := by
      have : d ≤ g / 4 := min_le_left _ _
      linarith
    exact h4.trans h
  have hd1 : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let K : Set ℝ≥0 := Set.Icc 0 (t + 1)
  have hK : IsCompact K := isCompact_Icc
  let U : Set (ℝ≥0 × ℝ≥0) := {p | dist p.1 p.2 < d}
  have hU : U ∈ 𝓤 ℝ≥0 := Metric.mem_uniformity_dist.2 ⟨d, hdpos, fun a b hab => hab⟩
  let V : Set (S × S) := {p | dist p.1 p.2 < η}
  have hV : V ∈ 𝓤 S := Metric.mem_uniformity_dist.2 ⟨η, hηpos, fun a b hab => hab⟩
  have hball : x.skorohodBall K U V ∈ 𝓝 x :=
    BallBasis.skorohodBall_mem_nhds x hK hU hV
  have hsub : x.skorohodBall K U V ⊆ {y : CadlagMap ℝ≥0 S | modifiedModulus y t d ≤ e} := by
    rintro y ⟨ψ, hψ⟩
    have hψtime : ∀ u ∈ K, dist (ψ u) u < d := fun u hu => (hψ u hu).1
    have hψstate : ∀ u ∈ K, dist (y (ψ u)) (x u) < η := fun u hu => (hψ u hu).2
    let C' : Finset ℝ≥0 := (C.image ψ).filter fun c' => c' < t
    have hC'0 : (0 : ℝ≥0) ∈ C' := by
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨0, h0C, ?_⟩, htpos⟩
      simpa using ψ.map_bot
    have hC'sep : ∀ a ∈ C', ∀ b ∈ C', a < b → d ≤ (b : ℝ) - a := by
      intro a ha b hb hab
      obtain ⟨ha_img, -⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb_img, -⟩ := Finset.mem_filter.1 hb
      obtain ⟨c₁, hc₁, hc₁eq⟩ := Finset.mem_image.1 ha_img
      obtain ⟨c₂, hc₂, hc₂eq⟩ := Finset.mem_image.1 hb_img
      have hcne : c₁ ≠ c₂ := by
        intro h
        have : a = b := by rw [← hc₁eq, ← hc₂eq, h]
        exact (ne_of_lt hab) this
      have hc12 : c₁ < c₂ := by
        rw [← ψ.lt_iff_lt]
        rw [hc₁eq, hc₂eq]
        exact hab
      have hgap : 4 * d ≤ (c₂ : ℝ) - c₁ := by
        have h := hdsep c₁ hc₁ c₂ hc₂ hcne
        rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hc12.le))] at h
        exact h
      have hc₁K : c₁ ∈ K := Set.mem_Icc.2 ⟨zero_le, hCle c₁ hc₁⟩
      have hc₂K : c₂ ∈ K := Set.mem_Icc.2 ⟨zero_le, hCle c₂ hc₂⟩
      have hdist1 := hψtime c₁ hc₁K
      have hdist2 := hψtime c₂ hc₂K
      rw [NNReal.dist_eq] at hdist1 hdist2
      have h1 : (ψ c₁ : ℝ) < (c₁ : ℝ) + d := by
        linarith [(abs_lt.1 hdist1).2]
      have h2 : (c₂ : ℝ) - d < (ψ c₂ : ℝ) := by linarith [(abs_lt.1 hdist2).1]
      rw [← hc₁eq, ← hc₂eq]
      linarith
    have hfits : CutSets.Fits t d C' :=
      ⟨hC'0, fun c' hc' => (Finset.mem_filter.1 hc').2, hC'sep⟩
    have hquiet : CutSets.Quiet y t C' e := by
      intro r s hr hs htest
      have ht1K : (t + 1 : ℝ≥0) ∈ K := Set.mem_Icc.2 ⟨zero_le, le_rfl⟩
      have hdistt1 := hψtime (t + 1) ht1K
      rw [NNReal.dist_eq] at hdistt1
      have hlow : ((t + 1 : ℝ≥0) : ℝ) - d < (ψ (t + 1) : ℝ) := by
        linarith [(abs_lt.1 hdistt1).1]
      have ht_lt_ψ : t < ψ (t + 1) := by
        rw [← NNReal.coe_lt_coe]
        simpa [NNReal.coe_add, NNReal.coe_one] using (show (t : ℝ) < (ψ (t + 1) : ℝ) by
          have : ((t + 1 : ℝ≥0) : ℝ) = (t : ℝ) + 1 := by simp
          linarith)
      let u : ℝ≥0 := ψ.symm r
      let v : ℝ≥0 := ψ.symm s
      have hu_lt : u < t + 1 := by
        have hψu : ψ u = r := ψ.apply_symm_apply r
        exact ψ.lt_iff_lt.1 (by rw [hψu]; exact hr.trans ht_lt_ψ)
      have hv_lt : v < t + 1 := by
        have hψv : ψ v = s := ψ.apply_symm_apply s
        exact ψ.lt_iff_lt.1 (by rw [hψv]; exact hs.trans ht_lt_ψ)
      have huK : u ∈ K := Set.mem_Icc.2 ⟨zero_le, hu_lt.le⟩
      have hvK : v ∈ K := Set.mem_Icc.2 ⟨zero_le, hv_lt.le⟩
      have hCu : ∀ c ∈ C, c ≤ u ↔ c ≤ v := by
        intro c hc
        have hleft : c ≤ u ↔ ψ c ≤ r := by
          rw [show u = ψ.symm r from rfl, ← ψ.le_iff_le, ψ.apply_symm_apply]
        have hright : c ≤ v ↔ ψ c ≤ s := by
          rw [show v = ψ.symm s from rfl, ← ψ.le_iff_le, ψ.apply_symm_apply]
        rw [hleft, hright]
        by_cases hct : ψ c < t
        · have hmem : ψ c ∈ C' :=
            Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨c, hc, rfl⟩, hct⟩
          exact htest (ψ c) hmem
        · have h1 : ¬ ψ c ≤ r := fun hle => hct (hle.trans_lt hr)
          have h2 : ¬ ψ c ≤ s := fun hle => hct (hle.trans_lt hs)
          exact iff_of_false h1 h2
      have hosc : dist (x u) (x v) ≤ η := by
        refine hC u v ?_ ?_ hCu
        · rw [hdist]
          have hu' : (u : ℝ) ≤ ((t + 1 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 hu_lt.le
          simpa [L, NNReal.coe_add, NNReal.coe_one] using hu'
        · rw [hdist]
          have hv' : (v : ℝ) ≤ ((t + 1 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 hv_lt.le
          simpa [L, NNReal.coe_add, NNReal.coe_one] using hv'
      have hyu : dist (y r) (x u) < η := by
        have h := hψstate u huK
        rwa [show ψ u = r from ψ.apply_symm_apply r] at h
      have hyv : dist (y s) (x v) < η := by
        have h := hψstate v hvK
        rwa [show ψ v = s from ψ.apply_symm_apply s] at h
      have h1 : edist (y r) (x u) ≤ ENNReal.ofReal η := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hyu.le
      have h2 : edist (x u) (x v) ≤ ENNReal.ofReal η := by
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hosc
      have h3 : edist (x v) (y s) ≤ ENNReal.ofReal η := by
        rw [edist_dist, dist_comm]
        exact ENNReal.ofReal_le_ofReal hyv.le
      calc
        edist (y r) (y s) ≤ edist (y r) (x u) + edist (x u) (y s) := edist_triangle _ _ _
        _ ≤ edist (y r) (x u) + (edist (x u) (x v) + edist (x v) (y s)) := by
          gcongr
          exact edist_triangle _ _ _
        _ ≤ ENNReal.ofReal η + (ENNReal.ofReal η + ENNReal.ofReal η) := by
          gcongr
        _ = ENNReal.ofReal (3 * η) := by
          have h3η : (3 : ℝ) * η = η + (η + η) := by ring
          rw [h3η, ENNReal.ofReal_add hηpos.le (by positivity),
            ENNReal.ofReal_add hηpos.le hηpos.le]
        _ ≤ e := hηe
    exact CutSets.bound hfits hquiet
  exact ⟨d, hdpos, Filter.eventually_iff.2 (Filter.mem_of_superset hball hsub)⟩

/-- A finite family of positive real numbers has a positive lower bound. -/
private lemma exists_pos_le_finset {X : Type*} (F : Finset X) (f : X → ℝ)
    (hf : ∀ x ∈ F, 0 < f x) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ F, d ≤ f x := by
  classical
  by_cases hF : F.Nonempty
  · let m : ℝ := (F.image f).min' (hF.image f)
    have hm_mem : m ∈ F.image f := Finset.min'_mem _ _
    have hpos : 0 < m := by
      obtain ⟨x, hx, hfm⟩ := Finset.mem_image.1 hm_mem
      rw [← hfm]
      exact hf x hx
    refine ⟨m, hpos, fun x hx => ?_⟩
    exact Finset.min'_le (F.image f) (f x) (Finset.mem_image.2 ⟨x, hx, rfl⟩)
  · exact ⟨1, zero_lt_one, fun x hx => (hF ⟨x, hx⟩).elim⟩

/-- On a compact set of càdlàg paths, the modified moduli at a fixed time converge to zero
uniformly as the mesh tends to zero. -/
theorem tendsto_iSup_modifiedModulus_of_isCompact {B : Set (CadlagMap ℝ≥0 S)} (hb : IsCompact B) (t : ℝ≥0) :
    Tendsto (fun h => ⨆ x ∈ B, modifiedModulus x t h) (𝓝[>] 0) (𝓝 0) := by
  classical
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  have hnear : ∀ x : CadlagMap ℝ≥0 S, ∃ d : ℝ, 0 < d ∧
      ∀ᶠ (y : CadlagMap ℝ≥0 S) in 𝓝 x, modifiedModulus y t d ≤ e :=
    fun x => exists_pos_eventually_modifiedModulus_le x t he
  choose d hd using hnear
  have hdpos : ∀ x, 0 < d x := fun x => (hd x).1
  have hdmem : ∀ x, ∀ᶠ (y : CadlagMap ℝ≥0 S) in 𝓝 x, modifiedModulus y t (d x) ≤ e :=
    fun x => (hd x).2
  obtain ⟨F, hFB, hBcov⟩ := hb.elim_nhds_subcover
    (fun x => {y : CadlagMap ℝ≥0 S | modifiedModulus y t (d x) ≤ e})
    (fun x _ => Filter.eventually_iff.1 (hdmem x))
  obtain ⟨δ, hδpos, hδle⟩ := exists_pos_le_finset F d (fun x _ => hdpos x)
  have hbound : ∀ x ∈ B, modifiedModulus x t δ ≤ e := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.1 (hBcov hx)
    have hdy : modifiedModulus x t (d y) ≤ e := hxy
    exact (modifiedModulus_mono x le_rfl (hδle y hyF)).trans hdy
  have hevent : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h ≤ δ := by
    have hIio : Set.Iio δ ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hδpos
    have hmem : Set.Iio δ ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds hIio
    exact Filter.eventually_iff.2 (Filter.mem_of_superset hmem (fun h hh => hh.le))
  filter_upwards [hevent] with h hh
  refine iSup₂_le fun x hx => ?_
  exact (modifiedModulus_mono x le_rfl hh).trans (hbound x hx)

end Kallenberg.Internal.FunctionalConvergence.PartitionTransport

namespace Kallenberg.Internal.FunctionalConvergence

/-- [kallenberg2021], after formula (10) of Chapter 23 and after formula (3) of Appendix 5: for a
fixed càdlàg path `x` and a fixed `t`, `w̃_t (x, h) → 0` as `h → 0`. -/
theorem tendsto_modifiedModulus {S : Type*} [PseudoMetricSpace S] (x : CadlagMap ℝ≥0 S) (t : ℝ≥0) :
    Tendsto (modifiedModulus x t) (𝓝[>] 0) (𝓝 0) := by
  have h := PartitionTransport.tendsto_iSup_modifiedModulus_of_isCompact (S := S) (B := {x}) isCompact_singleton t
  simpa using h

end Kallenberg.Internal.FunctionalConvergence
