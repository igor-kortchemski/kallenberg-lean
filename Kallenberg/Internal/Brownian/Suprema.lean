/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
public import Kallenberg.Brownian.IncrementDefinitions

/-! # Auxiliary results ([kallenberg2021], 14.15)

Results of Chapter 14 that proofs of Chapters 11 to 13 use.

The supremum of a path over `[a, a + l]` is computed along a countable dense set of times (`supOn`),
which makes it a measurable function of the path. For a Brownian motion and `u > 0`, its law over
`[u, u + h]` has no atoms, since `B u` is independent of the later increments and has a law without
atoms. The Markov property at a time `b` then shows that the supremum over `[b + u, b + u + h]`
almost surely differs from any given measurable function of the path up to `b`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Brownian

/-! ### The supremum over an interval as a function of the path -/

/-- The supremum of `w` over `[a, a + l]`, taken along a countable dense set of times. -/
noncomputable def supOn (a l : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ :=
  ⨆ n : ℕ, w (a + min l (TopologicalSpace.denseSeq ℝ≥0 n))

/-- The supremum over an interval is a measurable function of the path. -/
theorem measurable_supOn (a l : ℝ≥0) : Measurable (supOn a l) :=
  Measurable.iSup fun _ ↦ measurable_pi_apply _

/-- The supremum over an interval of a process with almost everywhere measurable values is almost
everywhere measurable. -/
theorem aemeasurable_supOn {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ t, AEMeasurable (X t) P) (a l : ℝ≥0) : AEMeasurable (fun ω ↦ supOn a l fun t ↦ X t ω) P :=
  AEMeasurable.iSup fun _ ↦ hX _

private theorem bddAbove_supOn {w : ℝ≥0 → ℝ} (hw : Continuous w) (a l : ℝ≥0) :
    BddAbove (range fun n : ℕ ↦ w (a + min l (TopologicalSpace.denseSeq ℝ≥0 n))) := by
  refine ((isCompact_Icc (a := a) (b := a + l)).image hw).bddAbove.mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨_, ⟨le_self_add, by gcongr; exact min_le_left _ _⟩, rfl⟩

/-- If a continuous path has a maximum over `[a, a + l]` at `s`, then its supremum there is its
value at `s`. -/
theorem supOn_eq_of_isMaxOn {w : ℝ≥0 → ℝ} (hw : Continuous w) {a l s : ℝ≥0}
    (hs : s ∈ Icc a (a + l)) (hmax : ∀ x ∈ Icc a (a + l), w x ≤ w s) : supOn a l w = w s := by
  refine le_antisymm (ciSup_le fun n ↦ hmax _ ⟨le_self_add, by gcongr; exact min_le_left _ _⟩) ?_
  have hcl : IsClosed {x : ℝ≥0 | w (a + min l x) ≤ supOn a l w} :=
    isClosed_le (by fun_prop) continuous_const
  have hall : ∀ x : ℝ≥0, w (a + min l x) ≤ supOn a l w := fun x ↦
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on (p := fun x ↦ w (a + min l x) ≤ supOn a l w)
      x hcl fun n ↦ le_ciSup (bddAbove_supOn hw a l) n
  have h := hall (s - a)
  rwa [min_eq_right (tsub_le_iff_left.2 hs.2), add_tsub_cancel_of_le hs.1] at h

/-- The supremum over `[b + u, b + u + h]` in terms of the increments after the time `b`. -/
theorem supOn_add {w : ℝ≥0 → ℝ} (hw : Continuous w) (b u h : ℝ≥0) :
    supOn (b + u) h w = w b + supOn u h fun t ↦ w (b + t) - w b := by
  have hbdd := bddAbove_supOn (w := fun t ↦ w (b + t) - w b) (by fun_prop) u h
  have := (OrderIso.addLeft (w b)).map_ciSup hbdd
  simp only [OrderIso.addLeft_apply] at this
  rw [supOn, supOn, this]
  simp [add_assoc]

/-! ### Independence and laws without atoms -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Two independent random variables are almost surely distinct if the law of the first one has no
atoms. -/
theorem ae_ne_of_indepFun_of_noAtoms {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) (hna : NullSingletonClass (P.map X)) : ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hY hX).1 hXY.symm
  have h0 : P.map (fun ω ↦ (Y ω, X ω)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [hprod, Measure.measure_prod_null hD]
    refine Eventually.of_forall fun y ↦ ?_
    have : Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by
      ext x
      simp [eq_comm]
    change P.map X (Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
    rw [this]
    exact measure_singleton y
  rw [Measure.map_apply_of_aemeasurable (hY.prodMk hX) hD] at h0
  rw [ae_iff]
  convert h0 using 2
  ext ω
  simp [eq_comm]

variable {B : ℝ≥0 → Ω → ℝ}

/-- For `u > 0`, the law of the supremum of a Brownian motion over `[u, u + h]` has no atoms. -/
theorem noAtoms_map_supOn (hB : IsBrownianReal B P) {u : ℝ≥0} (hu : u ≠ 0) (h : ℝ≥0) :
    NullSingletonClass (P.map fun ω ↦ supOn u h fun t ↦ B t ω) := by
  refine ⟨fun x ↦ ?_⟩
  have hind : IndepFun (B u) (fun ω ↦ x - supOn 0 h fun t ↦ B (u + t) ω - B u ω) P :=
    ((hB.indepFun_shift u).comp ((measurable_supOn 0 h).const_sub x)
      (measurable_pi_apply (⟨u, le_rfl⟩ : Iic u))).symm
  have hna : NullSingletonClass (P.map (B u)) := by
    rw [(hB.hasLaw_eval u).map_eq]
    exact nullSingletonClass_gaussianReal hu
  have hne := ae_ne_of_indepFun_of_noAtoms (hB.aemeasurable u)
    ((aemeasurable_supOn (hB.shift u).aemeasurable 0 h).const_sub x) hind hna
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_supOn hB.aemeasurable u h)
    (measurableSet_singleton x)]
  refine measure_mono_null (t := {ω | ¬ (Continuous (B · ω) ∧
    B u ω ≠ x - supOn 0 h fun t ↦ B (u + t) ω - B u ω)}) (fun ω hω ⟨hc, hn⟩ ↦ hn ?_)
    (ae_iff.1 (hB.cont.and hne))
  have h1 : supOn u h (fun t ↦ B t ω) = x := hω
  have h2 := supOn_add hc u 0 h
  rw [add_zero] at h2
  linarith

/-- For `u > 0`, the supremum of a Brownian motion over `[b + u, b + u + h]` almost surely differs
from any given measurable function of the path up to the time `b`. -/
theorem ae_supOn_ne (hB : IsBrownianReal B P) (b h : ℝ≥0) {u : ℝ≥0} (hu : u ≠ 0)
    {g : (Iic b → ℝ) → ℝ} (hg : Measurable g) (hgB : AEMeasurable (fun ω ↦ g fun t ↦ B t ω) P) :
    ∀ᵐ ω ∂P, supOn (b + u) h (fun t ↦ B t ω) ≠ g fun t ↦ B t ω := by
  have hg' : Measurable fun p : Iic b → ℝ ↦ g p - p ⟨b, le_rfl⟩ := hg.sub (measurable_pi_apply _)
  filter_upwards [hB.cont, ae_ne_of_indepFun_of_noAtoms
    (aemeasurable_supOn (hB.shift b).aemeasurable u h) (hgB.sub (hB.aemeasurable b)) ((hB.indepFun_shift b).comp (measurable_supOn u h) hg')
    (noAtoms_map_supOn (hB.shift b) hu h)] with ω hc hne heq
  refine hne ?_
  rw [supOn_add hc] at heq
  simp only [Pi.sub_apply]
  linarith

/-- For `b < c`, the supremum of a Brownian motion over `[c, d]` almost surely differs from its
supremum and from its infimum over `[a, b]`. The infimum is the opposite of the supremum of the
opposite path. -/
theorem ae_supOn_ne_supOn (hB : IsBrownianReal B P) {a b c : ℝ≥0} (d : ℝ≥0) (hab : a ≤ b) (hbc : b < c) :
    ∀ᵐ ω ∂P, supOn c (d - c) (fun t ↦ B t ω) ≠ supOn a (b - a) (fun t ↦ B t ω) ∧
      supOn c (d - c) (fun t ↦ B t ω) ≠ -supOn a (b - a) (fun t ↦ -B t ω) := by
  have hmem (n : ℕ) : a + min (b - a) (TopologicalSpace.denseSeq ℝ≥0 n) ∈ Iic b :=
    (add_le_add_right (min_le_left _ _) a).trans (add_tsub_cancel_of_le hab).le
  have hu : c - b ≠ 0 := (tsub_pos_of_lt hbc).ne'
  have h1 := ae_supOn_ne hB b (d - c) hu
    (g := fun p ↦ ⨆ n : ℕ, p ⟨a + min (b - a) (TopologicalSpace.denseSeq ℝ≥0 n), hmem n⟩)
    (Measurable.iSup fun _ ↦ measurable_pi_apply _) (aemeasurable_supOn hB.aemeasurable a (b - a))
  have h2 := ae_supOn_ne hB b (d - c) hu
    (g := fun p ↦ -⨆ n : ℕ, -p ⟨a + min (b - a) (TopologicalSpace.denseSeq ℝ≥0 n), hmem n⟩)
    (Measurable.iSup fun n ↦ (measurable_pi_apply (⟨_, hmem n⟩ : Iic b)).fun_neg).fun_neg
    (aemeasurable_supOn (fun t ↦ (hB.aemeasurable t).fun_neg) a (b - a)).fun_neg
  rw [add_tsub_cancel_of_le hbc.le] at h1 h2
  filter_upwards [h1, h2] with ω h1 h2
  exact ⟨h1, h2⟩

/-! ### Local extremes -/

/-- A neighbourhood of `s` in `[0, ∞)` contains an interval `[a, b]` around `s` with ends in a given
dense set containing `0`, and with `b < r` for a given `r > s`. -/
theorem exists_Icc_subset_of_dense {D : Set ℝ≥0} (hD : Dense D) (h0 : 0 ∈ D) {s r : ℝ≥0} (hr : s < r)
    {V : Set ℝ≥0} (hV : V ∈ 𝓝 s) :
    ∃ a ∈ D, ∃ b ∈ D, a ≤ s ∧ s ≤ b ∧ b < r ∧ Icc a b ⊆ V := by
  obtain ⟨u, hu, huV⟩ := exists_Ico_subset_of_mem_nhds hV ⟨r, hr⟩
  obtain ⟨b, hbD, hsb, hb⟩ := hD.exists_between (lt_min hu hr)
  have hup : Icc s b ⊆ V := fun x hx ↦ huV ⟨hx.1, hx.2.trans_lt (hb.trans_le (min_le_left _ _))⟩
  have hbr : b < r := hb.trans_le (min_le_right _ _)
  rcases eq_or_ne s 0 with rfl | hs
  · exact ⟨0, h0, b, hbD, le_rfl, hsb.le, hbr, hup⟩
  · obtain ⟨l, hl, hlV⟩ := exists_Ioc_subset_of_mem_nhds hV ⟨0, pos_of_ne_zero hs⟩
    obtain ⟨a, haD, hla, has⟩ := hD.exists_between hl
    refine ⟨a, haD, b, hbD, has.le, hsb.le, hbr, fun x hx ↦ ?_⟩
    rcases le_total x s with h | h
    · exact hlV ⟨hla.trans_le hx.1, h⟩
    · exact hup ⟨h, hx.2⟩

/-- Almost surely, the value of a Brownian motion at a time `t` of local maximum differs from its
value at any earlier time `s` of local maximum or minimum. -/
theorem ae_forall_lt_isLocalMax_ne (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s < t → IsLocalExtr (fun u ↦ B u ω) s → IsLocalMax (fun u ↦ B u ω) t →
      B s ω ≠ B t ω := by
  obtain ⟨D₀, hD₀c, hD₀⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  set D : Set ℝ≥0 := insert 0 D₀
  have hDc : D.Countable := hD₀c.insert 0
  have hD : Dense D := hD₀.mono (subset_insert _ _)
  have h0 : (0 : ℝ≥0) ∈ D := mem_insert _ _
  have key : ∀ᵐ ω ∂P, ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a ≤ b → b < c →
      supOn c (d - c) (fun t ↦ B t ω) ≠ supOn a (b - a) (fun t ↦ B t ω) ∧
      supOn c (d - c) (fun t ↦ B t ω) ≠ -supOn a (b - a) (fun t ↦ -B t ω) := by
    refine (ae_ball_iff hDc).2 fun a _ ↦ (ae_ball_iff hDc).2 fun b _ ↦ (ae_ball_iff hDc).2 fun c _ ↦
      (ae_ball_iff hDc).2 fun d _ ↦ ?_
    by_cases hab : a ≤ b
    · by_cases hbc : b < c
      · filter_upwards [ae_supOn_ne_supOn hB d hab hbc] with ω h _ _ using h
      · exact Eventually.of_forall fun _ _ h ↦ absurd h hbc
    · exact Eventually.of_forall fun _ h ↦ absurd h hab
  filter_upwards [hB.cont, key] with ω hc hkey s t hst hs ht heq
  obtain ⟨r, hsr, hrt⟩ := exists_between hst
  -- an interval `[c, d]` around `t`, to the right of `r`, on which `t` is a global maximum
  obtain ⟨c, hcD, d, hdD, hct, htd, -, hcd⟩ := exists_Icc_subset_of_dense hD h0 (lt_add_one t)
    (inter_mem ht (Ioi_mem_nhds hrt))
  have hcd' : c + (d - c) = d := add_tsub_cancel_of_le (hct.trans htd)
  have hrc : r < c := (hcd ⟨le_rfl, hct.trans htd⟩).2
  have hSt : supOn c (d - c) (fun u ↦ B u ω) = B t ω :=
    supOn_eq_of_isMaxOn hc (by rw [hcd']; exact ⟨hct, htd⟩)
      (by rw [hcd']; exact fun x hx ↦ (hcd hx).1)
  rcases hs with hs | hs
  · obtain ⟨a, haD, b, hbD, has, hsb, hbr, hab⟩ := exists_Icc_subset_of_dense hD h0 hsr hs
    have hab' : a + (b - a) = b := add_tsub_cancel_of_le (has.trans hsb)
    have hSs : supOn a (b - a) (fun u ↦ -B u ω) = -B s ω :=
      supOn_eq_of_isMaxOn (w := fun u ↦ -B u ω) hc.neg (by rw [hab']; exact ⟨has, hsb⟩)
        (by rw [hab']; exact fun x hx ↦ neg_le_neg (hab hx))
    refine (hkey a haD b hbD c hcD d hdD (has.trans hsb) (hbr.trans hrc)).2 ?_
    rw [hSt, hSs, neg_neg, heq]
  · obtain ⟨a, haD, b, hbD, has, hsb, hbr, hab⟩ := exists_Icc_subset_of_dense hD h0 hsr hs
    have hab' : a + (b - a) = b := add_tsub_cancel_of_le (has.trans hsb)
    have hSs : supOn a (b - a) (fun u ↦ B u ω) = B s ω :=
      supOn_eq_of_isMaxOn hc (by rw [hab']; exact ⟨has, hsb⟩)
        (by rw [hab']; exact fun x hx ↦ hab hx)
    refine (hkey a haD b hbD c hcD d hdD (has.trans hsb) (hbr.trans hrc)).1 ?_
    rw [hSt, hSs, heq]

/-- [kallenberg2021], Lemma 14.15, for a Brownian motion: almost surely, the values of the path at
any two distinct times of local maximum or minimum are distinct. Two maxima, two minima, and one of
each are all covered, with one null set for all pairs of times. The extremes are in the wide sense,
for the topology of `[0, ∞)`. -/
theorem ae_forall_isLocalExtr_ne {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≠ t → IsLocalExtr (fun u ↦ B u ω) s → IsLocalExtr (fun u ↦ B u ω) t →
      B s ω ≠ B t ω := by
  filter_upwards [ae_forall_lt_isLocalMax_ne hB, ae_forall_lt_isLocalMax_ne hB.neg] with ω h1 h2
  have main : ∀ s t : ℝ≥0, s < t → IsLocalExtr (fun u ↦ B u ω) s → IsLocalExtr (fun u ↦ B u ω) t →
      B s ω ≠ B t ω := by
    intro s t hst hs ht heq
    rcases ht with ht | ht
    · exact h2 s t hst hs.neg ht.neg (congrArg Neg.neg heq)
    · exact h1 s t hst hs ht heq
  intro s t hst hs ht
  rcases hst.lt_or_gt with h | h
  · exact main s t h hs ht
  · exact (main t s h ht hs).symm

end Kallenberg.Internal.Brownian
