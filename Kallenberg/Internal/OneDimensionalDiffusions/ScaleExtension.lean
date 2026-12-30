/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Topology.Order.ProjIcc

/-! # Auxiliary results: Order isomorphism of closed intervals

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`. -/

@[expose] public section

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace ScaleExtension

variable {I : Set ℝ}

/-- The interior of an order-connected set of reals consists of the points strictly between two
points of the set. -/
private theorem mem_interior_iff_between (hi : I.OrdConnected) (x : ℝ) :
    x ∈ interior I ↔ ∃ u ∈ I, ∃ v ∈ I, u < x ∧ x < v := by
  constructor
  · intro hx
    obtain ⟨u, v, ⟨hux, hxv⟩, huv⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
    obtain ⟨s, hus, hsx⟩ := exists_between hux
    obtain ⟨t, hxt, htv⟩ := exists_between hxv
    exact ⟨s, huv ⟨hus, hsx.trans hxv⟩, t, huv ⟨hux.trans hxt, htv⟩, hsx, hxt⟩
  · rintro ⟨u, hu, v, hv, hux, hxv⟩
    exact mem_interior_iff_mem_nhds.2
      (Filter.mem_of_superset (Ioo_mem_nhds hux hxv) (Set.Ioo_subset_Icc_self.trans (hi.out hu hv)))

/-- The image of the interior under a strictly increasing map with order-connected image is the
interior of the image. -/
private theorem interior_image (hi : I.OrdConnected) {p : ℝ → ℝ} (hm : StrictMonoOn p I)
    (hp : (p '' I).OrdConnected) : interior (p '' I) = p '' interior I := by
  ext y
  rw [mem_interior_iff_between hp]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huy, hyv⟩
    obtain ⟨x, hx, rfl⟩ := hp.out ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨huy.le, hyv.le⟩
    exact ⟨x, (mem_interior_iff_between hi x).2
      ⟨u, hu, v, hv, (hm.lt_iff_lt hu hx).1 huy, (hm.lt_iff_lt hx hv).1 hyv⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxI := interior_subset hx
    obtain ⟨u, hu, v, hv, hux, hxv⟩ := (mem_interior_iff_between hi x).1 hx
    exact ⟨p u, ⟨u, hu, rfl⟩, p v, ⟨v, hv, rfl⟩, hm hu hxI hux, hm hxI hv hxv⟩

/-- A strictly increasing map of a real interval whose image is an interval extends to an order
isomorphism of the closed intervals of `EReal` spanned by the two intervals. -/
private theorem exists_orderIso {p : ℝ → ℝ} (hm : StrictMonoOn p I) {a b c d : EReal} (hab : a < b) (hcd : c < d)
    (hI : closure ((↑) '' I : Set EReal) = Set.Icc a b) (hI' : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (hJ : closure ((↑) '' (p '' I) : Set EReal) = Set.Icc c d)
    (hJ' : ((↑) '' (p '' interior I) : Set EReal) = Set.Ioo c d) :
    ∃ e : Set.Icc a b ≃o Set.Icc c d,
      ∀ (x : ℝ) (_ : x ∈ I) (hx : (x : EReal) ∈ Set.Icc a b), (e ⟨x, hx⟩ : EReal) = p x := by
  classical
  let f : EReal → EReal := fun x => if x = a then c else if x = b then d else (p x.toReal : EReal)
  have fa : f a = c := by simp [f]
  have fb : f b = d := by simp [f, hab.ne']
  have key : ∀ x ∈ Set.Ioo a b, ∃ t ∈ interior I, (t : EReal) = x ∧ f x = p t := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hI'.symm ▸ hx
    exact ⟨t, ht, rfl, by simp [f, hx.1.ne', hx.2.ne]⟩
  have fio : ∀ x ∈ Set.Ioo a b, f x ∈ Set.Ioo c d := by
    intro x hx
    obtain ⟨t, ht, -, h⟩ := key x hx
    rw [h, ← hJ']
    exact ⟨p t, ⟨t, ht, rfl⟩, rfl⟩
  have fmem : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc c d := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | h1
    · rw [fa]; exact ⟨le_rfl, hcd.le⟩
    rcases hx.2.eq_or_lt with rfl | h2
    · rw [fb]; exact ⟨hcd.le, le_rfl⟩
    exact Set.Ioo_subset_Icc_self (fio x ⟨h1, h2⟩)
  have fmono : StrictMonoOn f (Set.Icc a b) := by
    intro x hx y hy hxy
    rcases hx.1.eq_or_lt with rfl | h1
    · rw [fa]
      rcases hy.2.eq_or_lt with rfl | h2
      · rwa [fb]
      · exact (fio y ⟨hxy, h2⟩).1
    · rcases hy.2.eq_or_lt with rfl | h2
      · rw [fb]
        exact (fio x ⟨h1, hxy⟩).2
      · obtain ⟨s, hs, rfl, hfs⟩ := key x ⟨h1, hxy.trans h2⟩
        obtain ⟨t, ht, rfl, hft⟩ := key y ⟨h1.trans hxy, h2⟩
        rw [hfs, hft]
        exact EReal.coe_lt_coe (hm (interior_subset hs) (interior_subset ht) (EReal.coe_lt_coe_iff.1 hxy))
  let F : Set.Icc a b → Set.Icc c d := fun x => ⟨f x, fmem x x.2⟩
  have Fmono : StrictMono F := fun x y hxy => fmono x.2 y.2 hxy
  have Fsurj : Function.Surjective F := by
    rintro ⟨y, hy⟩
    rcases hy.1.eq_or_lt with rfl | h1
    · exact ⟨⟨a, le_rfl, hab.le⟩, Subtype.ext fa⟩
    rcases hy.2.eq_or_lt with rfl | h2
    · exact ⟨⟨b, hab.le, le_rfl⟩, Subtype.ext fb⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hty⟩ : y ∈ ((↑) '' (p '' interior I) : Set EReal) := by
      rw [hJ']
      exact ⟨h1, h2⟩
    have htI : (t : EReal) ∈ Set.Ioo a b := hI' ▸ ⟨t, ht, rfl⟩
    obtain ⟨s, -, hst, hfs⟩ := key t htI
    refine ⟨⟨t, Set.Ioo_subset_Icc_self htI⟩, Subtype.ext ?_⟩
    change f t = y
    rw [hfs, EReal.coe_injective hst, hty]
  refine ⟨Fmono.orderIsoOfSurjective F Fsurj, fun x hxI hx => ?_⟩
  change f x = p x
  have hpx : (p x : EReal) ∈ Set.Icc c d := hJ ▸ subset_closure ⟨p x, ⟨x, hxI, rfl⟩, rfl⟩
  have hsub : ∀ t ∈ I, (t : EReal) ∈ Set.Icc a b := fun t ht => hI ▸ subset_closure ⟨t, ht, rfl⟩
  rcases hx.1.eq_or_lt with h1 | h1
  · rw [← h1, fa]
    refine le_antisymm hpx.1 ?_
    have hle : closure ((↑) '' (p '' I) : Set EReal) ⊆ Set.Ici (p x : EReal) := by
      refine closure_minimal ?_ isClosed_Ici
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact EReal.coe_le_coe (hm.monotoneOn hxI ht (EReal.coe_le_coe_iff.1 (h1 ▸ (hsub t ht).1)))
    exact hle (hJ ▸ ⟨le_rfl, hcd.le⟩)
  rcases hx.2.eq_or_lt with h2 | h2
  · rw [h2, fb]
    refine le_antisymm ?_ hpx.2
    have hle : closure ((↑) '' (p '' I) : Set EReal) ⊆ Set.Iic (p x : EReal) := by
      refine closure_minimal ?_ isClosed_Iic
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact EReal.coe_le_coe (hm.monotoneOn ht hxI (EReal.coe_le_coe_iff.1 (h2 ▸ (hsub t ht).2)))
    exact hle (hJ ▸ ⟨hcd.le, le_rfl⟩)
  · obtain ⟨s, -, hst, hfs⟩ := key x ⟨h1, h2⟩
    rw [hfs, EReal.coe_injective hst]

/-- A continuous strictly increasing function `p` on a nondegenerate real interval `I` maps `I` onto
an interval and the interior of `I` onto the interior of the image. It extends to a homeomorphism
between the closures of `I` and of `p '' I` in `EReal`; the extension and its inverse are given as
restrictions of continuous maps `q`, `r` of `EReal`. -/
theorem extend (hi : I.OrdConnected) (hn : (interior I).Nonempty) {p : ℝ → ℝ} (hc : ContinuousOn p I)
    (hm : StrictMonoOn p I) :
    (p '' I).OrdConnected ∧ interior (p '' I) = p '' interior I ∧
      ∃ q r : EReal → EReal, Continuous q ∧ Continuous r ∧ (∀ x ∈ I, q x = p x) ∧
        Set.MapsTo q (closure ((↑) '' I : Set EReal)) (closure ((↑) '' (p '' I) : Set EReal)) ∧
        Set.LeftInvOn r q (closure ((↑) '' I : Set EReal)) ∧
        Set.LeftInvOn q r (closure ((↑) '' (p '' I) : Set EReal)) ∧
        Set.MapsTo r (closure ((↑) '' (p '' I) : Set EReal)) (closure ((↑) '' I : Set EReal)) := by
  have hp : (p '' I).OrdConnected := (hi.isPreconnected.image p hc).ordConnected
  have hint := interior_image hi hm hp
  refine ⟨hp, hint, ?_⟩
  obtain ⟨a, b, hab, hI, hI', -, -⟩ := IntervalEnds.ends hi hn
  obtain ⟨c, d, hcd, hJ, hJ', -, -⟩ := IntervalEnds.ends hp (hint ▸ hn.image p)
  rw [hint] at hJ'
  obtain ⟨e, he⟩ := exists_orderIso hm hab hcd hI hI' hJ hJ'
  have hq : ∀ x (hx : x ∈ Set.Icc a b), Set.IccExtend hab.le (fun y => (e y : EReal)) x = e ⟨x, hx⟩ :=
    fun x hx => Set.IccExtend_of_mem hab.le _ hx
  have hr : ∀ x (hx : x ∈ Set.Icc c d),
      Set.IccExtend hcd.le (fun y => (e.symm y : EReal)) x = e.symm ⟨x, hx⟩ :=
    fun x hx => Set.IccExtend_of_mem hcd.le _ hx
  rw [hI, hJ]
  refine ⟨Set.IccExtend hab.le (fun y => (e y : EReal)), Set.IccExtend hcd.le (fun y => (e.symm y : EReal)),
    (continuous_subtype_val.comp e.continuous).Icc_extend', (continuous_subtype_val.comp e.symm.continuous).Icc_extend',
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : (x : EReal) ∈ Set.Icc a b := hI ▸ subset_closure ⟨x, hx, rfl⟩
    rw [hq _ hx', he x hx hx']
  · rw [hq x hx]
    exact (e ⟨x, hx⟩).2
  · rw [hq x hx, hr _ (e ⟨x, hx⟩).2]
    simp
  · rw [hr x hx, hq _ (e.symm ⟨x, hx⟩).2]
    simp
  · rw [hr x hx]
    exact (e.symm ⟨x, hx⟩).2

end ScaleExtension

end Kallenberg.Internal.OneDimensionalDiffusions
