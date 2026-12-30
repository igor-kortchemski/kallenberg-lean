/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.GenealogyPaths
public import Kallenberg.Internal.JumpProcess.GenealogyMarkov
public import Kallenberg.Internal.JumpProcess.BinarySplitting
public import Kallenberg.Internal.JumpProcess.GenealogyGeneratingFunctions
public import Kallenberg.Internal.JumpProcess.GenealogyPopulation
public import Kallenberg.Internal.Markov.MarkovProperty
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Set.Card.Arithmetic

/-! # Auxiliary results ([kallenberg2021], 13.16 (iii))

Helper lemmas for the proof of `ancestorCount_isYule` of `Kallenberg.JumpProcess.BinarySplitting`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 2100

namespace Kallenberg.Internal.JumpProcess

private instance treeAncestor_treeLaw_isProbabilityMeasure : IsProbabilityMeasure treeLaw := by
  unfold treeLaw
  infer_instance

/-! ### Measurability on `Tree` -/

private lemma measurable_treeLife_anc (u : List Bool) :
    Measurable fun T : Tree => treeLife T u :=
  measurable_fst.comp (measurable_pi_apply u)

private lemma measurable_treeSplit_anc (u : List Bool) :
    Measurable fun T : Tree => treeSplit T u :=
  measurable_snd.comp (measurable_pi_apply u)

private lemma measurable_birthTime_anc (u : List Bool) :
    Measurable fun T : Tree => birthTime (treeLife T) u := by
  unfold birthTime
  exact Finset.measurable_sum _ fun k _ => measurable_treeLife_anc (u.take k)

private lemma measurable_treeShift_anc (s : ℝ≥0) (v : List Bool) :
    Measurable (treeShift s v) := by
  rw [measurable_pi_iff]
  intro w
  cases w with
  | nil =>
      have h1 : Measurable fun T : Tree =>
          birthTime (treeLife T) v + treeLife T v - (s : ℝ) :=
        ((measurable_birthTime_anc v).add (measurable_treeLife_anc v)).sub measurable_const
      have h2 : Measurable fun T : Tree => treeSplit T v := measurable_treeSplit_anc v
      have h3 : Measurable fun T : Tree =>
          (birthTime (treeLife T) v + treeLife T v - (s : ℝ), treeSplit T v) := h1.prodMk h2
      convert h3 using 1
      funext T
      rw [treeShift_nil]
      rfl
  | cons b w0 =>
      simpa [treeShift_cons] using measurable_pi_apply (v ++ (b :: w0))

/-- The ancestor count of a tree. -/
private noncomputable def treeAnc (s t : ℝ≥0) (T : Tree) : ℕ :=
  (ancestorsAt (treeLife T) (treeSplit T) s t).ncard

/-- The population size of a tree. -/
private noncomputable def treePopAnc (t : ℝ≥0) (T : Tree) : ℕ :=
  (aliveAt (treeLife T) (treeSplit T) t).ncard

private lemma measurable_of_mem_measurable_anc {f : Tree → Set (List Bool)}
    (h : ∀ u : List Bool, MeasurableSet {T : Tree | u ∈ f T}) : Measurable f :=
  measurable_set_iff.mpr fun u => measurable_to_prop (by simpa using h u)

private lemma measurable_treeAnc (s t : ℝ≥0) : Measurable (treeAnc s t) := by
  classical
  have hmem : ∀ u : List Bool, MeasurableSet {T : Tree | u ∈ ancestorsAt (treeLife T) (treeSplit T) s t} := by
    intro u
    have h1 : {T : Tree | u ∈ ancestorsAt (treeLife T) (treeSplit T) s t} =
        {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) s} ∩
          ⋃ v : List Bool, {T : Tree | v ∈ aliveAt (treeLife T) (treeSplit T) t ∧ u <+: v} := by
      ext T
      simp only [ancestorsAt, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
    rw [h1]
    refine (measurableSet_mem_aliveAt s u).inter ?_
    refine MeasurableSet.iUnion fun v => ?_
    by_cases h : u <+: v
    · have hset : {T : Tree | v ∈ aliveAt (treeLife T) (treeSplit T) t ∧ u <+: v} =
          {T : Tree | v ∈ aliveAt (treeLife T) (treeSplit T) t} := by
        ext T; simp [h]
      rw [hset]
      exact measurableSet_mem_aliveAt t v
    · have hset : {T : Tree | v ∈ aliveAt (treeLife T) (treeSplit T) t ∧ u <+: v} = ∅ := by
        ext T; simp [h]
      rw [hset]
      exact MeasurableSet.empty
  exact (measurable_ncard (α := List Bool)).comp (measurable_of_mem_measurable_anc hmem)

private lemma measurable_treePopAnc (t : ℝ≥0) : Measurable (treePopAnc t) := by
  classical
  have hmem : ∀ u : List Bool, MeasurableSet {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) t} :=
    fun u => measurableSet_mem_aliveAt t u
  exact (measurable_ncard (α := List Bool)).comp
    (measurable_of_mem_measurable_anc (f := fun T => aliveAt (treeLife T) (treeSplit T) t) hmem)

/-! ### Deterministic facts about shifted trees -/

private lemma treeLife_treeShift_pos_anc {T : Tree} (hT : ∀ u, 0 < treeLife T u)
    {s : ℝ≥0} {v : List Bool} (hv : v ∈ aliveAt (treeLife T) (treeSplit T) s) :
    ∀ w, 0 < treeLife (treeShift s v T) w := by
  intro w
  cases w with
  | nil =>
      have h := hv.2.2
      rw [treeLife, treeShift_nil]
      change 0 < birthTime (treeLife T) v + treeLife T v - (s : ℝ)
      linarith
  | cons b w0 =>
      rw [treeLife, treeShift_cons]
      exact hT (v ++ (b :: w0))

private lemma treeSplit_treeShift_cons_anc (s : ℝ≥0) (v : List Bool) (T : Tree) (b : Bool)
    (w : List Bool) :
    treeSplit (treeShift s v T) (b :: w) = treeSplit T (v ++ (b :: w)) := by
  rw [treeSplit, treeShift_cons]
  rfl

private lemma treeLife_treeShift_cons_anc (s : ℝ≥0) (v : List Bool) (T : Tree) (b : Bool)
    (w : List Bool) :
    treeLife (treeShift s v T) (b :: w) = treeLife T (v ++ (b :: w)) := by
  rw [treeLife, treeShift_cons]
  rfl

private lemma treeLife_treeShift_nil_anc (s : ℝ≥0) (v : List Bool) (T : Tree) :
    treeLife (treeShift s v T) [] =
      birthTime (treeLife T) v + treeLife T v - (s : ℝ) := by
  simp [treeLife, treeShift_nil]

private lemma prefix_or_prefix_of_prefix_anc {u v z : List Bool} (huv : u <+: v) (hzv : z <+: v) :
    u <+: z ∨ z <+: u := by
  rw [List.prefix_iff_eq_take] at huv hzv
  rcases le_total u.length z.length with hle | hle
  · left
    rw [List.prefix_iff_eq_take]
    conv_lhs => rw [huv]
    conv_rhs => rw [hzv]
    rw [List.take_take, Nat.min_eq_left hle]
  · right
    rw [List.prefix_iff_eq_take]
    conv_lhs => rw [hzv]
    conv_rhs => rw [huv]
    rw [List.take_take, Nat.min_eq_left hle]

private lemma eq_of_prefix_aliveAt_of_le_anc {l : List Bool → ℝ} {d : List Bool → Bool}
    (hl : ∀ u, 0 < l u) {s s' : ℝ≥0} (hss' : s ≤ s')
    {z u : List Bool} (hz : z ∈ aliveAt l d s') (hu : u ∈ aliveAt l d s) (hzu : z <+: u) :
    z = u := by
  by_contra hne
  have hle : birthTime l z + l z ≤ birthTime l u := birthTime_lt_of_prefix hl hzu hne
  have hss'' : (s : ℝ) ≤ (s' : ℝ) := NNReal.coe_le_coe.mpr hss'
  have hu_b : birthTime l u ≤ (s : ℝ) := hu.2.1
  have hz_d : (s' : ℝ) < birthTime l z + l z := hz.2.2
  linarith

/-- The ancestors at an earlier time are exactly the earlier alive individuals having a descendant
in the ancestors at a later time. -/
private lemma ancestorsAt_eq_of_ancestorsAt_anc {T : Tree} (hT : ∀ u, 0 < treeLife T u)
    {r s t : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) :
    ancestorsAt (treeLife T) (treeSplit T) r t =
      {u ∈ aliveAt (treeLife T) (treeSplit T) r |
        ∃ v ∈ ancestorsAt (treeLife T) (treeSplit T) s t, u <+: v} := by
  ext u
  constructor
  · rintro ⟨hu_r, z, hz_t, huz⟩
    obtain ⟨v, hv_s, hvz⟩ := exists_prefix_aliveAt hT hst hz_t
    rcases prefix_or_prefix_of_prefix_anc huz hvz with huv | hvu
    · exact ⟨hu_r, v, ⟨hv_s, z, hz_t, hvz⟩, huv⟩
    · have hvu_eq : v = u := eq_of_prefix_aliveAt_of_le_anc hT hrs hv_s hu_r hvu
      exact ⟨hu_r, v, ⟨hv_s, z, hz_t, hvz⟩, by simp [hvu_eq]⟩
  · rintro ⟨hu_r, v, ⟨hv_s, z, hz_t, hvz⟩, huv⟩
    exact ⟨hu_r, z, hz_t, List.IsPrefix.trans huv hvz⟩

/-- On a good tree, the ancestor count at `s + h` of `s + τ` is the sum of the ancestor counts of
the shifted trees. -/
private lemma treeAnc_add_sum_anc {T : Tree} (hT : ∀ u, 0 < treeLife T u)
    (hfin : ∀ t : ℝ≥0, (bornBy T t).Finite) {s h τ : ℝ≥0} (hh : h ≤ τ) :
    treeAnc (s + h) (s + τ) T =
      ∑ v ∈ (aliveAt_finite hfin s).toFinset,
        treeAnc h τ (treeShift s v T) := by
  classical
  have hAliveFin : (aliveAt (treeLife T) (treeSplit T) s).Finite := aliveAt_finite hfin s
  let Aset : Set (List Bool) := aliveAt (treeLife T) (treeSplit T) s
  let I : List Bool → Set (List Bool) := fun v =>
    (v ++ ·) '' ancestorsAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) h τ
  have hset : ancestorsAt (treeLife T) (treeSplit T) (s + h) (s + τ) = ⋃ v ∈ Aset, I v :=
    ancestorsAt_add hT s hh
  have hIfin : ∀ v ∈ Aset, (I v).Finite := by
    intro v hv
    have hJ : (ancestorsAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) h τ).Finite := by
      have h1 : ancestorsAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) h τ ⊆
          aliveAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) h := fun u hu => hu.1
      have hpos := treeLife_treeShift_pos_anc hT hv
      have h2 : aliveAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) h ⊆
          (fun w => v ++ w) ⁻¹' aliveAt (treeLife T) (treeSplit T) (s + h) := by
        intro w hw
        rw [Set.mem_preimage]
        have := (mem_aliveAt_append_iff hT hv w).mpr hw
        simpa using this
      have h3 : (aliveAt (treeLife T) (treeSplit T) (s + h)).Finite := aliveAt_finite hfin (s + h)
      have h4 : ((fun w => v ++ w) ⁻¹' aliveAt (treeLife T) (treeSplit T) (s + h)).Finite := by
        exact (Set.Finite.preimage (List.append_right_injective v).injOn h3)
      exact (h4.subset (h1.trans h2))
    exact hJ.image _
  have hdisj : Aset.PairwiseDisjoint I := by
    intro v hv v' hv' hne
    show Disjoint (I v) (I v')
    rw [Set.disjoint_left]
    intro u hu hu'
    simp only [I, Set.mem_image] at hu hu'
    obtain ⟨w, _, rfl⟩ := hu
    obtain ⟨w', _, hw'⟩ := hu'
    have hv1 : v <+: v ++ w := List.prefix_append v w
    have hv2 : v' <+: v ++ w := by rw [← hw']; exact List.prefix_append v' w'
    rcases prefix_or_prefix_of_prefix_anc hv1 hv2 with h | h
    · have := aliveAt_prefix_free hT hv hv' h
      exact hne this
    · have := aliveAt_prefix_free hT hv' hv h
      exact hne this.symm
  have hsum := hAliveFin.ncard_biUnion hIfin hdisj
  have himg : ∀ v ∈ Aset, (I v).ncard = treeAnc h τ (treeShift s v T) := by
    intro v _
    exact (Set.InjOn.ncard_image (List.append_right_injective v).injOn)
  have hfinsum : (∑ᶠ v ∈ Aset, (I v).ncard) = ∑ v ∈ hAliveFin.toFinset, treeAnc h τ (treeShift s v T) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hAliveFin]
    exact Finset.sum_congr rfl fun v hv => himg v (hAliveFin.mem_toFinset.mp hv)
  rw [treeAnc, hset, hsum, hfinsum]

/-! ### Conditional independence of the shifts at a fixed time -/

private lemma treeLaw_map_shifts_eq_smul
    (s : ℝ≥0) (A : Finset (List Bool)) {E : Set Tree} (hE : MeasurableSet[treePast s] E) :
    (treeLaw.restrict (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A})).map
        (fun T (v : A) => treeShift s v.1 T)
      = treeLaw (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A}) •
          Measure.pi (fun _ : A => treeLaw) := by
  classical
  set S : Set Tree := E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A} with hSdef
  have hA_meas : MeasurableSet[treePast s]
      {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A} :=
    measurableSet_treePast_aliveAt_eq le_rfl A
  have hS_tp : MeasurableSet[treePast s] S := hE.inter hA_meas
  have hS_meas : MeasurableSet S := treePast_le s S hS_tp
  let φ : Tree → (A → Tree) := fun T v => treeShift s v.1 T
  have hφ : Measurable φ := by
    rw [measurable_pi_iff]
    intro v
    exact measurable_treeShift_anc s v.1
  let μ : Measure (A → Tree) := (treeLaw.restrict S).map φ
  have hμeq : μ = treeLaw S • Measure.pi (fun _ : A => treeLaw) := by
    have hc_ne_top : treeLaw S ≠ ⊤ := measure_ne_top treeLaw S
    by_cases hc0 : treeLaw S = 0
    · have hμ0 : μ = 0 := by
        rw [← Measure.measure_univ_eq_zero]
        change ((treeLaw.restrict S).map φ) Set.univ = 0
        rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ,
          Measure.restrict_apply_univ]
        exact hc0
      rw [hμ0, hc0, zero_smul]
    · have hμ' : Measure.pi (fun _ : A => treeLaw) = (treeLaw S)⁻¹ • μ := by
        refine Measure.pi_eq (μ := fun _ : A => treeLaw) (μ' := (treeLaw S)⁻¹ • μ) ?_
        intro B hB
        let B' : List Bool → Set Tree := fun v => if h : v ∈ A then B ⟨v, h⟩ else Set.univ
        have hB' : ∀ v ∈ A, MeasurableSet (B' v) := by
          intro v hv
          simp only [B', dite_eq_left hv]
          exact hB ⟨v, hv⟩
        have hpre : φ ⁻¹' Set.univ.pi B = ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B' v} := by
          ext T
          simp only [φ, Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter, Set.mem_ofPred_eq]
          constructor
          · intro h v hv
            simp only [B', dite_eq_left hv]
            exact h ⟨v, hv⟩
          · intro h v
            have hv : v.1 ∈ A := v.2
            have := h v.1 hv
            simpa only [B', dite_eq_left hv] using this
        have hpre_meas : MeasurableSet (φ ⁻¹' Set.univ.pi B) := by
          rw [hpre]
          exact MeasurableSet.biInter (Set.to_countable (↑A : Set (List Bool))) fun v hv =>
            (measurable_treeShift_anc s v) (hB' v hv)
        have hB_meas : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi hB
        have hμB : μ (Set.univ.pi B) = treeLaw S * ∏ v : A, treeLaw (B v) := by
          dsimp only [μ]
          rw [Measure.map_apply hφ hB_meas, Measure.restrict_apply hpre_meas, hpre,
            Set.inter_comm, treeLaw_past_inter_shifts s A hE hB']
          congr 1
          rw [← Finset.prod_coe_sort A (fun v : List Bool => treeLaw (B' v))]
          refine Finset.prod_congr rfl fun v _ => ?_
          have hvA : v.1 ∈ A := v.2
          simp only [B', dite_eq_left hvA]
        rw [Measure.smul_apply, smul_eq_mul, hμB, ← mul_assoc,
          ENNReal.inv_mul_cancel hc0 hc_ne_top, one_mul]
      rw [hμ', smul_smul, ENNReal.mul_inv_cancel hc0 hc_ne_top, one_smul]
  exact hμeq

private lemma integral_prod_shifts_past
    (s : ℝ≥0) (A : Finset (List Bool)) {E : Set Tree} (hE : MeasurableSet[treePast s] E)
    (f : A → Tree → ℝ) (hf : ∀ v, Measurable (f v)) :
    ∫ T in E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A},
        ∏ v : A, f v (treeShift s v.1 T) ∂treeLaw =
      treeLaw.real (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A}) *
        ∏ v : A, ∫ T, f v T ∂treeLaw := by
  classical
  set S : Set Tree := E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A} with hSdef
  have hA_meas : MeasurableSet[treePast s]
      {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A} :=
    measurableSet_treePast_aliveAt_eq le_rfl A
  have hS_meas : MeasurableSet S := treePast_le s S (hE.inter hA_meas)
  let φ : Tree → (A → Tree) := fun T v => treeShift s v.1 T
  have hφ : Measurable φ := by
    rw [measurable_pi_iff]
    intro v
    exact measurable_treeShift_anc s v.1
  let μ : Measure (A → Tree) := (treeLaw.restrict S).map φ
  have hμ : μ = treeLaw S • Measure.pi (fun _ : A => treeLaw) :=
    treeLaw_map_shifts_eq_smul s A hE
  have hF_meas : Measurable fun X : A → Tree => ∏ v : A, f v (X v) :=
    Finset.measurable_prod _ fun v _ => (hf v).comp (measurable_pi_apply v)
  have hcomp_meas : Measurable fun T : Tree => ∏ v : A, f v (treeShift s v.1 T) :=
    hF_meas.comp hφ
  calc ∫ T in S, ∏ v : A, f v (treeShift s v.1 T) ∂treeLaw
      = ∫ T, ∏ v : A, f v (treeShift s v.1 T) ∂(treeLaw.restrict S) := rfl
    _ = ∫ X, (∏ v : A, f v (X v)) ∂μ := by
          have h := integral_map (μ := treeLaw.restrict S) hφ.aemeasurable
            (hF_meas.aestronglyMeasurable (μ := μ))
          exact h.symm
    _ = ∫ X, (∏ v : A, f v (X v)) ∂(treeLaw S • Measure.pi (fun _ : A => treeLaw)) := by rw [hμ]
    _ = (treeLaw S).toReal • ∫ X, (∏ v : A, f v (X v)) ∂(Measure.pi (fun _ : A => treeLaw)) :=
          integral_smul_measure _ _
    _ = (treeLaw S).toReal * ∏ v : A, ∫ T, f v T ∂treeLaw := by
          rw [integral_fintype_prod_eq_prod, smul_eq_mul]
    _ = treeLaw.real S * ∏ v : A, ∫ T, f v T ∂treeLaw := by rw [Measure.real_def]

/-! ### The good set and survival probabilities -/

private def goodTree : Set Tree :=
  {T : Tree | ∀ u, 0 < treeLife T u} ∩ {T : Tree | ∀ t : ℝ≥0, (bornBy T t).Finite}

private lemma ae_goodTree : ∀ᵐ T ∂treeLaw, T ∈ goodTree := by
  filter_upwards [ae_treeLife_pos, ae_finite_born] with T h1 h2
  exact ⟨h1, h2⟩

private lemma treeLaw_goodTree_compl : treeLaw goodTreeᶜ = 0 := by
  have h := ae_iff.mp ae_goodTree
  change treeLaw {T : Tree | T ∉ goodTree} = 0
  exact h

/-- The set of trees having someone alive at time `u`. -/
private def survSet (u : ℝ≥0) : Set Tree :=
  {X : Tree | (aliveAt (treeLife X) (treeSplit X) u).Nonempty}

private lemma measurableSet_survSet (u : ℝ≥0) : MeasurableSet (survSet u) := by
  have : survSet u = ⋃ w : List Bool, {X : Tree | w ∈ aliveAt (treeLife X) (treeSplit X) u} := by
    ext X
    simp [survSet, Set.Nonempty]
  rw [this]
  exact MeasurableSet.iUnion fun w => measurableSet_mem_aliveAt u w

private lemma treeLaw_real_pop_pos
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x)))
    (u : ℝ≥0) :
    treeLaw.real {T : Tree | 0 < treePopAnc u T} = (1 + (u : ℝ))⁻¹ := by
  let S0 : Set Tree := {T : Tree | treePopAnc u T = 0}
  have hS0 : MeasurableSet S0 := (measurable_treePopAnc u) (measurableSet_singleton 0)
  have h0 := hF u 0 ⟨le_rfl, zero_le_one⟩
  change ∫ T : Tree, (0 : ℝ) ^ treePopAnc u T ∂treeLaw =
    1 - (1 - 0) / (1 + (u : ℝ) * (1 - 0)) at h0
  have hfun : (fun T : Tree => (0 : ℝ) ^ treePopAnc u T) = S0.indicator (fun _ => (1 : ℝ)) := by
    funext T
    by_cases hT : treePopAnc u T = 0
    · simp [S0, hT]
    · simp [S0, hT, zero_pow hT]
  rw [hfun, integral_indicator_const _ hS0, smul_eq_mul, mul_one] at h0
  have hS0_val : treeLaw.real S0 = 1 - (1 + (u : ℝ))⁻¹ := by
    simpa [one_div] using h0
  have hcompl : {T : Tree | 0 < treePopAnc u T} = S0ᶜ := by
    ext T
    simp [S0, Nat.pos_iff_ne_zero]
  rw [hcompl, measureReal_compl (μ := treeLaw) hS0, probReal_univ, hS0_val]
  ring

private lemma treeLaw_real_survSet
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x)))
    (u : ℝ≥0) :
    treeLaw.real (survSet u) = (1 + (u : ℝ))⁻¹ := by
  have h_iff : ∀ᵐ T ∂treeLaw, T ∈ survSet u ↔ 0 < treePopAnc u T := by
    filter_upwards [ae_goodTree] with T hT
    have hfin : (aliveAt (treeLife T) (treeSplit T) u).Finite := aliveAt_finite hT.2 u
    exact ⟨fun h => (Set.ncard_pos hfin).mpr h, fun h => (Set.ncard_pos hfin).mp h⟩
  have h_meas : survSet u =ᵐ[treeLaw] {T : Tree | 0 < treePopAnc u T} := by
    filter_upwards [h_iff] with T hT
    exact propext hT
  have h_eq : treeLaw (survSet u) = treeLaw {T : Tree | 0 < treePopAnc u T} := measure_congr h_meas
  rw [Measure.real_def, h_eq, ← Measure.real_def]
  exact treeLaw_real_pop_pos hF u

/-! ### The generating function of `Z_h^τ` -/

/-- The rescaling parameter `a = (1 + τ - h)⁻¹` appearing in the transition kernel. -/
private noncomputable def yuleScale (h τ : ℝ≥0) : ℝ :=
  (1 + ((τ - h : ℝ≥0) : ℝ))⁻¹

private lemma integral_pow_treeAnc_eq
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x)))
    (h τ : ℝ≥0) (hh : h ≤ τ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ T, x ^ treeAnc h τ T ∂treeLaw =
      1 - (yuleScale h τ * (1 - x)) / (1 + (h : ℝ) * (yuleScale h τ * (1 - x))) := by
  classical
  let p : ℝ := yuleScale h τ
  let u : ℝ≥0 := τ - h
  let S : Set Tree := survSet u
  let f : Tree → ℝ := fun X => if X ∈ S then x else 1
  let y : ℝ := 1 - p + p * x
  have hu_nonneg : (0 : ℝ) ≤ (u : ℝ) := NNReal.coe_nonneg u
  have hp_eq : p = (1 + ((τ - h : ℝ≥0) : ℝ))⁻¹ := rfl
  have hp_pos : 0 < p := by
    rw [hp_eq]
    exact inv_pos.mpr (by linarith [NNReal.coe_nonneg (τ - h)])
  have hp_nonneg : 0 ≤ p := hp_pos.le
  have hp_le_one : p ≤ 1 := by
    rw [hp_eq]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (NNReal.coe_nonneg (τ - h)))
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [y]
      nlinarith [hx.1, hx.2]
    · dsimp [y]
      nlinarith [hx.1, hx.2]
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_survSet u) measurable_const measurable_const
  have hf_int : ∫ T, f T ∂treeLaw = y := by
    have hrealS : treeLaw.real S = p := by
      dsimp [S, u, p]
      exact treeLaw_real_survSet hF (τ - h)
    have hfun : f = fun T => 1 - (1 - x) * S.indicator (fun _ => (1 : ℝ)) T := by
      funext T
      by_cases hT : T ∈ S <;> simp [f, hT]
    rw [hfun, integral_sub (integrable_const 1)
      (((integrable_const (1 : ℝ)).indicator (measurableSet_survSet u)).const_mul (1 - x))]
    rw [integral_const_mul, integral_indicator_const _ (measurableSet_survSet u)]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [hrealS]
    dsimp [y]
    ring
  have hA_int : ∀ A : Finset (List Bool),
      ∫ T in {T : Tree | aliveAt (treeLife T) (treeSplit T) h = ↑A},
          x ^ treeAnc h τ T ∂treeLaw =
        treeLaw.real {T : Tree | aliveAt (treeLife T) (treeSplit T) h = ↑A} * y ^ A.card := by
    intro A
    have hpoint : ∀ T ∈ goodTree, aliveAt (treeLife T) (treeSplit T) h = ↑A →
        x ^ treeAnc h τ T = ∏ v : A, f (treeShift h v.1 T) := by
      intro T hT hAeq
      have hTpos : ∀ w, 0 < treeLife T w := hT.1
      have hsurv : ∀ v : List Bool,
          v ∈ ancestorsAt (treeLife T) (treeSplit T) h τ ↔
            v ∈ aliveAt (treeLife T) (treeSplit T) h ∧
              (aliveAt (treeLife (treeShift h v T)) (treeSplit (treeShift h v T)) u).Nonempty := by
        intro v
        have hsum : h + (τ - h) = τ := add_tsub_cancel_of_le hh
        rw [← hsum, mem_ancestorsAt_add_iff hTpos h (τ - h) v]
      have hanc : ancestorsAt (treeLife T) (treeSplit T) h τ =
          {v : List Bool | v ∈ ↑A ∧
            (aliveAt (treeLife (treeShift h v T)) (treeSplit (treeShift h v T)) u).Nonempty} := by
        ext v
        rw [Set.mem_ofPred_eq, hsurv v, hAeq]
        simp
      have hncard : treeAnc h τ T =
          (A.filter (fun v => (aliveAt (treeLife (treeShift h v T)) (treeSplit (treeShift h v T)) u).Nonempty)).card := by
        rw [treeAnc, hanc]
        have hset : {v : List Bool | v ∈ ↑A ∧
            (aliveAt (treeLife (treeShift h v T)) (treeSplit (treeShift h v T)) u).Nonempty} =
            ↑(A.filter fun v => (aliveAt (treeLife (treeShift h v T)) (treeSplit (treeShift h v T)) u).Nonempty) := by
          ext v
          simp
        rw [hset, Set.ncard_coe_finset]
      rw [hncard]
      have hpow : x ^ (A.filter fun v => (aliveAt (treeLife (treeShift h v T)) (treeSplit (treeShift h v T)) u).Nonempty).card =
          ∏ v ∈ A, (if (aliveAt (treeLife (treeShift h v T)) (treeSplit (treeShift h v T)) u).Nonempty then x else 1) := by
        rw [Finset.prod_ite]
        simp [Finset.prod_const]
      rw [hpow, ← Finset.prod_coe_sort A (fun v : List Bool =>
        if (aliveAt (treeLife (treeShift h v T)) (treeSplit (treeShift h v T)) u).Nonempty then x else 1)]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hvA : v.1 ∈ A := v.2
      simp [f, S, survSet, u]
    let P : Set Tree := {T : Tree | aliveAt (treeLife T) (treeSplit T) h = ↑A}
    have hP_meas : MeasurableSet[treePast h] P := measurableSet_treePast_aliveAt_eq le_rfl A
    have hP_meas' : MeasurableSet P := treePast_le h P hP_meas
    have hcongr : ∀ᵐ T ∂treeLaw, T ∈ P → x ^ treeAnc h τ T = ∏ v : A, f (treeShift h v.1 T) := by
      filter_upwards [ae_goodTree] with T hT hTP
      exact hpoint T hT hTP
    rw [setIntegral_congr_ae hP_meas' hcongr]
    have hprodint := integral_prod_shifts_past h A (E := Set.univ) MeasurableSet.univ
      (fun _ : A => f) (fun _ => hf_meas)
    have hprodint' : ∫ T in P, ∏ v : A, f (treeShift h v.1 T) ∂treeLaw =
        treeLaw.real P * ∏ v : A, ∫ T, f T ∂treeLaw := by
      simpa [P, Set.univ_inter] using hprodint
    rw [hprodint', hf_int]
    congr 1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  -- Partition over the finite alive sets at time `h`
  let P : Finset (List Bool) → Set Tree := fun A =>
    {T : Tree | aliveAt (treeLife T) (treeSplit T) h = ↑A}
  have hP_meas : ∀ A, MeasurableSet (P A) := fun A =>
    treePast_le h (P A) (measurableSet_treePast_aliveAt_eq le_rfl A)
  have hP_disj : Pairwise (Function.onFun Disjoint P) := by
    intro A B hne
    show Disjoint (P A) (P B)
    rw [Set.disjoint_left]
    intro T hTA hTB
    apply hne
    have hAB : (↑A : Set (List Bool)) = ↑B := by rw [← hTA, ← hTB]
    ext v
    exact Set.ext_iff.mp hAB v
  have hW_ae : ∀ᵐ T ∂treeLaw, T ∈ ⋃ A, P A := by
    rw [ae_iff]
    refine measure_mono_null ?_ treeLaw_goodTree_compl
    intro T hT
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, not_exists] at hT
    intro hG
    have hfin : (aliveAt (treeLife T) (treeSplit T) h).Finite := aliveAt_finite hG.2 h
    exact hT hfin.toFinset (by
      change aliveAt (treeLife T) (treeSplit T) h = ↑hfin.toFinset
      exact hfin.coe_toFinset.symm)
  have hmeas_pow : Measurable fun T : Tree => x ^ treeAnc h τ T :=
    (measurable_of_countable (fun n : ℕ => x ^ n)).comp (measurable_treeAnc h τ)
  have hmeas_powR : Measurable fun T : Tree => y ^ treePopAnc h T :=
    (measurable_of_countable (fun n : ℕ => y ^ n)).comp (measurable_treePopAnc h)
  have hfiL : IntegrableOn (fun T : Tree => x ^ treeAnc h τ T) (⋃ A, P A) treeLaw := by
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hW_ae]
    refine Integrable.of_bound hmeas_pow.aestronglyMeasurable 1 (ae_of_all _ fun T => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact pow_le_one₀ hx.1 hx.2
  have hfiR : IntegrableOn (fun T : Tree => y ^ treePopAnc h T) (⋃ A, P A) treeLaw := by
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hW_ae]
    refine Integrable.of_bound hmeas_powR.aestronglyMeasurable 1 (ae_of_all _ fun T => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg hy_mem.1 _)]
    exact pow_le_one₀ hy_mem.1 hy_mem.2
  have hL : ∫ T, x ^ treeAnc h τ T ∂treeLaw =
      ∑' A : Finset (List Bool), treeLaw.real (P A) * y ^ A.card := by
    calc ∫ T, x ^ treeAnc h τ T ∂treeLaw
        = ∫ T in ⋃ A, P A, x ^ treeAnc h τ T ∂treeLaw := by
            rw [Measure.restrict_eq_self_of_ae_mem hW_ae]
      _ = ∑' A : Finset (List Bool), ∫ T in P A, x ^ treeAnc h τ T ∂treeLaw :=
            integral_iUnion hP_meas hP_disj hfiL
      _ = ∑' A : Finset (List Bool), treeLaw.real (P A) * y ^ A.card := by
            exact tsum_congr fun A => hA_int A
  have hR : ∫ T, y ^ treePopAnc h T ∂treeLaw =
      ∑' A : Finset (List Bool), treeLaw.real (P A) * y ^ A.card := by
    calc ∫ T, y ^ treePopAnc h T ∂treeLaw
        = ∫ T in ⋃ A, P A, y ^ treePopAnc h T ∂treeLaw := by
            rw [Measure.restrict_eq_self_of_ae_mem hW_ae]
      _ = ∑' A : Finset (List Bool), ∫ T in P A, y ^ treePopAnc h T ∂treeLaw :=
            integral_iUnion hP_meas hP_disj hfiR
      _ = ∑' A : Finset (List Bool), treeLaw.real (P A) * y ^ A.card := by
            refine tsum_congr fun A => ?_
            have hconst : ∀ T ∈ P A, y ^ treePopAnc h T = y ^ A.card := by
              intro T hT
              rw [treePopAnc, hT, Set.ncard_coe_finset]
            rw [setIntegral_congr_fun (hP_meas A) (fun T hT => hconst T hT)]
            rw [setIntegral_const, smul_eq_mul]
  rw [hL, ← hR]
  simp only [treePopAnc]
  rw [hF h y hy_mem]
  have h1y : 1 - y = p * (1 - x) := by dsimp [y]; ring
  rw [h1y]

/-! ### Ancestors, survival and slices at time `s` -/

private lemma measurableSet_mem_ancestorsAt_anc (s t : ℝ≥0) (u : List Bool) :
    MeasurableSet {T : Tree | u ∈ ancestorsAt (treeLife T) (treeSplit T) s t} := by
  have h1 : {T : Tree | u ∈ ancestorsAt (treeLife T) (treeSplit T) s t} =
      {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) s} ∩
        ⋃ v : List Bool, {T : Tree | v ∈ aliveAt (treeLife T) (treeSplit T) t ∧ u <+: v} := by
    ext T
    simp only [ancestorsAt, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
  rw [h1]
  refine (measurableSet_mem_aliveAt s u).inter ?_
  refine MeasurableSet.iUnion fun v => ?_
  by_cases h : u <+: v
  · have hset : {T : Tree | v ∈ aliveAt (treeLife T) (treeSplit T) t ∧ u <+: v} =
        {T : Tree | v ∈ aliveAt (treeLife T) (treeSplit T) t} := by
      ext T; simp [h]
    rw [hset]; exact measurableSet_mem_aliveAt t v
  · have hset : {T : Tree | v ∈ aliveAt (treeLife T) (treeSplit T) t ∧ u <+: v} = ∅ := by
      ext T; simp [h]
    rw [hset]; exact MeasurableSet.empty

private lemma measurableSet_ancestorsAt_eq_anc (s t : ℝ≥0) (S : Finset (List Bool)) :
    MeasurableSet {T : Tree | ancestorsAt (treeLife T) (treeSplit T) s t = ↑S} := by
  have heq : {T : Tree | ancestorsAt (treeLife T) (treeSplit T) s t = ↑S} =
      ⋂ u : List Bool, {T : Tree | u ∈ ancestorsAt (treeLife T) (treeSplit T) s t ↔ u ∈ S} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hT u; rw [hT]; simp
    · intro h; exact Set.ext fun u => h u
  rw [heq]
  refine MeasurableSet.iInter fun u => ?_
  by_cases hu : u ∈ S
  · have hset : {T : Tree | u ∈ ancestorsAt (treeLife T) (treeSplit T) s t ↔ u ∈ S} =
        {T : Tree | u ∈ ancestorsAt (treeLife T) (treeSplit T) s t} := by
      ext T; simp [hu]
    rw [hset]; exact measurableSet_mem_ancestorsAt_anc s t u
  · have hset : {T : Tree | u ∈ ancestorsAt (treeLife T) (treeSplit T) s t ↔ u ∈ S} =
        {T : Tree | u ∈ ancestorsAt (treeLife T) (treeSplit T) s t}ᶜ := by
      ext T; simp [hu]
    rw [hset]; exact (measurableSet_mem_ancestorsAt_anc s t u).compl

private lemma treeAnc_eq_zero_iff_not_surv {T : Tree} (hT : T ∈ goodTree) {h τ : ℝ≥0}
    (hh : h ≤ τ) : treeAnc h τ T = 0 ↔ T ∉ survSet τ := by
  have hpos : ∀ u, 0 < treeLife T u := hT.1
  have hfin : (aliveAt (treeLife T) (treeSplit T) h).Finite := aliveAt_finite hT.2 h
  have hancfin : (ancestorsAt (treeLife T) (treeSplit T) h τ).Finite :=
    hfin.subset fun u hu => hu.1
  constructor
  · intro h0 hsurv
    rw [survSet, Set.mem_ofPred_eq, Set.Nonempty] at hsurv
    obtain ⟨z, hz⟩ := hsurv
    obtain ⟨v, hv, hvz⟩ := exists_prefix_aliveAt hpos hh hz
    have hvanc : v ∈ ancestorsAt (treeLife T) (treeSplit T) h τ := ⟨hv, z, hz, hvz⟩
    have hposn : 0 < treeAnc h τ T := (Set.ncard_pos hancfin).mpr ⟨v, hvanc⟩
    omega
  · intro hns
    rw [treeAnc, Set.ncard_eq_zero hancfin]
    ext u
    constructor
    · rintro ⟨_, z, hz, _⟩
      exact absurd (show T ∈ survSet τ from ⟨z, hz⟩) hns
    · intro hu; simp at hu

/-- The conditional generating function `φ h τ x` of `Z_h^τ` given survival at time `τ`. -/
private noncomputable def phi (h τ : ℝ≥0) (x : ℝ) : ℝ :=
  x / (1 + (h : ℝ) * (yuleScale h τ * (1 - x)))

private lemma phi_mem_Icc {h τ : ℝ≥0} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    phi h τ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hp0 : 0 ≤ yuleScale h τ := by
    rw [show yuleScale h τ = (1 + ((τ - h : ℝ≥0) : ℝ))⁻¹ from rfl]
    exact inv_nonneg.mpr (by positivity)
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hden : (0 : ℝ) < 1 + (h : ℝ) * (yuleScale h τ * (1 - x)) := by
    have hnonneg : 0 ≤ (h : ℝ) * yuleScale h τ * (1 - x) := by
      have := NNReal.coe_nonneg h
      positivity
    linarith
  constructor
  · dsimp [phi]
    positivity
  · dsimp [phi]
    rw [div_le_one hden]
    have hnonneg : 0 ≤ (h : ℝ) * yuleScale h τ * (1 - x) := by
      have := NNReal.coe_nonneg h
      positivity
    linarith

private lemma surv_algebra (h τ : ℝ≥0) (hh : h ≤ τ) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - yuleScale h τ * (1 - x) / (1 + (h : ℝ) * (yuleScale h τ * (1 - x))) -
        (1 - (1 + (τ : ℝ))⁻¹) =
      (1 + (τ : ℝ))⁻¹ * phi h τ x := by
  have hcast : ((τ - h : ℝ≥0) : ℝ) = (τ : ℝ) - (h : ℝ) := NNReal.coe_sub hh
  have hab' : (h : ℝ) ≤ (τ : ℝ) := NNReal.coe_le_coe.mpr hh
  have hτ0 : (0 : ℝ) ≤ (τ : ℝ) := NNReal.coe_nonneg τ
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := NNReal.coe_nonneg h
  have hq0 : (1 : ℝ) + ((τ : ℝ) - (h : ℝ)) ≠ 0 := by linarith
  have hr0 : (1 : ℝ) + (τ : ℝ) ≠ 0 := by linarith
  have hpdef : yuleScale h τ = (1 + ((τ : ℝ) - (h : ℝ)))⁻¹ := by
    dsimp [yuleScale]; rw [hcast]
  have hden : (1 : ℝ) + (h : ℝ) * (yuleScale h τ * (1 - x)) ≠ 0 := by
    rw [hpdef]
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    have h1 : (0 : ℝ) < 1 + ((τ : ℝ) - (h : ℝ)) := by linarith
    have h2 : 0 ≤ (h : ℝ) * (1 + ((τ : ℝ) - (h : ℝ)))⁻¹ := by positivity
    have h3 : 0 ≤ (h : ℝ) * (1 + ((τ : ℝ) - (h : ℝ)))⁻¹ * (1 - x) := by positivity
    linarith
  have hlin0 : (1 : ℝ) - x * (h : ℝ) + (τ : ℝ) ≠ 0 := by
    have : (h : ℝ) * x ≤ (τ : ℝ) := by
      calc (h : ℝ) * x ≤ (h : ℝ) * 1 := by nlinarith [hx.1, hx.2]
        _ = (h : ℝ) := by ring
        _ ≤ (τ : ℝ) := hab'
    nlinarith
  dsimp [phi]
  rw [hpdef]
  field_simp [hden, hlin0, hr0, hq0]
  ring_nf
  field_simp [hlin0]
  ring

private lemma integral_surv_pow_treeAnc
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x)))
    {h τ : ℝ≥0} (hh : h ≤ τ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ T in survSet τ, x ^ treeAnc h τ T ∂treeLaw =
      treeLaw.real (survSet τ) * phi h τ x := by
  classical
  have hS := measurableSet_survSet τ
  have hmeas : Measurable fun T : Tree => x ^ treeAnc h τ T :=
    (measurable_of_countable (fun n : ℕ => x ^ n)).comp (measurable_treeAnc h τ)
  have hint : Integrable (fun T : Tree => x ^ treeAnc h τ T) treeLaw := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun T => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact pow_le_one₀ hx.1 hx.2
  have hSc : ∫ T in (survSet τ)ᶜ, x ^ treeAnc h τ T ∂treeLaw =
      treeLaw.real (survSet τ)ᶜ := by
    have hcongr : ∀ᵐ T ∂treeLaw, T ∈ (survSet τ)ᶜ → x ^ treeAnc h τ T = 1 := by
      filter_upwards [ae_goodTree] with T hT hTsc
      have hz : treeAnc h τ T = 0 :=
        (treeAnc_eq_zero_iff_not_surv hT hh).mpr (by simpa using hTsc)
      rw [hz, pow_zero]
    rw [setIntegral_congr_ae hS.compl hcongr, setIntegral_const, smul_eq_mul, mul_one]
  have hsplit := integral_add_compl hS hint
  rw [hSc, integral_pow_treeAnc_eq hF h τ hh x hx] at hsplit
  have hSreal : treeLaw.real (survSet τ) = (1 + (τ : ℝ))⁻¹ := treeLaw_real_survSet hF τ
  have hcompl : treeLaw.real (survSet τ)ᶜ = 1 - (1 + (τ : ℝ))⁻¹ := by
    have := measureReal_compl (μ := treeLaw) hS
    rw [probReal_univ, hSreal] at this
    exact this
  rw [hcompl] at hsplit
  have hmain : ∫ T in survSet τ, x ^ treeAnc h τ T ∂treeLaw =
      1 - yuleScale h τ * (1 - x) / (1 + (h : ℝ) * (yuleScale h τ * (1 - x))) -
        (1 - (1 + (τ : ℝ))⁻¹) := by linarith
  rw [hmain, surv_algebra h τ hh x hx, hSreal]

private lemma treeAnc_add_sum_good {T : Tree} (hT : T ∈ goodTree) {s h τ : ℝ≥0} (hh : h ≤ τ)
    {A : Finset (List Bool)} (hA : aliveAt (treeLife T) (treeSplit T) s = ↑A) :
    treeAnc (s + h) (s + τ) T = ∑ v ∈ A, treeAnc h τ (treeShift s v T) := by
  rw [treeAnc_add_sum_anc hT.1 hT.2 hh]
  have hfin_eq : (aliveAt_finite hT.2 s).toFinset = A := by
    apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset, hA]
  rw [hfin_eq]

private def sliceSet (s t : ℝ≥0) (A S : Finset (List Bool)) : Set Tree :=
  {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A ∧
    ancestorsAt (treeLife T) (treeSplit T) s t = ↑S}

private lemma measurableSet_sliceSet (s t : ℝ≥0) (A S : Finset (List Bool)) :
    MeasurableSet (sliceSet s t A S) :=
  (treePast_le s _ (measurableSet_treePast_aliveAt_eq le_rfl A)).inter
    (measurableSet_ancestorsAt_eq_anc s t S)

private lemma treeLaw_real_slice
    (t : ℝ≥0) {s : ℝ≥0} (hst : s ≤ t)
    (A S : Finset (List Bool)) (hSA : S ⊆ A)
    {E : Set Tree} (hE : MeasurableSet[treePast s] E) :
    treeLaw.real (E ∩ sliceSet s t A S) =
      treeLaw.real (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A}) *
        (treeLaw.real (survSet (t - s))) ^ S.card *
          (1 - treeLaw.real (survSet (t - s))) ^ (A.card - S.card) := by
  classical
  let τ : ℝ≥0 := t - s
  let p_enn : ℝ≥0∞ := treeLaw (survSet τ)
  let B : List Bool → Set Tree := fun v => if v ∈ S then survSet τ else (survSet τ)ᶜ
  have hB : ∀ v ∈ A, MeasurableSet (B v) := by
    intro v _
    dsimp [B]
    split_ifs
    · exact measurableSet_survSet τ
    · exact (measurableSet_survSet τ).compl
  have hA_meas : MeasurableSet[treePast s] {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A} :=
    measurableSet_treePast_aliveAt_eq le_rfl A
  have hE1 : MeasurableSet[treePast s] (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A}) :=
    hE.inter hA_meas
  -- a.e. identification with the survivor event
  have key : ∀ᵐ T ∂treeLaw, T ∈ E ∩ sliceSet s t A S ↔
      T ∈ E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A} ∩
        ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v} := by
    filter_upwards [ae_goodTree] with T hT
    have hsum : s + (t - s) = t := add_tsub_cancel_of_le hst
    have hsurv : ∀ v : List Bool,
        v ∈ ancestorsAt (treeLife T) (treeSplit T) s t ↔
          v ∈ aliveAt (treeLife T) (treeSplit T) s ∧
            (aliveAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) (t - s)).Nonempty := by
      intro v
      have h := mem_ancestorsAt_add_iff hT.1 s (t - s) v
      rw [show s + (t - s) = t from add_tsub_cancel_of_le hst] at h
      exact h
    constructor
    · rintro ⟨hE', hAlive, hAnc⟩
      refine ⟨⟨hE', hAlive⟩, ?_⟩
      simp only [Set.mem_iInter]
      intro v hvA
      have hiff : v ∈ S ↔ (aliveAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) (t - s)).Nonempty := by
        have hmemS : v ∈ S ↔ v ∈ ancestorsAt (treeLife T) (treeSplit T) s t := by
          rw [hAnc]; simp
        rw [hmemS, hsurv v, hAlive]
        simp [hvA]
      dsimp [B]
      by_cases hvS : v ∈ S
      · rw [ite_eq_left hvS]
        exact hiff.mp hvS
      · rw [ite_eq_right hvS]
        intro hcon
        exact hvS (hiff.mpr hcon)
    · rintro ⟨⟨hE', hAlive⟩, hBv⟩
      simp only [Set.mem_iInter] at hBv
      refine ⟨hE', hAlive, ?_⟩
      ext v
      rw [hsurv v, hAlive]
      by_cases hvA : v ∈ A
      · have hmem : treeShift s v T ∈ B v := hBv v hvA
        dsimp [B] at hmem
        by_cases hvS : v ∈ S
        · rw [ite_eq_left hvS] at hmem
          dsimp [survSet] at hmem
          simpa [τ, hvA, hvS] using hmem
        · rw [ite_eq_right hvS] at hmem
          dsimp [survSet] at hmem
          simpa [τ, hvA, hvS] using hmem
      · have hvS : v ∉ S := fun h => hvA (hSA h)
        simp [hvA, hvS]
  have hEq_meas : treeLaw (E ∩ sliceSet s t A S) =
      treeLaw (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A} ∩
        ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v}) := by
    apply measure_congr
    filter_upwards [key] with T hT
    exact propext hT
  rw [Measure.real_def, hEq_meas]
  have hpis := treeLaw_past_inter_shifts s A hE hB
  have hslice_eq : E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A} ∩
      ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v} =
      E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A} ∩
        ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v} := rfl
  rw [hslice_eq, hpis]
  -- the product computation
  have hBval : ∀ v ∈ A, treeLaw (B v) = if v ∈ S then p_enn else 1 - p_enn := by
    intro v _
    dsimp [B, p_enn]
    by_cases hvS : v ∈ S
    · rw [ite_eq_left hvS, ite_eq_left hvS]
    · rw [ite_eq_right hvS, ite_eq_right hvS]
      rw [measure_compl (measurableSet_survSet τ) (measure_ne_top treeLaw _), measure_univ]
  have hprod : ∏ v ∈ A, treeLaw (B v) =
      p_enn ^ S.card * (1 - p_enn) ^ (A.card - S.card) := by
    rw [Finset.prod_congr rfl hBval]
    rw [Finset.prod_ite]
    have hfilter1 : A.filter (fun v => v ∈ S) = S := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hSA h, h⟩⟩
    have hfilter2 : A.filter (fun v => ¬ v ∈ S) = A \ S := by
      ext v; simp [Finset.mem_sdiff]
    rw [hfilter1, hfilter2, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset hSA]
  rw [hprod]
  -- convert ENNReal equality to toReal
  have hE1_ne_top : treeLaw (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A}) ≠ ⊤ :=
    measure_ne_top treeLaw _
  have hp_le : p_enn ≤ 1 := by
    dsimp [p_enn]
    simpa using (measure_mono (μ := treeLaw) (Set.subset_univ (survSet τ)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le hp_le ENNReal.one_ne_top, ENNReal.toReal_one]
  have hps : p_enn.toReal = treeLaw.real (survSet τ) := by rw [Measure.real_def]
  rw [hps]
  dsimp [τ]
  rw [← Measure.real_def]
  ring

private lemma slice_integral_identity
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x)))
    (t : ℝ≥0) {s s' : ℝ≥0} (hss' : s ≤ s') (hs't : s' ≤ t)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (A S : Finset (List Bool))
    {E : Set Tree} (hE : MeasurableSet[treePast s] E) :
    ∫ T in E ∩ sliceSet s t A S, x ^ treeAnc s' t T ∂treeLaw =
      ∫ T in E ∩ sliceSet s t A S, (phi (s' - s) (t - s) x) ^ treeAnc s t T ∂treeLaw := by
  classical
  let h : ℝ≥0 := s' - s
  let τ : ℝ≥0 := t - s
  have hst : s ≤ t := le_trans hss' hs't
  have hs'h : h ≤ τ := tsub_le_tsub_right hs't s
  have hsh : s + h = s' := add_tsub_cancel_of_le hss'
  have hsτ : s + τ = t := add_tsub_cancel_of_le hst
  by_cases hSA : S ⊆ A
  · let E1 : Set Tree := E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A}
    have hA_tp : MeasurableSet[treePast s]
        {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A} :=
      measurableSet_treePast_aliveAt_eq le_rfl A
    have hE1_meas : MeasurableSet E1 := treePast_le s E1 (hE.inter hA_tp)
    have hSlice_meas : MeasurableSet (sliceSet s t A S) := measurableSet_sliceSet s t A S
    have hP_meas : MeasurableSet (E ∩ sliceSet s t A S) :=
      (treePast_le s E hE).inter hSlice_meas
    let p_surv : ℝ := treeLaw.real (survSet τ)
    let φ : ℝ := phi h τ x
    have hp_eq : p_surv = (1 + (τ : ℝ))⁻¹ := treeLaw_real_survSet hF τ
    let g : A → Tree → ℝ := fun v X =>
      if v.1 ∈ S then (if X ∈ survSet τ then x ^ treeAnc h τ X else 0)
      else (if X ∈ survSet τ then 0 else 1)
    have hpow_meas : Measurable fun X : Tree => x ^ treeAnc h τ X :=
      (measurable_of_countable (fun n : ℕ => x ^ n)).comp (measurable_treeAnc h τ)
    have hg_meas : ∀ v : A, Measurable (g v) := by
      intro v
      have hfun : g v = fun X : Tree =>
          if v.1 ∈ S then (if X ∈ survSet τ then x ^ treeAnc h τ X else 0)
          else (if X ∈ survSet τ then 0 else 1) := rfl
      rw [hfun]
      by_cases hvS : v.1 ∈ S
      · have h1 : (fun X : Tree => if v.1 ∈ S then (if X ∈ survSet τ then x ^ treeAnc h τ X else 0)
            else (if X ∈ survSet τ then 0 else 1)) =
            (fun X : Tree => if X ∈ survSet τ then x ^ treeAnc h τ X else 0) := by
          funext X; exact ite_eq_left hvS
        rw [h1]
        exact Measurable.ite (measurableSet_survSet τ) hpow_meas measurable_const
      · have h1 : (fun X : Tree => if v.1 ∈ S then (if X ∈ survSet τ then x ^ treeAnc h τ X else 0)
            else (if X ∈ survSet τ then 0 else 1)) =
            (fun X : Tree => if X ∈ survSet τ then 0 else 1) := by
          funext X; exact ite_eq_right hvS
        rw [h1]
        exact Measurable.ite (measurableSet_survSet τ) measurable_const measurable_const
    have hsurv_v : ∀ T ∈ goodTree, aliveAt (treeLife T) (treeSplit T) s = ↑A →
        ancestorsAt (treeLife T) (treeSplit T) s t = ↑S → ∀ v : A,
          treeShift s v.1 T ∈ survSet τ ↔ v.1 ∈ S := by
      intro T hT hAlive hAnc v
      have hm := mem_ancestorsAt_add_iff hT.1 s τ v.1
      rw [show s + τ = t from hsτ] at hm
      have hvAlive : v.1 ∈ aliveAt (treeLife T) (treeSplit T) s := by
        rw [hAlive]; exact v.2
      rw [survSet, Set.mem_ofPred_eq]
      constructor
      · intro hnon
        have hvanc : v.1 ∈ ancestorsAt (treeLife T) (treeSplit T) s t :=
          hm.mpr ⟨hvAlive, hnon⟩
        rwa [hAnc] at hvanc
      · intro hvS
        have hvanc : v.1 ∈ ancestorsAt (treeLife T) (treeSplit T) s t := by
          rw [hAnc]; exact hvS
        exact (hm.mp hvanc).2
    have hpoint_slice : ∀ T ∈ goodTree, T ∈ E ∩ sliceSet s t A S →
        x ^ treeAnc s' t T = ∏ v : A, g v (treeShift s v.1 T) := by
      intro T hT hTP
      have hTE : T ∈ E := hTP.1
      have hAlive : aliveAt (treeLife T) (treeSplit T) s = ↑A := hTP.2.1
      have hAnc : ancestorsAt (treeLife T) (treeSplit T) s t = ↑S := hTP.2.2
      have hsum := treeAnc_add_sum_good (T := T) hT hs'h hAlive
      rw [show s + h = s' from hsh, show s + τ = t from hsτ] at hsum
      rw [hsum, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_coe_sort A (fun v : List Bool => x ^ treeAnc h τ (treeShift s v T))]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hsv := hsurv_v T hT hAlive hAnc v
      dsimp [g]
      by_cases hvS : v.1 ∈ S
      · rw [ite_eq_left hvS, ite_eq_left (hsv.mpr hvS)]
      · rw [ite_eq_right hvS]
        have hns : treeShift s v.1 T ∉ survSet τ := fun hc => hvS (hsv.mp hc)
        rw [ite_eq_right hns]
        have hzero : treeAnc h τ (treeShift s v.1 T) = 0 := by
          have hempty : ancestorsAt (treeLife (treeShift s v.1 T))
              (treeSplit (treeShift s v.1 T)) h τ = ∅ := by
            ext u
            simp only [ancestorsAt, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_exists, not_and]
            intro _ z hz _
            exact hns ⟨z, hz⟩
          rw [treeAnc, hempty, Set.ncard_empty]
        rw [hzero, pow_zero]
    have hpoint_prod : ∀ᵐ T ∂treeLaw, T ∈ E1 →
        ∏ v : A, g v (treeShift s v.1 T) =
          (sliceSet s t A S).indicator (fun T => x ^ treeAnc s' t T) T := by
      filter_upwards [ae_goodTree] with T hT hTE1
      have hTE : T ∈ E := hTE1.1
      have hAlive : aliveAt (treeLife T) (treeSplit T) s = ↑A := hTE1.2
      by_cases hAnc : ancestorsAt (treeLife T) (treeSplit T) s t = ↑S
      · have hTS : T ∈ sliceSet s t A S := ⟨hAlive, hAnc⟩
        rw [Set.indicator_of_mem hTS]
        exact (hpoint_slice T hT ⟨hTE, hAlive, hAnc⟩).symm
      · have hTnot : T ∉ sliceSet s t A S := fun hc => hAnc hc.2
        rw [Set.indicator_of_notMem hTnot]
        by_contra hne
        have hne' : (∏ v : A, g v (treeShift s v.1 T)) ≠ 0 := hne
        rw [Finset.prod_ne_zero_iff] at hne'
        apply hAnc
        ext v
        have hm := mem_ancestorsAt_add_iff hT.1 s τ v
        rw [show s + τ = t from hsτ] at hm
        by_cases hvA : v ∈ A
        · have hvAlive : v ∈ aliveAt (treeLife T) (treeSplit T) s := by
            rw [hAlive]; exact hvA
          have hne_v := hne' ⟨v, hvA⟩ (Finset.mem_univ _)
          have hgb : g ⟨v, hvA⟩ (treeShift s v T) ≠ 0 := hne_v
          dsimp [g] at hgb
          rw [hm]
          constructor
          · rintro ⟨_, hnon⟩
            by_cases hvS : v ∈ S
            · exact hvS
            · exfalso
              rw [ite_eq_right hvS] at hgb
              have hmem : treeShift s v T ∈ survSet τ := hnon
              rw [ite_eq_left hmem] at hgb
              exact hgb rfl
          · intro hvS
            refine ⟨hvAlive, ?_⟩
            by_cases hnon : (aliveAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) τ).Nonempty
            · exact hnon
            · exfalso
              have hvS' : v ∈ S := by simpa using hvS
              rw [ite_eq_left hvS'] at hgb
              have hmem : ¬ (treeShift s v T ∈ survSet τ) :=
                fun hc => hnon (by simpa [survSet] using hc)
              rw [ite_eq_right hmem] at hgb
              exact hgb rfl
        · have hvAnc : v ∉ ancestorsAt (treeLife T) (treeSplit T) s t := by
            intro hc
            apply hvA
            rw [← Finset.mem_coe, ← hAlive]
            exact hc.1
          have hvS : v ∉ S := fun hc => hvA (hSA hc)
          rw [hm]
          constructor
          · rintro ⟨h1, _⟩
            have hA : v ∈ A := by rw [← Finset.mem_coe, ← hAlive]; exact h1
            exact (hvA hA).elim
          · intro hvS'
            exact (hvS (by simpa using hvS')).elim
    have hint_g : ∀ v : A,
        ∫ X, g v X ∂treeLaw = if v.1 ∈ S then p_surv * φ else 1 - p_surv := by
      intro v
      by_cases hvS : v.1 ∈ S
      · rw [ite_eq_left hvS]
        have hfun : g v = (survSet τ).indicator (fun X => x ^ treeAnc h τ X) := by
          funext X
          dsimp [g]
          rw [ite_eq_left hvS]
          by_cases hX : X ∈ survSet τ <;> simp [hX]
        rw [hfun, integral_indicator (measurableSet_survSet τ)]
        dsimp [p_surv, φ]
        exact integral_surv_pow_treeAnc hF hs'h hx
      · rw [ite_eq_right hvS]
        have hfun : g v = (survSet τ)ᶜ.indicator (fun _ => (1 : ℝ)) := by
          funext X
          dsimp [g]
          rw [ite_eq_right hvS]
          by_cases hX : X ∈ survSet τ <;> simp [hX]
        rw [hfun, integral_indicator_const _ (measurableSet_survSet τ).compl,
          smul_eq_mul, mul_one]
        have hcompl : treeLaw.real (survSet τ)ᶜ = 1 - p_surv := by
          have h := measureReal_compl (μ := treeLaw) (measurableSet_survSet τ)
          rw [probReal_univ] at h
          dsimp [p_surv]
          linarith
        exact hcompl
    have hprod_g : ∏ v : A, ∫ X, g v X ∂treeLaw =
        (p_surv * φ) ^ S.card * (1 - p_surv) ^ (A.card - S.card) := by
      let hFnc : List Bool → ℝ := fun v => if v ∈ S then p_surv * φ else 1 - p_surv
      have h1 : ∀ v : A, (∫ X, g v X ∂treeLaw) = hFnc v.1 := by
        intro v
        dsimp [hFnc]
        exact hint_g v
      rw [Finset.prod_congr rfl fun v _ => h1 v]
      rw [Finset.prod_coe_sort A hFnc]
      rw [Finset.prod_ite]
      have hf1 : A.filter (fun v => v ∈ S) = S := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hSA h, h⟩⟩
      have hf2 : A.filter (fun v => ¬ v ∈ S) = A \ S := by
        ext v; simp [Finset.mem_sdiff]
      rw [hf1, hf2, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hSA]
    have hIntLeft : ∫ T in E ∩ sliceSet s t A S, x ^ treeAnc s' t T ∂treeLaw =
        treeLaw.real E1 * ∏ v : A, ∫ X, g v X ∂treeLaw := by
      have h1 : ∫ T in E1, ∏ v : A, g v (treeShift s v.1 T) ∂treeLaw =
          ∫ T in E1, (sliceSet s t A S).indicator (fun T => x ^ treeAnc s' t T) T ∂treeLaw :=
        setIntegral_congr_ae hE1_meas hpoint_prod
      have h2 : ∫ T in E1, (sliceSet s t A S).indicator (fun T => x ^ treeAnc s' t T) T ∂treeLaw =
          ∫ T in E ∩ sliceSet s t A S, x ^ treeAnc s' t T ∂treeLaw := by
        rw [setIntegral_indicator hSlice_meas]
        have hset : E1 ∩ sliceSet s t A S = E ∩ sliceSet s t A S := by
          ext T
          simp [E1, sliceSet, and_assoc]
        rw [hset]
      have h3 : ∫ T in E1, ∏ v : A, g v (treeShift s v.1 T) ∂treeLaw =
          treeLaw.real E1 * ∏ v : A, ∫ X, g v X ∂treeLaw := by
        simpa [E1, Set.univ_inter] using integral_prod_shifts_past s A hE g hg_meas
      rw [← h2, ← h1, h3]
    have hIntRight : ∫ T in E ∩ sliceSet s t A S, φ ^ treeAnc s t T ∂treeLaw =
        treeLaw.real (E ∩ sliceSet s t A S) * φ ^ S.card := by
      have hconst : ∀ T ∈ E ∩ sliceSet s t A S, φ ^ treeAnc s t T = φ ^ S.card := by
        intro T hT
        have hAnc : ancestorsAt (treeLife T) (treeSplit T) s t = ↑S := hT.2.2
        rw [treeAnc, hAnc, Set.ncard_coe_finset]
      rw [setIntegral_congr_fun hP_meas hconst, setIntegral_const, smul_eq_mul]
    have hφeq : φ = phi (s' - s) (t - s) x := rfl
    rw [hφeq] at hIntRight
    rw [hIntLeft, hIntRight, treeLaw_real_slice t hst A S hSA hE]
    have hE1real : treeLaw.real E1 =
        treeLaw.real (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑A}) := rfl
    rw [hE1real, hprod_g]
    have hp_r : p_surv = treeLaw.real (survSet (t - s)) := rfl
    have hφ_r : φ = phi (s' - s) (t - s) x := rfl
    rw [hp_r, hφ_r, mul_pow]
    ring
  · have hempty : sliceSet s t A S = ∅ := by
      ext T
      simp only [sliceSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hAlive hAnc
      apply hSA
      intro v hvS
      have hv : v ∈ ancestorsAt (treeLife T) (treeSplit T) s t := by rw [hAnc]; exact hvS
      have hvA : v ∈ aliveAt (treeLife T) (treeSplit T) s := hv.1
      rwa [hAlive] at hvA
    rw [hempty, Set.inter_empty]
    simp

/-! ### Step 1: events of the past of the ancestral process -/

private lemma inter_compl_inter_eq_of_inter_eq_anc {α : Type*} {A B C : Set α}
    (h : A ∩ C = B ∩ C) : Aᶜ ∩ C = Bᶜ ∩ C := by
  ext x
  constructor
  · rintro ⟨hxA, hxC⟩
    refine ⟨fun hxB => hxA ?_, hxC⟩
    have hx : x ∈ B ∩ C := ⟨hxB, hxC⟩
    rw [← h] at hx
    exact hx.1
  · rintro ⟨hxB, hxC⟩
    refine ⟨fun hxA => hxB ?_, hxC⟩
    have hx : x ∈ A ∩ C := ⟨hxA, hxC⟩
    rw [h] at hx
    exact hx.1

@[instance_reducible] private def ancPastSpace (s t : ℝ≥0) : MeasurableSpace Tree where
  MeasurableSet' E := MeasurableSet E ∧ ∀ A S : Finset (List Bool), ∃ E' : Set Tree,
    MeasurableSet[treePast s] E' ∧
      E ∩ sliceSet s t A S ∩ goodTree = E' ∩ sliceSet s t A S ∩ goodTree
  measurableSet_empty := ⟨MeasurableSet.empty, fun A S => ⟨∅, (treePast s).measurableSet_empty, by simp⟩⟩
  measurableSet_compl := by
    rintro E ⟨hE, hprop⟩
    refine ⟨hE.compl, fun A S => ?_⟩
    obtain ⟨E', hE', hEq⟩ := hprop A S
    refine ⟨E'ᶜ, (treePast s).measurableSet_compl E' hE', ?_⟩
    rw [Set.inter_assoc, Set.inter_assoc] at hEq ⊢
    exact inter_compl_inter_eq_of_inter_eq_anc hEq
  measurableSet_iUnion := by
    intro f hf
    have hmeas : ∀ i, MeasurableSet (f i) := fun i => (hf i).1
    refine ⟨MeasurableSet.iUnion hmeas, fun A S => ?_⟩
    choose E' hE' hEq using fun i => (hf i).2 A S
    refine ⟨⋃ i, E' i, MeasurableSet.iUnion hE', ?_⟩
    ext x
    constructor
    · rintro ⟨⟨hU, hxS⟩, hxG⟩
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hU
      have hmem : x ∈ f i ∩ sliceSet s t A S ∩ goodTree := ⟨⟨hxi, hxS⟩, hxG⟩
      rw [hEq i] at hmem
      exact ⟨⟨Set.mem_iUnion.mpr ⟨i, hmem.1.1⟩, hmem.1.2⟩, hmem.2⟩
    · rintro ⟨⟨hU, hxS⟩, hxG⟩
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hU
      have hmem : x ∈ E' i ∩ sliceSet s t A S ∩ goodTree := ⟨⟨hxi, hxS⟩, hxG⟩
      rw [← hEq i] at hmem
      exact ⟨⟨Set.mem_iUnion.mpr ⟨i, hmem.1.1⟩, hmem.1.2⟩, hmem.2⟩

private lemma mem_prefix_finset_anc {S : Finset (List Bool)} {u : List Bool} :
    u ∈ S.biUnion (fun v => (Finset.range (v.length + 1)).image (fun k => v.take k)) ↔
      ∃ v ∈ S, u <+: v := by
  constructor
  · intro hu
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hu
    obtain ⟨v, hv, k, _, rfl⟩ := hu
    exact ⟨v, hv, List.take_prefix k v⟩
  · rintro ⟨v, hv, huv⟩
    rw [List.prefix_iff_eq_take] at huv
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    refine ⟨v, hv, u.length, ?_, huv.symm⟩
    have hlen : u.length ≤ v.length := by
      rw [huv]
      simp
    omega

private lemma measurable_set_inter_finset_anc (U : Finset (List Bool)) :
    Measurable fun s : Set (List Bool) => s ∩ (↑U : Set (List Bool)) := by
  rw [measurable_set_iff]
  intro u
  by_cases hu : u ∈ U
  · have hfun : (fun s : Set (List Bool) => u ∈ s ∩ (↑U : Set (List Bool))) =
        fun s => u ∈ s := by
      funext s; simp [hu]
    rw [hfun]
    exact measurable_set_mem u
  · have hfun : (fun s : Set (List Bool) => u ∈ s ∩ (↑U : Set (List Bool))) =
        fun _ => False := by
      funext s; simp [hu]
    rw [hfun]
    exact measurable_const

private lemma measurable_treeSet_treePast_anc (r : ℝ≥0) :
    @Measurable Tree (Set (List Bool)) (treePast r) _
      (fun T : Tree => aliveAt (treeLife T) (treeSplit T) r) := by
  refine (@measurable_set_iff (List Bool) Tree (treePast r)
    (fun T : Tree => aliveAt (treeLife T) (treeSplit T) r)).2 ?_
  intro u
  exact (@measurableSet_setOfPred Tree (treePast r)
    (fun T => u ∈ aliveAt (treeLife T) (treeSplit T) r)).mp
    (measurableSet_treePast_mem_aliveAt le_rfl u)

private lemma measurableSet_ancPastSpace_treeAnc_level {s t r : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t)
    (n : ℕ) :
    MeasurableSet[ancPastSpace s t] {T : Tree | treeAnc r t T = n} := by
  classical
  refine ⟨measurable_treeAnc r t (measurableSet_singleton n), fun A S => ?_⟩
  let U : Finset (List Bool) :=
    S.biUnion (fun v => (Finset.range (v.length + 1)).image (fun k => v.take k))
  let E' : Set Tree :=
    {T : Tree | (aliveAt (treeLife T) (treeSplit T) r ∩ (↑U : Set (List Bool))).ncard = n}
  have hE'_meas : MeasurableSet[treePast r] E' := by
    have hcomp : Measurable[treePast r] (fun T : Tree =>
        (aliveAt (treeLife T) (treeSplit T) r ∩ (↑U : Set (List Bool))).ncard) :=
      (measurable_ncard (α := List Bool)).comp
        ((measurable_set_inter_finset_anc U).comp (measurable_treeSet_treePast_anc r))
    exact hcomp (measurableSet_singleton n)
  refine ⟨E', (treePast_mono hrs) E' hE'_meas, ?_⟩
  have hanc_eq : ∀ T : Tree, (∀ u, 0 < treeLife T u) →
      aliveAt (treeLife T) (treeSplit T) s = ↑A →
      ancestorsAt (treeLife T) (treeSplit T) s t = ↑S →
      ancestorsAt (treeLife T) (treeSplit T) r t
        = aliveAt (treeLife T) (treeSplit T) r ∩ (↑U : Set (List Bool)) := by
    intro T hT hAlive hAnc
    rw [ancestorsAt_eq_of_ancestorsAt_anc hT hrs hst]
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe]
    constructor
    · rintro ⟨hu, v, hv, huv⟩
      rw [hAnc] at hv
      exact ⟨hu, (mem_prefix_finset_anc).2 ⟨v, Finset.mem_coe.mp hv, huv⟩⟩
    · rintro ⟨hu, huU⟩
      obtain ⟨v, hvS, huv⟩ := mem_prefix_finset_anc.1 huU
      exact ⟨hu, v, by rw [hAnc]; exact Finset.mem_coe.mpr hvS, huv⟩
  ext T
  constructor
  · rintro ⟨⟨h1, hS⟩, hGood⟩
    have hAlive : aliveAt (treeLife T) (treeSplit T) s = ↑A := hS.1
    have hAnc : ancestorsAt (treeLife T) (treeSplit T) s t = ↑S := hS.2
    have hT : ∀ u, 0 < treeLife T u := hGood.1
    refine ⟨⟨?_, hS⟩, hGood⟩
    change (aliveAt (treeLife T) (treeSplit T) r ∩ (↑U : Set (List Bool))).ncard = n
    rw [← hanc_eq T hT hAlive hAnc]
    change (ancestorsAt (treeLife T) (treeSplit T) r t).ncard = n at h1
    exact h1
  · rintro ⟨⟨h1, hS⟩, hGood⟩
    have hAlive : aliveAt (treeLife T) (treeSplit T) s = ↑A := hS.1
    have hAnc : ancestorsAt (treeLife T) (treeSplit T) s t = ↑S := hS.2
    have hT : ∀ u, 0 < treeLife T u := hGood.1
    refine ⟨⟨?_, hS⟩, hGood⟩
    change (ancestorsAt (treeLife T) (treeSplit T) r t).ncard = n
    rw [hanc_eq T hT hAlive hAnc]
    exact h1

@[instance_reducible] private noncomputable def ancPastMeas (s t : ℝ≥0) : MeasurableSpace Tree :=
  ⨆ r : Set.Iic s, MeasurableSpace.comap (treeAnc r.1 t) inferInstance

private lemma ancPastMeas_le_ancPastSpace {s t : ℝ≥0} (hst : s ≤ t) :
    ancPastMeas s t ≤ ancPastSpace s t := by
  refine iSup_le fun r => ?_
  intro E hE
  rw [MeasurableSpace.measurableSet_comap] at hE
  obtain ⟨S, _, hEq⟩ := hE
  rw [← hEq]
  have hEq' : treeAnc r.1 t ⁻¹' S = ⋃ n ∈ S, {T : Tree | treeAnc r.1 t T = n} := by
    ext T
    simp
  rw [hEq']
  exact MeasurableSet.biUnion (Set.to_countable S) fun n _ =>
    measurableSet_ancPastSpace_treeAnc_level r.2 hst n

/-! ### Step 2: the integral identity on events of the past of the ancestral process -/

private lemma ancPastSpace_integral_identity
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x)))
    (t : ℝ≥0) {s s' : ℝ≥0} (hss' : s ≤ s') (hs't : s' ≤ t)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {E : Set Tree} (hE : MeasurableSet[ancPastSpace s t] E) :
    ∫ T in E, x ^ treeAnc s' t T ∂treeLaw =
      ∫ T in E, (phi (s' - s) (t - s) x) ^ treeAnc s t T ∂treeLaw := by
  classical
  have hst : s ≤ t := le_trans hss' hs't
  obtain ⟨hE_meas, hprop⟩ := hE
  have hxφ : phi (s' - s) (t - s) x ∈ Set.Icc (0 : ℝ) 1 := phi_mem_Icc hx
  let U : Set Tree := ⋃ p : Finset (List Bool) × Finset (List Bool),
    sliceSet s t p.1 p.2
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun p => measurableSet_sliceSet s t p.1 p.2
  have hgood_subset_U : ∀ T ∈ goodTree, T ∈ U := by
    intro T hT
    have hAliveFin : (aliveAt (treeLife T) (treeSplit T) s).Finite := aliveAt_finite hT.2 s
    have hAncFin : (ancestorsAt (treeLife T) (treeSplit T) s t).Finite :=
      hAliveFin.subset fun u hu => hu.1
    let A : Finset (List Bool) := hAliveFin.toFinset
    let S : Finset (List Bool) := hAncFin.toFinset
    have hA : aliveAt (treeLife T) (treeSplit T) s = ↑A := hAliveFin.coe_toFinset.symm
    have hS : ancestorsAt (treeLife T) (treeSplit T) s t = ↑S := hAncFin.coe_toFinset.symm
    exact Set.mem_iUnion.mpr ⟨(A, S), hA, hS⟩
  have hEU_ae : E =ᵐ[treeLaw] E ∩ U := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ treeLaw_goodTree_compl
      intro T hT
      rw [Set.mem_sdiff] at hT
      obtain ⟨hTE, hTnot⟩ := hT
      by_contra hG
      have hG' : T ∈ goodTree := by simpa using hG
      exact hTnot ⟨hTE, hgood_subset_U T hG'⟩
    · have hzero : (E ∩ U) \ E = ∅ := by ext T; simp [Set.mem_sdiff]; tauto
      rw [hzero]
      exact measure_empty
  have hEU : E ∩ U = ⋃ p : Finset (List Bool) × Finset (List Bool),
      E ∩ sliceSet s t p.1 p.2 := by
    ext T
    simp [U, Set.inter_iUnion]
  have hSlices_disj : Pairwise fun p q : Finset (List Bool) × Finset (List Bool) =>
      Disjoint (sliceSet s t p.1 p.2) (sliceSet s t q.1 q.2) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro T hTp hTq
    apply hpq
    have h1 : p.1 = q.1 := Finset.coe_injective (by rw [← hTp.1, hTq.1])
    have h2 : p.2 = q.2 := Finset.coe_injective (by rw [← hTp.2, hTq.2])
    exact Prod.ext h1 h2
  have hm : ∀ p : Finset (List Bool) × Finset (List Bool),
      MeasurableSet (E ∩ sliceSet s t p.1 p.2) :=
    fun p => hE_meas.inter (measurableSet_sliceSet s t p.1 p.2)
  have hdisjE : Pairwise fun p q : Finset (List Bool) × Finset (List Bool) =>
      Disjoint (E ∩ sliceSet s t p.1 p.2) (E ∩ sliceSet s t q.1 q.2) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro T hTp hTq
    exact (Set.disjoint_left.mp (hSlices_disj hpq)) hTp.2 hTq.2
  have hint_on : ∀ {c : ℝ}, c ∈ Set.Icc (0 : ℝ) 1 → ∀ {s0 : ℝ≥0},
      IntegrableOn (fun T : Tree => c ^ treeAnc s0 t T) (E ∩ U) treeLaw := by
    intro c hc s0
    have hmeas : Measurable fun T : Tree => c ^ treeAnc s0 t T :=
      (measurable_of_countable (fun n : ℕ => c ^ n)).comp (measurable_treeAnc s0 t)
    have hconst : IntegrableOn (fun _ : Tree => (1 : ℝ)) (E ∩ U) treeLaw := integrableOn_const
    refine hconst.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun T => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg hc.1 _)]
    exact pow_le_one₀ hc.1 hc.2
  have hint_f_union : IntegrableOn (fun T : Tree => x ^ treeAnc s' t T)
      (⋃ p : Finset (List Bool) × Finset (List Bool), E ∩ sliceSet s t p.1 p.2) treeLaw := by
    rw [← hEU]
    exact hint_on hx
  have hint_g_union : IntegrableOn (fun T : Tree =>
      (phi (s' - s) (t - s) x) ^ treeAnc s t T)
      (⋃ p : Finset (List Bool) × Finset (List Bool), E ∩ sliceSet s t p.1 p.2) treeLaw := by
    rw [← hEU]
    exact hint_on hxφ
  have hslice : ∀ p : Finset (List Bool) × Finset (List Bool),
      ∫ T in E ∩ sliceSet s t p.1 p.2, x ^ treeAnc s' t T ∂treeLaw =
        ∫ T in E ∩ sliceSet s t p.1 p.2, (phi (s' - s) (t - s) x) ^ treeAnc s t T ∂treeLaw := by
    rintro ⟨A, S⟩
    obtain ⟨E', hE', hEq⟩ := hprop A S
    have hae : E ∩ sliceSet s t A S =ᵐ[treeLaw] E' ∩ sliceSet s t A S := by
      rw [ae_eq_set]
      constructor
      · refine measure_mono_null ?_ treeLaw_goodTree_compl
        intro T hT
        rw [Set.mem_sdiff] at hT
        obtain ⟨⟨hTE, hTs⟩, hTnot⟩ := hT
        by_contra hG
        have hG' : T ∈ goodTree := by simpa using hG
        have hmem : T ∈ E ∩ sliceSet s t A S ∩ goodTree := ⟨⟨hTE, hTs⟩, hG'⟩
        rw [hEq] at hmem
        exact hTnot hmem.1
      · refine measure_mono_null ?_ treeLaw_goodTree_compl
        intro T hT
        rw [Set.mem_sdiff] at hT
        obtain ⟨⟨hTE, hTs⟩, hTnot⟩ := hT
        by_contra hG
        have hG' : T ∈ goodTree := by simpa using hG
        have hmem : T ∈ E' ∩ sliceSet s t A S ∩ goodTree := ⟨⟨hTE, hTs⟩, hG'⟩
        rw [← hEq] at hmem
        exact hTnot hmem.1
    calc
      ∫ T in E ∩ sliceSet s t A S, x ^ treeAnc s' t T ∂treeLaw
          = ∫ T in E' ∩ sliceSet s t A S, x ^ treeAnc s' t T ∂treeLaw :=
              setIntegral_congr_set hae
      _ = ∫ T in E' ∩ sliceSet s t A S,
              (phi (s' - s) (t - s) x) ^ treeAnc s t T ∂treeLaw :=
              slice_integral_identity hF t hss' hs't x hx A S hE'
      _ = ∫ T in E ∩ sliceSet s t A S,
              (phi (s' - s) (t - s) x) ^ treeAnc s t T ∂treeLaw :=
              (setIntegral_congr_set hae).symm
  calc
    ∫ T in E, x ^ treeAnc s' t T ∂treeLaw
        = ∫ T in E ∩ U, x ^ treeAnc s' t T ∂treeLaw := setIntegral_congr_set hEU_ae
    _ = ∫ T in ⋃ p : Finset (List Bool) × Finset (List Bool),
            E ∩ sliceSet s t p.1 p.2, x ^ treeAnc s' t T ∂treeLaw := by rw [hEU]
    _ = ∑' p : Finset (List Bool) × Finset (List Bool),
            ∫ T in E ∩ sliceSet s t p.1 p.2, x ^ treeAnc s' t T ∂treeLaw :=
            integral_iUnion hm hdisjE hint_f_union
    _ = ∑' p : Finset (List Bool) × Finset (List Bool),
            ∫ T in E ∩ sliceSet s t p.1 p.2,
              (phi (s' - s) (t - s) x) ^ treeAnc s t T ∂treeLaw :=
            tsum_congr hslice
    _ = ∫ T in ⋃ p : Finset (List Bool) × Finset (List Bool),
            E ∩ sliceSet s t p.1 p.2,
              (phi (s' - s) (t - s) x) ^ treeAnc s t T ∂treeLaw :=
            (integral_iUnion hm hdisjE hint_g_union).symm
    _ = ∫ T in E ∩ U, (phi (s' - s) (t - s) x) ^ treeAnc s t T ∂treeLaw := by rw [hEU]
    _ = ∫ T in E, (phi (s' - s) (t - s) x) ^ treeAnc s t T ∂treeLaw :=
            (setIntegral_congr_set hEU_ae).symm

/-! ### Step 3: the transition kernel of the ancestral process on events of its past -/

private lemma phi_eq_yule_formula {s s' t : ℝ≥0} (hss' : s ≤ s') (hs't : s' ≤ t) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x * ((1 + (t : ℝ) - s') / (1 + (t : ℝ) - s)) /
        (1 - (1 - (1 + (t : ℝ) - s') / (1 + (t : ℝ) - s)) * x)
      = phi (s' - s) (t - s) x := by
  have hsub1 : ((s' - s : ℝ≥0) : ℝ) = (s' : ℝ) - (s : ℝ) := NNReal.coe_sub hss'
  have hsub2 : ((t - s' : ℝ≥0) : ℝ) = (t : ℝ) - (s' : ℝ) := NNReal.coe_sub hs't
  have htsub : ((t - s) - (s' - s) : ℝ≥0) = t - s' := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (tsub_le_tsub_right hs't s), NNReal.coe_sub (le_trans hss' hs't), hsub2, hsub1]
    ring
  have hst : (s : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hss'
  have hs't' : (s' : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs't
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
  have hD1 : (0 : ℝ) < 1 + (t : ℝ) - (s : ℝ) := by linarith
  have hD2 : (0 : ℝ) < 1 + (t : ℝ) - (s' : ℝ) := by linarith
  set a : ℝ := (1 + (t : ℝ) - s') / (1 + (t : ℝ) - s) with ha
  have ha_pos : 0 < a := div_pos hD2 hD1
  have ha_le_one : a ≤ 1 := by
    rw [ha, div_le_one hD1]
    linarith
  have hDlhs : 1 - (1 - a) * x ≠ 0 := by
    have h1 : 0 ≤ 1 - a := by linarith
    have h2 : (1 - a) * x ≤ 1 - a := by nlinarith [hx.2]
    have h3 : 0 < 1 - (1 - a) * x := by linarith
    exact ne_of_gt h3
  have hsubst : (1 : ℝ) + ((s' - s : ℝ≥0) : ℝ) * (yuleScale (s' - s) (t - s) * (1 - x))
      = 1 + ((s' : ℝ) - s) * ((1 + (t : ℝ) - s')⁻¹ * (1 - x)) := by
    rw [hsub1]
    dsimp [yuleScale]
    rw [htsub, hsub2]
    ring
  have hDphi' : (0 : ℝ) < 1 + ((s' : ℝ) - s) * ((1 + (t : ℝ) - s')⁻¹ * (1 - x)) := by
    have h1 : 0 ≤ (s' : ℝ) - s := by linarith
    have h2 : 0 ≤ (1 + (t : ℝ) - s')⁻¹ := le_of_lt (inv_pos.mpr hD2)
    have h3 : 0 ≤ 1 - x := by linarith [hx.2]
    positivity
  have hDphi : (1 : ℝ) + ((s' - s : ℝ≥0) : ℝ) * (yuleScale (s' - s) (t - s) * (1 - x)) ≠ 0 := by
    rw [hsubst]
    exact ne_of_gt hDphi'
  have hkey : a * (1 + ((s' - s : ℝ≥0) : ℝ) * (yuleScale (s' - s) (t - s) * (1 - x))) =
      1 - (1 - a) * x := by
    rw [hsubst, ha]
    field_simp [hD1, hD2]
    ring
  dsimp [phi]
  rw [← hkey]
  field_simp [ha_pos.ne', hDphi]

private lemma ancPastSpace_map_restrict_eq
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x)))
    (t : ℝ≥0) {s s' : ℝ≥0} (hss' : s ≤ s') (hs't : s' ≤ t)
    {η : ℝ≥0 → Kernel ℕ ℕ} (hη : HasRateKernel η (splittingRate 1 0))
    {E : Set Tree} (hE : MeasurableSet[ancPastSpace s t] E) :
    (treeLaw.restrict E).map (treeAnc s' t) =
      η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal
        ∘ₘ (treeLaw.restrict E).map (treeAnc s t) := by
  classical
  let I : ℝ := ∫ r in (s : ℝ)..(s' : ℝ), (1 + (t : ℝ) - r)⁻¹
  let t₀ : ℝ≥0 := Real.toNNReal I
  have hI_nonneg : 0 ≤ I := by
    refine intervalIntegral.integral_nonneg ?_ ?_
    · exact_mod_cast hss'
    · intro r hr
      have hr_le : r ≤ (t : ℝ) := le_trans hr.2 (by exact_mod_cast hs't)
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      have hpos : (0 : ℝ) < 1 + (t : ℝ) - r := by linarith
      positivity
  have ht₀_coe : (t₀ : ℝ) = I := Real.coe_toNNReal I hI_nonneg
  have hmarkov : IsMarkovKernel (η t₀) := by
    obtain ⟨Q, hQ, _⟩ := hη
    exact hQ.isTransitionSemigroup.isMarkovKernel t₀
  let ν : Measure ℕ := (treeLaw.restrict E).map (treeAnc s t)
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    rw [show ν = (treeLaw.restrict E).map (treeAnc s t) from rfl,
      Measure.map_apply (measurable_treeAnc s t) MeasurableSet.univ]
    simp only [Set.preimage_univ]
    exact measure_lt_top (treeLaw.restrict E) Set.univ
  have hν₂_fin : IsFiniteMeasure (η t₀ ∘ₘ ν) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ (η t₀).aemeasurable]
    have h1 : (∫⁻ a, (η t₀ a) Set.univ ∂ν) = ∫⁻ _ : ℕ, (1 : ℝ≥0∞) ∂ν := by
      refine lintegral_congr fun a => ?_
      exact (hmarkov.isProbabilityMeasure a).measure_univ
    simp only [lintegral_const, one_mul] at h1
    rw [h1, show ν = (treeLaw.restrict E).map (treeAnc s t) from rfl,
      Measure.map_apply (measurable_treeAnc s t) MeasurableSet.univ]
    simp only [Set.preimage_univ]
    exact measure_lt_top (treeLaw.restrict E) Set.univ
  refine @measure_nat_ext_of_pgf ((treeLaw.restrict E).map (treeAnc s' t))
    (η t₀ ∘ₘ ν) inferInstance hν₂_fin ?_
  intro x hx
  have hL : ∫ n, x ^ n ∂((treeLaw.restrict E).map (treeAnc s' t)) =
      ∫ T in E, x ^ treeAnc s' t T ∂treeLaw := by
    have hmap := integral_map (μ := treeLaw.restrict E) (φ := treeAnc s' t)
      (f := fun n : ℕ => x ^ n) (measurable_treeAnc s' t).aemeasurable
      (measurable_of_countable (fun n : ℕ => x ^ n)).aestronglyMeasurable
    exact hmap
  have hR : ∫ n, x ^ n ∂(η t₀ ∘ₘ ν) =
      ∫ T in E, (phi (s' - s) (t - s) x) ^ treeAnc s t T ∂treeLaw := by
    have hexp : Real.exp (-(t₀ : ℝ)) = (1 + (t : ℝ) - s') / (1 + (t : ℝ) - s) := by
      rw [ht₀_coe]
      exact exp_neg_integral_inv hss' hs't
    calc
      ∫ n, x ^ n ∂(η t₀ ∘ₘ ν)
          = ∫ k, (∫ n, x ^ n ∂η t₀ k) ∂ν :=
              @integral_pow_bind_nat (η t₀) hmarkov.isProbabilityMeasure ν hν_fin x hx
      _ = ∫ k, (x * Real.exp (-(t₀ : ℝ)) /
              (1 - (1 - Real.exp (-(t₀ : ℝ))) * x)) ^ k ∂ν := by
            refine integral_congr_ae (ae_of_all _ fun k => ?_)
            change (∫ n, x ^ n ∂η t₀ k) = _
            rw [integral_pow_splittingRate_one_zero hη t₀ k x hx]
      _ = ∫ k, (phi (s' - s) (t - s) x) ^ k ∂ν := by
            refine integral_congr_ae (ae_of_all _ fun k => ?_)
            rw [hexp, phi_eq_yule_formula hss' hs't x hx]
      _ = ∫ T in E, (phi (s' - s) (t - s) x) ^ treeAnc s t T ∂treeLaw := by
            dsimp only [ν]
            exact integral_map (μ := treeLaw.restrict E) (φ := treeAnc s t)
              (f := fun n : ℕ => (phi (s' - s) (t - s) x) ^ n)
              (measurable_treeAnc s t).aemeasurable
              (measurable_of_countable _).aestronglyMeasurable
  exact hL.trans ((ancPastSpace_integral_identity hF t hss' hs't x hx hE).trans hR.symm)

/-! ### Step 4: transfer to the process on the probability space -/

private lemma ancestorCount_measurable_anc
    {Ω : Type*} {m : MeasurableSpace Ω} {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    (hL : ∀ u, Measurable (L u)) (hD : ∀ u, Measurable (D u))
    (t : ℝ≥0) (s : Set.Iic t) :
    Measurable (ancestorCount L D t s) := by
  have hmap : Measurable (fun ω : Ω => fun u : List Bool => (L u ω, D u ω)) :=
    measurable_pi_iff.2 fun u => (hL u).prodMk (hD u)
  have hcomp := (measurable_treeAnc (s : ℝ≥0) t).comp hmap
  convert hcomp using 1
  funext ω
  rfl

private lemma ancestorCount_measurable_all
    {Ω : Type*} {m : MeasurableSpace Ω} {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    (hL : ∀ u, Measurable (L u)) (hD : ∀ u, Measurable (D u)) (t : ℝ≥0) :
    ∀ s : Set.Iic t, Measurable (ancestorCount L D t s) :=
  fun s => ancestorCount_measurable_anc hL hD t s

private lemma measurableSet_induced_anc_eq_comap_ancPast
    {Ω : Type*} {m : MeasurableSpace Ω} {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    (hL : ∀ u, Measurable (L u)) (hD : ∀ u, Measurable (D u))
    {t : ℝ≥0} {s : Set.Iic t} {A : Set Ω}
    (hA : MeasurableSet[(Filtration.induced (fun r : Set.Iic t => ancestorCount L D t r)
      (ancestorCount_measurable_all hL hD t)) s] A) :
    ∃ E : Set Tree, MeasurableSet[ancPastMeas s.1 t] E ∧
      (fun ω : Ω => fun u : List Bool => (L u ω, D u ω)) ⁻¹' E = A := by
  classical
  let treeMap : Ω → Tree := fun ω u => (L u ω, D u ω)
  have hle : (Filtration.induced (fun r : Set.Iic t => ancestorCount L D t r)
        (ancestorCount_measurable_all hL hD t)) s ≤
      (⨆ r : Set.Iic t, ⨆ (_ : r ≤ s),
        MeasurableSpace.comap (treeAnc r.1 t) inferInstance).comap treeMap := by
    refine iSup_le fun r => iSup_le fun hrs => ?_
    have hcomp : ancestorCount L D t r = treeAnc r.1 t ∘ treeMap := by
      funext ω
      rfl
    change MeasurableSpace.comap (ancestorCount L D t r) inferInstance ≤ _
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact (le_iSup (fun _ : r ≤ s => MeasurableSpace.comap (treeAnc r.1 t) inferInstance) hrs).trans
      (le_iSup (fun r : Set.Iic t => ⨆ (_ : r ≤ s),
        MeasurableSpace.comap (treeAnc r.1 t) inferInstance) r)
  have hA' : MeasurableSet[(⨆ r : Set.Iic t, ⨆ (_ : r ≤ s),
      MeasurableSpace.comap (treeAnc r.1 t) inferInstance).comap treeMap] A :=
    hle A hA
  obtain ⟨E, hE, hEq⟩ := (MeasurableSpace.measurableSet_comap (f := treeMap)
    (m := ⨆ r : Set.Iic t, ⨆ (_ : r ≤ s),
      MeasurableSpace.comap (treeAnc r.1 t) inferInstance)).mp hA'
  have hm'_le : (⨆ r : Set.Iic t, ⨆ (_ : r ≤ s),
      MeasurableSpace.comap (treeAnc r.1 t) inferInstance) ≤ ancPastMeas s.1 t := by
    refine iSup_le fun r => iSup_le fun hrs => ?_
    exact le_iSup (fun r' : Set.Iic s.1 =>
      MeasurableSpace.comap (treeAnc r'.1 t) inferInstance) ⟨r.1, hrs⟩
  exact ⟨E, hm'_le E hE, hEq⟩

private lemma ancestorCount_map_restrict_eq_anc
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    (h : IsCriticalSplitting L D P)
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x)))
    (t : ℝ≥0) {η : ℝ≥0 → Kernel ℕ ℕ} (hη : HasRateKernel η (splittingRate 1 0))
    {s s' : Set.Iic t} (hss' : s ≤ s')
    {A : Set Ω}
    (hA : MeasurableSet[(Filtration.induced (fun r : Set.Iic t => ancestorCount L D t r)
      (ancestorCount_measurable_all h.measurable_life h.measurable_split t)) s] A) :
    (P.restrict A).map (ancestorCount L D t s') =
      η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal
        ∘ₘ (P.restrict A).map (ancestorCount L D t s) := by
  classical
  let treeMap : Ω → Tree := fun ω u => (L u ω, D u ω)
  have hlaw : HasLaw treeMap treeLaw P := hasLaw_tree (h := h)
  have hmap : Measurable treeMap :=
    measurable_pi_iff.2 fun u => (h.measurable_life u).prodMk (h.measurable_split u)
  obtain ⟨E, hE, hEq⟩ := measurableSet_induced_anc_eq_comap_ancPast
    h.measurable_life h.measurable_split hA
  have hE_space : MeasurableSet[ancPastSpace s.1 t] E :=
    ancPastMeas_le_ancPastSpace s.2 E hE
  have hE_amb : MeasurableSet E := hE_space.1
  have hmap_restrict : (P.restrict A).map treeMap = treeLaw.restrict E := by
    rw [show A = treeMap ⁻¹' E from hEq.symm, ← Measure.restrict_map hmap hE_amb, hlaw.map_eq]
  have hmap_t : (P.restrict A).map (ancestorCount L D t s') =
      ((P.restrict A).map treeMap).map (treeAnc s'.1 t) := by
    have hcomp : ancestorCount L D t s' = treeAnc s'.1 t ∘ treeMap := by
      funext ω
      rfl
    rw [hcomp, ← Measure.map_map (measurable_treeAnc s'.1 t) hmap]
  have hmap_s : (P.restrict A).map (ancestorCount L D t s) =
      ((P.restrict A).map treeMap).map (treeAnc s.1 t) := by
    have hcomp : ancestorCount L D t s = treeAnc s.1 t ∘ treeMap := by
      funext ω
      rfl
    rw [hcomp, ← Measure.map_map (measurable_treeAnc s.1 t) hmap]
  calc
    (P.restrict A).map (ancestorCount L D t s')
        = ((P.restrict A).map treeMap).map (treeAnc s'.1 t) := hmap_t
    _ = (treeLaw.restrict E).map (treeAnc s'.1 t) := by rw [hmap_restrict]
    _ = η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal
          ∘ₘ (treeLaw.restrict E).map (treeAnc s.1 t) :=
          ancPastSpace_map_restrict_eq hF t hss' s'.2 hη hE_space
    _ = η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal
          ∘ₘ ((P.restrict A).map treeMap).map (treeAnc s.1 t) := by rw [hmap_restrict]
    _ = η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal
          ∘ₘ (P.restrict A).map (ancestorCount L D t s) := by rw [hmap_s]

private theorem ancestorCount_hasTransitionKernels_of_treePgf
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    (h : IsCriticalSplitting L D P)
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x)))
    (t : ℝ≥0) {η : ℝ≥0 → Kernel ℕ ℕ} (hη : HasRateKernel η (splittingRate 1 0)) :
    HasTransitionKernels (fun s : Set.Iic t => ancestorCount L D t s)
      (Filtration.induced _ (ancestorCount_measurable_all h.measurable_life h.measurable_split t))
      (fun s s' : Set.Iic t =>
        η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal)
      P := by
  classical
  let X : Set.Iic t → Ω → ℕ := fun s => ancestorCount L D t s
  let hm := ancestorCount_measurable_all h.measurable_life h.measurable_split t
  have hadapt : Adapted (Filtration.induced X hm) X :=
    (Kallenberg.Internal.Markov.Filtration_induced_le_iff hm).1 le_rfl
  have hmarkov : ∀ s s' : Set.Iic t,
      IsMarkovKernel (η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal) := by
    intro s s'
    obtain ⟨Q, hQ, _⟩ := hη
    exact hQ.isTransitionSemigroup.isMarkovKernel _
  refine ⟨hadapt, ?_, ?_⟩
  · intro s s' hss'
    exact hmarkov s s'
  · intro s s' hss' B hB
    have hcond := (@Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict Ω ℕ ℕ
      ((Filtration.induced X hm) s) m P (inferInstance : IsProbabilityMeasure P)
      (inferInstance : MeasurableSpace ℕ) (inferInstance : MeasurableSpace ℕ)
      ((Filtration.induced X hm).le s) (X s) (X s') (hadapt s) (hm s')
      (η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal)
      (hmarkov s s')).2
    exact hcond (fun A hA => ancestorCount_map_restrict_eq_anc h hF t hη hss' hA) (B := B) hB

/-! ### Step 5: path properties of the ancestral process -/

private lemma goodTree_path_props {T : Tree} (hT : T ∈ goodTree) (t : ℝ≥0) :
    (treeAnc 0 t T = if 0 < treePopAnc t T then 1 else 0) ∧
      treeAnc t t T = treePopAnc t T ∧
      (∀ s s', s ≤ s' → s' ≤ t → treeAnc s t T ≤ treeAnc s' t T) ∧
      ∀ s < t, ∀ᶠ s' in 𝓝[>] s, treeAnc s' t T = treeAnc s t T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ancestorsAt_zero_ncard hT.1 hT.2 t
  · change (ancestorsAt (treeLife T) (treeSplit T) t t).ncard =
      (aliveAt (treeLife T) (treeSplit T) t).ncard
    congr 1
    ext u
    change (u ∈ aliveAt (treeLife T) (treeSplit T) t ∧
      ∃ v ∈ aliveAt (treeLife T) (treeSplit T) t, u <+: v) ↔
        u ∈ aliveAt (treeLife T) (treeSplit T) t
    constructor
    · rintro ⟨hu, _⟩; exact hu
    · intro hu; exact ⟨hu, u, hu, List.prefix_refl u⟩
  · intro s s' hss' hs't
    exact ancestorsAt_mono_ncard hT.1 hT.2 hss' hs't
  · intro s hst
    filter_upwards [ancestorsAt_eventually_right hT.2 hst] with s' hs'
    change (ancestorsAt (treeLife T) (treeSplit T) s' t).ncard =
      (ancestorsAt (treeLife T) (treeSplit T) s t).ncard
    rw [hs']

private lemma ancestorCount_path_props_ae
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    (h : IsCriticalSplitting L D P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (ancestorCount L D t 0 ω = if 0 < population L D t ω then 1 else 0) ∧
      ancestorCount L D t t ω = population L D t ω ∧
      (∀ s s', s ≤ s' → s' ≤ t → ancestorCount L D t s ω ≤ ancestorCount L D t s' ω) ∧
      ∀ s < t, ∀ᶠ s' in 𝓝[>] s, ancestorCount L D t s' ω = ancestorCount L D t s ω := by
  have hp : ∀ᵐ T ∂treeLaw, (treeAnc 0 t T = if 0 < treePopAnc t T then 1 else 0) ∧
      treeAnc t t T = treePopAnc t T ∧
      (∀ s s', s ≤ s' → s' ≤ t → treeAnc s t T ≤ treeAnc s' t T) ∧
      ∀ s < t, ∀ᶠ s' in 𝓝[>] s, treeAnc s' t T = treeAnc s t T := by
    filter_upwards [ae_goodTree] with T hT
    exact goodTree_path_props hT t
  have hP := ae_of_ae_treeLaw h hp
  filter_upwards [hP] with ω hω
  have hlife : treeLife (fun u : List Bool => (L u ω, D u ω)) = fun u => L u ω := by
    funext u; rfl
  have hsplit : treeSplit (fun u : List Bool => (L u ω, D u ω)) = fun u => D u ω := by
    funext u; rfl
  have hanc_eq : ∀ s : ℝ≥0,
      treeAnc s t (fun u : List Bool => (L u ω, D u ω)) = ancestorCount L D t s ω := by
    intro s
    unfold treeAnc ancestorCount
    rw [hlife, hsplit]
  have hpop_eq : treePopAnc t (fun u : List Bool => (L u ω, D u ω)) = population L D t ω := by
    unfold treePopAnc population
    rw [hlife, hsplit]
  simpa only [hanc_eq, hpop_eq] using hω

/-! ### Step 6: conditioning on survival -/

/-- [kallenberg2021], Theorem 13.16 (iii), given survival: conditionally on `{X_t > 0}`, the
ancestral process `Z_s^t`, `s ∈ [0, t]`, is a Yule process with rate function `r ↦ (1 + t - r)⁻¹`,
and it starts from `1`. -/
theorem ancestorCount_isYule_cond_of_treePgf
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    (h : IsCriticalSplitting L D P) {η : ℝ≥0 → Kernel ℕ ℕ}
    (hη : HasRateKernel η (splittingRate 1 0)) (t : ℝ≥0)
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x))) :
    (∀ᵐ ω ∂P[|{ω | 0 < population L D t ω}], ancestorCount L D t 0 ω = 1) ∧
    ∃ hm : ∀ s : Set.Iic t, Measurable (ancestorCount L D t s),
      HasTransitionKernels (fun s : Set.Iic t ↦ ancestorCount L D t s) (Filtration.induced _ hm)
        (fun s s' ↦ η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal)
        P[|{ω | 0 < population L D t ω}] := by
  classical
  let B : Set Ω := {ω | 0 < population L D t ω}
  let B₀ : Set Ω := {ω | ancestorCount L D t 0 ω = 1}
  have hpath := ancestorCount_path_props_ae h t
  have hB_eq_B₀ : B =ᵐ[P] B₀ := by
    filter_upwards [hpath] with ω hω
    refine propext ?_
    simp only [B, B₀, Set.mem_ofPred_eq]
    constructor
    · intro hpop
      simpa [hpop] using hω.1
    · intro hanc
      by_cases hpop : 0 < population L D t ω
      · exact hpop
      · simp [hpop] at hω
        omega
  let treeMap : Ω → Tree := fun ω u => (L u ω, D u ω)
  have hlaw : HasLaw treeMap treeLaw P := hasLaw_tree (h := h)
  have hmap : Measurable treeMap :=
    measurable_pi_iff.2 fun u => (h.measurable_life u).prodMk (h.measurable_split u)
  have hB_eq_tree : P B = treeLaw {T : Tree | 0 < treePopAnc t T} := by
    have hset : B = treeMap ⁻¹' {T : Tree | 0 < treePopAnc t T} := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, Set.mem_preimage]
      unfold population treePopAnc
      have hlife : treeLife (treeMap ω) = fun u => L u ω := by funext u; rfl
      have hsplit : treeSplit (treeMap ω) = fun u => D u ω := by funext u; rfl
      rw [hlife, hsplit]
    rw [hset, ← hlaw.map_eq, Measure.map_apply hmap]
    exact (measurable_treePopAnc t) measurableSet_Ioi
  have hPB_ne_zero : P B ≠ 0 := by
    intro hzero
    have hreal0 : treeLaw.real {T : Tree | 0 < treePopAnc t T} = 0 := by
      rw [Measure.real_def, ← hB_eq_tree, hzero]
      simp
    rw [treeLaw_real_pop_pos hF t] at hreal0
    have hpos : (0 : ℝ) < (1 + (t : ℝ))⁻¹ := inv_pos.mpr (by positivity)
    linarith
  have hPcond : IsProbabilityMeasure P[|B] :=
    ProbabilityTheory.cond_isProbabilityMeasure hPB_ne_zero
  have hB₀_meas_amb : MeasurableSet B₀ := by
    have h0 : Measurable (ancestorCount L D t (⟨0, (zero_le : (0 : ℝ≥0) ≤ t)⟩ : Set.Iic t)) :=
      ancestorCount_measurable_all h.measurable_life h.measurable_split t _
    exact h0 (measurableSet_singleton 1)
  let X : Set.Iic t → Ω → ℕ := fun s => ancestorCount L D t s
  let hm := ancestorCount_measurable_all h.measurable_life h.measurable_split t
  have hadapt : Adapted (Filtration.induced X hm) X :=
    (Kallenberg.Internal.Markov.Filtration_induced_le_iff hm).1 le_rfl
  have hmarkov : ∀ s s' : Set.Iic t,
      IsMarkovKernel (η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal) := by
    intro s s'
    obtain ⟨Q, hQ, _⟩ := hη
    exact hQ.isTransitionSemigroup.isMarkovKernel _
  have hB₀_filt : ∀ s : Set.Iic t, MeasurableSet[(Filtration.induced X hm) s] B₀ := by
    intro s
    have hle : (⟨0, (zero_le : (0 : ℝ≥0) ≤ t)⟩ : Set.Iic t) ≤ s := by
      change (0 : ℝ≥0) ≤ s.1
      exact zero_le
    have h0meas : MeasurableSet[(Filtration.induced X hm) (⟨0, (zero_le : (0 : ℝ≥0) ≤ t)⟩ : Set.Iic t)] B₀ := by
      exact (hadapt (⟨0, (zero_le : (0 : ℝ≥0) ≤ t)⟩ : Set.Iic t)) (measurableSet_singleton 1)
    exact ((Filtration.induced X hm).mono hle) B₀ h0meas
  refine ⟨?_, ?_⟩
  · have hPcond_eq : P[|B] = (P B)⁻¹ • P.restrict B₀ := by
      rw [ProbabilityTheory.cond, Measure.restrict_congr_set hB_eq_B₀]
    rw [hPcond_eq]
    have hc_ne : (P B)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P B)
    rw [Measure.ae_ennreal_smul_measure_iff hc_ne]
    rw [ae_restrict_iff' hB₀_meas_amb]
    exact Eventually.of_forall fun ω hω => hω
  · refine ⟨hm, ?_⟩
    refine ⟨hadapt, ?_, ?_⟩
    · intro s s' hss'
      exact hmarkov s s'
    · intro s s' hss' C hC
      have hcond := (@Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict Ω ℕ ℕ
        ((Filtration.induced X hm) s) m (P[|B]) hPcond
        (inferInstance : MeasurableSpace ℕ) (inferInstance : MeasurableSpace ℕ)
        ((Filtration.induced X hm).le s) (X s) (X s') (hadapt s) (hm s')
        (η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal)
        (hmarkov s s')).2
      refine hcond (fun A hA => ?_) (B := C) hC
      have hA_amb : MeasurableSet A := ((Filtration.induced X hm).le s) A hA
      have hA_B₀ : MeasurableSet[(Filtration.induced X hm) s] (A ∩ B₀) :=
        hA.inter (hB₀_filt s)
      have hstep4 := ancestorCount_map_restrict_eq_anc h hF t hη hss' hA_B₀
      have hPcond_restrict : (P[|B]).restrict A = (P B)⁻¹ • P.restrict (A ∩ B₀) := by
        change ((P B)⁻¹ • P.restrict B).restrict A = _
        rw [Measure.restrict_smul, Measure.restrict_congr_set hB_eq_B₀,
          Measure.restrict_restrict hA_amb]
      calc
        ((P[|B]).restrict A).map (X s')
            = ((P B)⁻¹ • P.restrict (A ∩ B₀)).map (X s') := by rw [hPcond_restrict]
        _ = (P B)⁻¹ • (P.restrict (A ∩ B₀)).map (X s') :=
              Measure.map_smul _ (hm s').aemeasurable
        _ = (P B)⁻¹ • (η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal
                ∘ₘ (P.restrict (A ∩ B₀)).map (X s)) := by rw [hstep4]
        _ = η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal
                ∘ₘ ((P B)⁻¹ • (P.restrict (A ∩ B₀)).map (X s)) :=
              (Measure.comp_smul (P B)⁻¹).symm
        _ = η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal
                ∘ₘ (((P B)⁻¹ • P.restrict (A ∩ B₀)).map (X s)) := by
              rw [Measure.map_smul _ (hm s).aemeasurable]
        _ = η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal
                ∘ₘ ((P[|B]).restrict A).map (X s) := by rw [hPcond_restrict]

/-- [kallenberg2021], Theorem 13.16 (iii), with the initial value made explicit: in the genealogical
construction, the ancestral process `Z_s^t` has paths that are non-decreasing and right-continuous
on `[0, t]`, starts from the indicator of survival and reaches `X_t` at time `t`; it is Markov for
its induced filtration with the transition kernels of the unit rate Yule process at the time
`∫_s^{s'} (1 + t - r)⁻¹ dr`. -/
theorem ancestorCount_isYule_of_treePgf
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    (h : IsCriticalSplitting L D P) {η : ℝ≥0 → Kernel ℕ ℕ}
    (hη : HasRateKernel η (splittingRate 1 0)) (t : ℝ≥0)
    (hF : ∀ (t : ℝ≥0) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ T, x ^ (aliveAt (treeLife T) (treeSplit T) t).ncard ∂treeLaw =
        1 - (1 - x) / (1 + t * (1 - x))) :
    (∀ᵐ ω ∂P, (ancestorCount L D t 0 ω = if 0 < population L D t ω then 1 else 0) ∧
      ancestorCount L D t t ω = population L D t ω ∧
      (∀ s s', s ≤ s' → s' ≤ t → ancestorCount L D t s ω ≤ ancestorCount L D t s' ω) ∧
      ∀ s < t, ∀ᶠ s' in 𝓝[>] s, ancestorCount L D t s' ω = ancestorCount L D t s ω) ∧
    ∃ hm : ∀ s : Set.Iic t, Measurable (ancestorCount L D t s),
      HasTransitionKernels (fun s : Set.Iic t ↦ ancestorCount L D t s) (Filtration.induced _ hm)
        (fun s s' ↦ η (∫ r in ((s : ℝ≥0) : ℝ)..((s' : ℝ≥0) : ℝ), (1 + (t : ℝ) - r)⁻¹).toNNReal) P := by
  exact ⟨ancestorCount_path_props_ae h t,
    ⟨ancestorCount_measurable_all h.measurable_life h.measurable_split t,
      ancestorCount_hasTransitionKernels_of_treePgf h hF t hη⟩⟩

end Kallenberg.Internal.JumpProcess

