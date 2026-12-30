/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.GenealogyLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.ODE.ExistUnique

/-! # Auxiliary results

The Markov property of the genealogical tree in [kallenberg2021], Theorem 13.16 (iii). -/

@[expose] public section

set_option linter.style.longFile 2200

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical

namespace Kallenberg.Internal.JumpProcess

/-! ### The past of a tree -/

/-- A word is born in the tree if all its strict ancestors split. -/
def IsBorn (T : Tree) (u : List Bool) : Prop :=
  ∀ k < u.length, treeSplit T (u.take k) = true

/-- The data of one individual that is observable at time `s`: whether it is alive, whether it was
born and died, and in the latter case its life length and split. -/
noncomputable def pastData (s : ℝ≥0) (u : List Bool) (T : Tree) : Bool × Bool × ℝ × Bool := by
  classical
  exact
    (if T ∈ {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) s} then true else false,
     if T ∈ {T : Tree | IsBorn T u ∧ birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)}
       then true else false,
     if T ∈ {T : Tree | IsBorn T u ∧ birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)}
       then treeLife T u else 0,
     if T ∈ {T : Tree | IsBorn T u ∧ birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)}
       then treeSplit T u else false)

/-- The full data of one individual at time `s`: alive status, dead status, birth time, life length
(on death), and split (on death). The birth time is included to make the past well-defined even on
trees with non-positive life lengths. -/
noncomputable def pastGen (s : ℝ≥0) (u : List Bool) (T : Tree) : Bool × Bool × ℝ × ℝ × Bool := by
  classical
  exact
    if T ∈ {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) s} then
      (true, false, birthTime (treeLife T) u, (0 : ℝ), false)
    else if T ∈ {T : Tree | IsBorn T u ∧ birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)} then
      (false, true, birthTime (treeLife T) u, treeLife T u, treeSplit T u)
    else
      (false, false, (0 : ℝ), (0 : ℝ), false)

/-- The σ-field of the past of the tree up to time `s`. -/
@[instance_reducible] noncomputable def treePast (s : ℝ≥0) : MeasurableSpace Tree :=
  ⨆ u, MeasurableSpace.comap (pastGen s u) inferInstance

private lemma measurable_treeLife (u : List Bool) :
    Measurable fun T : Tree => treeLife T u :=
  measurable_fst.comp (measurable_pi_apply u)

private lemma measurable_treeSplit (u : List Bool) :
    Measurable fun T : Tree => treeSplit T u :=
  measurable_snd.comp (measurable_pi_apply u)

private lemma measurable_birthTime (u : List Bool) :
    Measurable fun T : Tree => birthTime (treeLife T) u := by
  unfold birthTime
  exact Finset.measurable_sum _ fun k _ => measurable_treeLife (u.take k)

private lemma measurableSet_bornAt (u : List Bool) :
    MeasurableSet {T : Tree | IsBorn T u} := by
  have heq : {T : Tree | IsBorn T u} =
      ⋂ k ∈ Finset.range u.length, {T : Tree | treeSplit T (u.take k) = true} := by
    ext T
    simp [IsBorn, Finset.mem_range]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun k _ =>
    (measurable_treeSplit (u.take k)) (measurableSet_singleton true)

private lemma measurableSet_aliveAt (t : ℝ≥0) (u : List Bool) :
    MeasurableSet {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) t} := by
  have hbt := measurable_birthTime u
  have hl := measurable_treeLife u
  have h1 : {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) t} =
      {T : Tree | IsBorn T u} ∩ {T : Tree | birthTime (treeLife T) u ≤ (t : ℝ)} ∩
        {T : Tree | (t : ℝ) < birthTime (treeLife T) u + treeLife T u} := by
    ext T
    simp [IsBorn, aliveAt, and_assoc]
  rw [h1]
  refine (measurableSet_bornAt u).inter ?_ |>.inter ?_
  · exact measurableSet_le hbt measurable_const
  · exact measurableSet_lt measurable_const (hbt.add hl)

private lemma measurable_pastGen (s : ℝ≥0) (u : List Bool) :
    Measurable (pastGen s u) := by
  classical
  have hA : MeasurableSet {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) s} :=
    measurableSet_aliveAt s u
  have hbt := measurable_birthTime u
  have hl := measurable_treeLife u
  have hsp := measurable_treeSplit u
  have hD : MeasurableSet {T : Tree | IsBorn T u ∧
      birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)} :=
    (measurableSet_bornAt u).inter (measurableSet_le (hbt.add hl) measurable_const)
  have hgA : Measurable fun T : Tree =>
      (true, false, birthTime (treeLife T) u, (0 : ℝ), false) := by
    refine Measurable.prodMk measurable_const ?_
    refine Measurable.prodMk measurable_const ?_
    refine Measurable.prodMk hbt ?_
    exact Measurable.prodMk measurable_const measurable_const
  have hgD : Measurable fun T : Tree =>
      (false, true, birthTime (treeLife T) u, treeLife T u, treeSplit T u) := by
    refine Measurable.prodMk measurable_const ?_
    refine Measurable.prodMk measurable_const ?_
    refine Measurable.prodMk hbt ?_
    exact Measurable.prodMk hl hsp
  have hg0 : Measurable fun _ : Tree =>
      (false, false, (0 : ℝ), (0 : ℝ), false) := by
    exact measurable_const
  have hfun : pastGen s u =
      fun T : Tree => if T ∈ {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) s} then
        (true, false, birthTime (treeLife T) u, (0 : ℝ), false)
      else if T ∈ {T : Tree | IsBorn T u ∧
          birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)} then
        (false, true, birthTime (treeLife T) u, treeLife T u, treeSplit T u)
      else (false, false, (0 : ℝ), (0 : ℝ), false) := rfl
  rw [hfun]
  exact Measurable.ite hA hgA (Measurable.ite hD hgD hg0)

private lemma measurable_pastData (s : ℝ≥0) (u : List Bool) :
    Measurable (pastData s u) := by
  classical
  have hA : MeasurableSet {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) s} :=
    measurableSet_aliveAt s u
  have hbt := measurable_birthTime u
  have hl := measurable_treeLife u
  have hsp := measurable_treeSplit u
  have hD : MeasurableSet {T : Tree | IsBorn T u ∧
      birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)} :=
    (measurableSet_bornAt u).inter (measurableSet_le (hbt.add hl) measurable_const)
  have hfun : pastData s u = fun T : Tree =>
      (if T ∈ {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) s} then true else false,
       if T ∈ {T : Tree | IsBorn T u ∧
          birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)} then true else false,
       if T ∈ {T : Tree | IsBorn T u ∧
          birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)} then treeLife T u else 0,
       if T ∈ {T : Tree | IsBorn T u ∧
          birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)} then treeSplit T u else false) := rfl
  rw [hfun]
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.ite hA measurable_const measurable_const
  · refine Measurable.prodMk ?_ ?_
    · exact Measurable.ite hD measurable_const measurable_const
    · refine Measurable.prodMk ?_ ?_
      · exact Measurable.ite hD hl measurable_const
      · exact Measurable.ite hD hsp measurable_const

private theorem treePast_le_aux (s : ℝ≥0) : treePast s ≤ (inferInstance : MeasurableSpace Tree) := by
  refine iSup_le fun u => ?_
  rw [MeasurableSpace.comap_le_iff_le_map]
  exact measurable_pastGen s u

/-- The past σ-field is contained in the Borel σ-field of trees. -/
lemma treePast_le (s : ℝ≥0) : treePast s ≤ (inferInstance : MeasurableSpace Tree) :=
  treePast_le_aux s

private lemma measurable_pastGen_treePast (s : ℝ≥0) (u : List Bool) :
    Measurable[treePast s] (pastGen s u) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun v => MeasurableSpace.comap (pastGen s v) inferInstance) u

namespace TreeMarkov

private abbrev NodeData := Bool × Bool × ℝ × ℝ × Bool

private def pAlive (x : NodeData) : Bool := x.1
private def pDead (x : NodeData) : Bool := x.2.1
private def pBirth (x : NodeData) : ℝ := x.2.2.1
private def pLife (x : NodeData) : ℝ := x.2.2.2.1
private def pSplit (x : NodeData) : Bool := x.2.2.2.2

private lemma measurable_pAlive : Measurable pAlive := measurable_fst
private lemma measurable_pDead : Measurable pDead := measurable_fst.comp measurable_snd
private lemma measurable_pBirth : Measurable pBirth :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)
private lemma measurable_pLife : Measurable pLife :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
private lemma measurable_pSplit : Measurable pSplit :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

private def DeadAt (s : ℝ≥0) (u : List Bool) (T : Tree) : Prop :=
  IsBorn T u ∧ birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)

private lemma mem_aliveAt_iff (T : Tree) (t : ℝ≥0) (u : List Bool) :
    u ∈ aliveAt (treeLife T) (treeSplit T) t ↔
      IsBorn T u ∧ birthTime (treeLife T) u ≤ (t : ℝ) ∧
        (t : ℝ) < birthTime (treeLife T) u + treeLife T u := Iff.rfl

private lemma pastGen_of_alive {s : ℝ≥0} {u : List Bool} {T : Tree}
    (h : u ∈ aliveAt (treeLife T) (treeSplit T) s) :
    pastGen s u T = (true, false, birthTime (treeLife T) u, (0 : ℝ), false) := by
  classical
  simp [pastGen, h]

private lemma pastGen_of_dead {s : ℝ≥0} {u : List Bool} {T : Tree}
    (hna : u ∉ aliveAt (treeLife T) (treeSplit T) s) (hd : DeadAt s u T) :
    pastGen s u T = (false, true, birthTime (treeLife T) u, treeLife T u, treeSplit T u) := by
  classical
  have hd' : IsBorn T u ∧ birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ) := hd
  simp [pastGen, hna, hd']

private lemma pastGen_of_none {s : ℝ≥0} {u : List Bool} {T : Tree}
    (hna : u ∉ aliveAt (treeLife T) (treeSplit T) s) (hnd : ¬ DeadAt s u T) :
    pastGen s u T = (false, false, (0 : ℝ), (0 : ℝ), false) := by
  classical
  have hnd' : ¬ (IsBorn T u ∧ birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)) := hnd
  simp [pastGen, hna, hnd']

private def preAliveSet (r : ℝ≥0) : Set NodeData :=
  {x | (pAlive x = true ∧ pBirth x ≤ (r : ℝ)) ∨
       (pDead x = true ∧ pBirth x ≤ (r : ℝ) ∧ (r : ℝ) < pBirth x + pLife x)}

private lemma measurableSet_preAliveSet (r : ℝ≥0) :
    MeasurableSet (preAliveSet r) := by
  have halive : MeasurableSet {x : NodeData | pAlive x = true} := by
    simpa [Set.preimage, Set.mem_singleton_iff] using
      (measurable_pAlive (measurableSet_singleton true))
  have hdead : MeasurableSet {x : NodeData | pDead x = true} := by
    simpa [Set.preimage, Set.mem_singleton_iff] using
      (measurable_pDead (measurableSet_singleton true))
  have hle : MeasurableSet {x : NodeData | pBirth x ≤ (r : ℝ)} :=
    measurableSet_le measurable_pBirth measurable_const
  have hlt : MeasurableSet {x : NodeData | (r : ℝ) < pBirth x + pLife x} :=
    measurableSet_lt measurable_const (measurable_pBirth.add measurable_pLife)
  have hfun : preAliveSet r =
      ({x : NodeData | pAlive x = true} ∩ {x : NodeData | pBirth x ≤ (r : ℝ)}) ∪
      ({x : NodeData | pDead x = true} ∩ {x : NodeData | pBirth x ≤ (r : ℝ)} ∩
        {x : NodeData | (r : ℝ) < pBirth x + pLife x}) := by
    ext x
    simp [preAliveSet, and_assoc]
  rw [hfun]
  exact (halive.inter hle).union ((hdead.inter hle).inter hlt)

private lemma mem_aliveAt_iff_pastGen {r s : ℝ≥0} (hrs : r ≤ s) (u : List Bool) (T : Tree) :
    u ∈ aliveAt (treeLife T) (treeSplit T) r ↔
      pastGen s u T ∈ preAliveSet r := by
  classical
  by_cases hA : u ∈ aliveAt (treeLife T) (treeSplit T) s
  · rw [pastGen_of_alive hA]
    have hAinfo := (mem_aliveAt_iff T s u).mp hA
    simp [preAliveSet, pAlive, pDead, pBirth, pLife]
    constructor
    · intro hr
      exact ((mem_aliveAt_iff T r u).mp hr).2.1
    · intro hbt
      exact (mem_aliveAt_iff T r u).mpr
        ⟨hAinfo.1, hbt, lt_of_le_of_lt hrs hAinfo.2.2⟩
  · by_cases hD : DeadAt s u T
    · rw [pastGen_of_dead hA hD]
      have hD' : IsBorn T u ∧ birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ) := hD
      simp [preAliveSet, pAlive, pDead, pBirth, pLife]
      constructor
      · intro hr
        exact ((mem_aliveAt_iff T r u).mp hr).2
      · intro h
        exact (mem_aliveAt_iff T r u).mpr ⟨hD'.1, h.1, h.2⟩
    · rw [pastGen_of_none hA hD]
      have hD' : ¬ (IsBorn T u ∧ birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)) := hD
      simp [preAliveSet, pAlive, pDead, pBirth, pLife]
      intro hr
      have hrinfo := (mem_aliveAt_iff T r u).mp hr
      have hbt_s : birthTime (treeLife T) u ≤ (s : ℝ) :=
        le_trans hrinfo.2.1 (by exact_mod_cast hrs)
      by_cases hcase : (s : ℝ) < birthTime (treeLife T) u + treeLife T u
      · exact hA ((mem_aliveAt_iff T s u).mpr ⟨hrinfo.1, hbt_s, hcase⟩)
      · exact hD' ⟨hrinfo.1, le_of_not_gt hcase⟩

end TreeMarkov

/-- Membership in `aliveAt` at a time `r ≤ s` is measurable for the past at `s`. -/
lemma measurableSet_treePast_mem_aliveAt {r s : ℝ≥0} (hrs : r ≤ s) (u : List Bool) :
    MeasurableSet[treePast s] {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) r} := by
  have heq : {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) r} =
      (pastGen s u) ⁻¹' TreeMarkov.preAliveSet r := by
    ext T
    rw [Set.mem_preimage]
    exact TreeMarkov.mem_aliveAt_iff_pastGen hrs u T
  rw [heq]
  exact (measurable_pastGen_treePast s u) (TreeMarkov.measurableSet_preAliveSet r)

/-- For `r ≤ s`, the event that the alive set at time `r` equals a fixed finite set is in the past
at `s`. -/
lemma measurableSet_treePast_aliveAt_eq {r s : ℝ≥0} (hrs : r ≤ s) (A : Finset (List Bool)) :
    MeasurableSet[treePast s] {T : Tree | aliveAt (treeLife T) (treeSplit T) r = A} := by
  classical
  have heq : {T : Tree | aliveAt (treeLife T) (treeSplit T) r = A} =
      ⋂ u : List Bool, {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) r ↔ u ∈ A} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h u
      simp [h]
    · intro h
      exact Set.ext fun u => h u
  rw [heq]
  refine MeasurableSet.iInter fun u => ?_
  by_cases hu : u ∈ A
  · have hset : {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) r ↔ u ∈ A} =
        {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) r} := by
      ext T
      simp [hu]
    rw [hset]
    exact measurableSet_treePast_mem_aliveAt hrs u
  · have hset : {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) r ↔ u ∈ A} =
        {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) r}ᶜ := by
      ext T
      simp [hu]
    rw [hset]
    exact (measurableSet_treePast_mem_aliveAt hrs u).compl

namespace TreeMarkov

private noncomputable def pastStep (s : ℝ≥0) (x : NodeData) : NodeData := by
  classical
  exact
    if pAlive x then
      if pBirth x ≤ (s : ℝ) then
        (true, false, pBirth x, (0 : ℝ), false)
      else
        (false, false, (0 : ℝ), (0 : ℝ), false)
    else if pDead x then
      if pBirth x ≤ (s : ℝ) ∧ (s : ℝ) < pBirth x + pLife x then
        (true, false, pBirth x, (0 : ℝ), false)
      else if pBirth x + pLife x ≤ (s : ℝ) then
        (false, true, pBirth x, pLife x, pSplit x)
      else
        (false, false, (0 : ℝ), (0 : ℝ), false)
    else
      (false, false, (0 : ℝ), (0 : ℝ), false)

private lemma measurable_pastStep (s : ℝ≥0) : Measurable (pastStep s) := by
  classical
  have hAlive : MeasurableSet {x : NodeData | pAlive x = true} := by
    simpa [Set.preimage, Set.mem_singleton_iff] using
      (measurable_pAlive (measurableSet_singleton true))
  have hDead : MeasurableSet {x : NodeData | pDead x = true} := by
    simpa [Set.preimage, Set.mem_singleton_iff] using
      (measurable_pDead (measurableSet_singleton true))
  have hle : MeasurableSet {x : NodeData | pBirth x ≤ (s : ℝ)} :=
    measurableSet_le measurable_pBirth measurable_const
  have hlts : MeasurableSet {x : NodeData | pBirth x ≤ (s : ℝ) ∧ (s : ℝ) < pBirth x + pLife x} :=
    hle.inter (measurableSet_lt measurable_const (measurable_pBirth.add measurable_pLife))
  have hdle : MeasurableSet {x : NodeData | pBirth x + pLife x ≤ (s : ℝ)} :=
    measurableSet_le (measurable_pBirth.add measurable_pLife) measurable_const
  have hA1 : Measurable fun x : NodeData => (true, false, pBirth x, (0 : ℝ), false) := by
    refine Measurable.prodMk measurable_const ?_
    refine Measurable.prodMk measurable_const ?_
    refine Measurable.prodMk measurable_pBirth ?_
    exact Measurable.prodMk measurable_const measurable_const
  have hD1 : Measurable fun x : NodeData => (false, true, pBirth x, pLife x, pSplit x) := by
    refine Measurable.prodMk measurable_const ?_
    refine Measurable.prodMk measurable_const ?_
    refine Measurable.prodMk measurable_pBirth ?_
    exact Measurable.prodMk measurable_pLife measurable_pSplit
  have h0 : Measurable fun _ : NodeData =>
      (false, false, (0 : ℝ), (0 : ℝ), false) := measurable_const
  have hAliveBranch : Measurable fun x : NodeData =>
      if pBirth x ≤ (s : ℝ) then
        (true, false, pBirth x, (0 : ℝ), false)
      else
        (false, false, (0 : ℝ), (0 : ℝ), false) :=
    Measurable.ite hle hA1 h0
  have hDeadBranch : Measurable fun x : NodeData =>
      if pBirth x ≤ (s : ℝ) ∧ (s : ℝ) < pBirth x + pLife x then
        (true, false, pBirth x, (0 : ℝ), false)
      else if pBirth x + pLife x ≤ (s : ℝ) then
        (false, true, pBirth x, pLife x, pSplit x)
      else
        (false, false, (0 : ℝ), (0 : ℝ), false) :=
    Measurable.ite hlts hA1 (Measurable.ite hdle hD1 h0)
  have hfun : pastStep s = fun x : NodeData =>
      if pAlive x then
        if pBirth x ≤ (s : ℝ) then
          (true, false, pBirth x, (0 : ℝ), false)
        else
          (false, false, (0 : ℝ), (0 : ℝ), false)
      else if pDead x then
        if pBirth x ≤ (s : ℝ) ∧ (s : ℝ) < pBirth x + pLife x then
          (true, false, pBirth x, (0 : ℝ), false)
        else if pBirth x + pLife x ≤ (s : ℝ) then
          (false, true, pBirth x, pLife x, pSplit x)
        else
          (false, false, (0 : ℝ), (0 : ℝ), false)
      else
        (false, false, (0 : ℝ), (0 : ℝ), false) := rfl
  rw [hfun]
  exact Measurable.ite hAlive hAliveBranch (Measurable.ite hDead hDeadBranch h0)

private lemma pastGen_eq_pastStep {s s' : ℝ≥0} (hs : s ≤ s') (u : List Bool) (T : Tree) :
    pastGen s u T = pastStep s (pastGen s' u T) := by
  classical
  by_cases hA' : u ∈ aliveAt (treeLife T) (treeSplit T) s'
  · rw [pastGen_of_alive hA']
    have hA'info := (mem_aliveAt_iff T s' u).mp hA'
    dsimp only [pastStep, pAlive, pDead, pBirth, pLife, pSplit]
    simp only [ite_true]
    by_cases hle : birthTime (treeLife T) u ≤ (s : ℝ)
    · have hA : u ∈ aliveAt (treeLife T) (treeSplit T) s := by
        rw [mem_aliveAt_iff]
        exact ⟨hA'info.1, hle, lt_of_le_of_lt hs hA'info.2.2⟩
      rw [pastGen_of_alive hA]
      simp [hle]
    · have hnotA : u ∉ aliveAt (treeLife T) (treeSplit T) s := by
        intro hA
        exact hle ((mem_aliveAt_iff T s u).mp hA).2.1
      have hnotD : ¬ DeadAt s u T := by
        rintro ⟨_, hD⟩
        have hslt : (s : ℝ) < birthTime (treeLife T) u + treeLife T u :=
          lt_of_le_of_lt hs hA'info.2.2
        linarith
      rw [pastGen_of_none hnotA hnotD]
      simp [hle]
  · by_cases hD' : DeadAt s' u T
    · rw [pastGen_of_dead hA' hD']
      have hD'info : IsBorn T u ∧ birthTime (treeLife T) u + treeLife T u ≤ (s' : ℝ) := hD'
      dsimp only [pastStep, pAlive, pDead, pBirth, pLife, pSplit]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      by_cases hAliveS : birthTime (treeLife T) u ≤ (s : ℝ) ∧
          (s : ℝ) < birthTime (treeLife T) u + treeLife T u
      · have hA : u ∈ aliveAt (treeLife T) (treeSplit T) s :=
          (mem_aliveAt_iff T s u).mpr ⟨hD'info.1, hAliveS.1, hAliveS.2⟩
        rw [pastGen_of_alive hA]
        simp [hAliveS]
      · by_cases hDeadS : birthTime (treeLife T) u + treeLife T u ≤ (s : ℝ)
        · have hnotA : u ∉ aliveAt (treeLife T) (treeSplit T) s := by
            intro hA
            exact hAliveS ((mem_aliveAt_iff T s u).mp hA).2
          have hD : DeadAt s u T := ⟨hD'info.1, hDeadS⟩
          rw [pastGen_of_dead hnotA hD]
          simp [hAliveS, hDeadS]
        · have hnotA : u ∉ aliveAt (treeLife T) (treeSplit T) s := by
            intro hA
            exact hAliveS ((mem_aliveAt_iff T s u).mp hA).2
          have hnotD : ¬ DeadAt s u T := by
            rintro ⟨_, h⟩
            exact hDeadS h
          rw [pastGen_of_none hnotA hnotD]
          simp [hAliveS, hDeadS]
    · rw [pastGen_of_none hA' hD']
      dsimp only [pastStep, pAlive, pDead]
      simp only [Bool.false_eq_true, ite_false]
      have hnotA : u ∉ aliveAt (treeLife T) (treeSplit T) s := by
        intro hA
        have hAinfo := (mem_aliveAt_iff T s u).mp hA
        have hbt_s' : birthTime (treeLife T) u ≤ (s' : ℝ) :=
          le_trans hAinfo.2.1 (by exact_mod_cast hs)
        by_cases hcase : (s' : ℝ) < birthTime (treeLife T) u + treeLife T u
        · exact hA' ((mem_aliveAt_iff T s' u).mpr ⟨hAinfo.1, hbt_s', hcase⟩)
        · exact hD' ⟨hAinfo.1, le_of_not_gt hcase⟩
      have hnotD : ¬ DeadAt s u T := by
        rintro ⟨hborn, hD⟩
        have hDle : birthTime (treeLife T) u + treeLife T u ≤ (s' : ℝ) :=
          le_trans hD (by exact_mod_cast hs)
        exact hD' ⟨hborn, hDle⟩
      rw [pastGen_of_none hnotA hnotD]

end TreeMarkov

/-- The past σ-field is monotone in time. -/
lemma treePast_mono : Monotone treePast := by
  intro s s' hs
  refine iSup_le fun u => ?_
  rw [← measurable_iff_comap_le]
  have hstep : Measurable (TreeMarkov.pastStep s) := TreeMarkov.measurable_pastStep s
  have hcomp : (pastGen s u) =
      (TreeMarkov.pastStep s) ∘ (pastGen s' u) := by
    funext T
    exact TreeMarkov.pastGen_eq_pastStep hs u T
  rw [hcomp]
  exact hstep.comp (measurable_pastGen_treePast s' u)

namespace TreeMarkov

/-- A finite set of words is prefix-free when no two distinct elements are comparable for the prefix
order. -/
private def IsPrefixFree (A : Finset (List Bool)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u <+: v → u = v

private abbrev ASub (A : Finset (List Bool)) := {v : List Bool // v ∈ A}

private def noPrefixSet (A : Finset (List Bool)) : Set (List Bool) :=
  {u | ∀ v ∈ A, ¬ v <+: u}

private abbrev NoPrefix (A : Finset (List Bool)) := ↥(noPrefixSet A)

private lemma exists_prefix_of_not_mem_noPrefix {A : Finset (List Bool)} {u : List Bool}
    (h : u ∉ noPrefixSet A) : ∃ v : ASub A, v.1 <+: u := by
  have h' : ∃ v ∈ A, v <+: u := by
    by_contra hcon
    exact h (by intro v hv hvpre; exact hcon ⟨v, hv, hvpre⟩)
  obtain ⟨v, hvA, hv⟩ := h'
  exact ⟨⟨v, hvA⟩, hv⟩

private noncomputable def blockV {A : Finset (List Bool)} (u : List Bool)
    (h : u ∉ noPrefixSet A) : ASub A :=
  Classical.choose (exists_prefix_of_not_mem_noPrefix h)

private noncomputable def blockW {A : Finset (List Bool)} (u : List Bool) (h : u ∉ noPrefixSet A) : List Bool :=
  u.drop (blockV u h).1.length

private lemma blockV_prefix {A : Finset (List Bool)} {u : List Bool} (h : u ∉ noPrefixSet A) :
    (blockV u h).1 <+: u := by
  simpa [blockV] using Classical.choose_spec (exists_prefix_of_not_mem_noPrefix h)

private lemma blockV_append_blockW {A : Finset (List Bool)} {u : List Bool} (h : u ∉ noPrefixSet A) :
    (blockV u h).1 ++ blockW u h = u :=
  (List.prefix_iff_eq_append.mp (blockV_prefix h))

private lemma blockV_eq_of_prefix {A : Finset (List Bool)} (hf : IsPrefixFree A)
    {u : List Bool} (h : u ∉ noPrefixSet A) (v : ASub A) (hv : v.1 <+: u) :
    blockV u h = v := by
  have h1 : (blockV u h).1 <+: u := blockV_prefix h
  have h2 : v.1 <+: u := hv
  rcases List.prefix_or_prefix_of_prefix h1 h2 with hle | hge
  · have hword : (blockV u h).1 = v.1 := hf _ (blockV u h).2 _ v.2 hle
    exact Subtype.ext hword
  · have hword : v.1 = (blockV u h).1 := hf _ v.2 _ (blockV u h).2 hge
    exact Subtype.ext hword.symm

private lemma blockV_append_notMem {A : Finset (List Bool)} (v : ASub A) (w : List Bool) :
    v.1 ++ w ∉ noPrefixSet A := by
  intro hmem
  exact hmem v.1 v.2 (List.prefix_append v.1 w)

private lemma blockV_of_append {A : Finset (List Bool)} (hf : IsPrefixFree A)
    (v : ASub A) (w : List Bool) :
    blockV (v.1 ++ w) (blockV_append_notMem v w) = v :=
  blockV_eq_of_prefix hf (blockV_append_notMem v w) v (List.prefix_append v.1 w)

private lemma blockW_of_append {A : Finset (List Bool)} (hf : IsPrefixFree A)
    (v : ASub A) (w : List Bool) :
    blockW (v.1 ++ w) (blockV_append_notMem v w) = w := by
  unfold blockW
  rw [show (blockV (v.1 ++ w) (blockV_append_notMem v w)).1 = v.1 from
    congrArg Subtype.val (blockV_of_append hf v w)]
  exact List.drop_left

private noncomputable def recon (A : Finset (List Bool))
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) (u : List Bool) : ℝ × Bool := by
  classical
  exact if h : u ∈ noPrefixSet A then X ⟨u, h⟩ else Y (blockV u h) (blockW u h)

private lemma recon_of_mem {A : Finset (List Bool)} {X : NoPrefix A → (ℝ × Bool)}
    {Y : ASub A → Tree} {u : List Bool} (h : u ∈ noPrefixSet A) :
    recon A X Y u = X ⟨u, h⟩ := by
  classical
  unfold recon
  rw [dite_eq_left h]

private lemma recon_of_not_mem {A : Finset (List Bool)} {X : NoPrefix A → (ℝ × Bool)}
    {Y : ASub A → Tree} {u : List Bool} (h : u ∉ noPrefixSet A) :
    recon A X Y u = Y (blockV u h) (blockW u h) := by
  classical
  unfold recon
  rw [dite_eq_right h]

private lemma recon_inv_left (A : Finset (List Bool)) (T : Tree) (u : List Bool) :
    recon A (fun o : NoPrefix A => T o.1) (fun v : ASub A => subtree v.1 T) u = T u := by
  classical
  by_cases h : u ∈ noPrefixSet A
  · rw [recon_of_mem h]
  · rw [recon_of_not_mem h]
    change T ((blockV u h).1 ++ blockW u h) = T u
    rw [blockV_append_blockW h]

private lemma recon_inv_right (A : Finset (List Bool)) (hf : IsPrefixFree A)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) :
    (fun o : NoPrefix A =>
        recon A X Y o.1) = X ∧
      (fun v : ASub A => subtree v.1 (recon A X Y)) = Y := by
  classical
  constructor
  · funext o
    rw [recon_of_mem o.2]
  · funext v w
    have h : v.1 ++ w ∉ noPrefixSet A := blockV_append_notMem v w
    change recon A X Y (v.1 ++ w) = Y v w
    rw [recon_of_not_mem h, blockV_of_append hf v w, blockW_of_append hf v w]

private noncomputable def reconFun (A : Finset (List Bool)) :
    (NoPrefix A → (ℝ × Bool)) × (ASub A → Tree) → Tree :=
  fun p => recon A p.1 p.2

private noncomputable def invReconFun (A : Finset (List Bool)) :
    Tree → (NoPrefix A → (ℝ × Bool)) × (ASub A → Tree) :=
  fun T => (fun o : NoPrefix A => T o.1, fun v : ASub A => subtree v.1 T)

private lemma reconFun_left_inv (A : Finset (List Bool)) :
    Function.LeftInverse (reconFun A) (invReconFun A) := by
  intro T
  funext u
  exact recon_inv_left A T u

private lemma reconFun_right_inv (A : Finset (List Bool)) (hf : IsPrefixFree A) :
    Function.RightInverse (reconFun A) (invReconFun A) := by
  intro p
  obtain ⟨X, Y⟩ := p
  have h := recon_inv_right A hf X Y
  exact Prod.ext h.1 h.2

private lemma measurable_reconFun (A : Finset (List Bool)) : Measurable (reconFun A) := by
  classical
  refine measurable_pi_iff.mpr fun u => ?_
  by_cases h : u ∈ noPrefixSet A
  · have hfun : (fun p : (NoPrefix A → (ℝ × Bool)) × (ASub A → Tree) =>
        reconFun A p u) = fun p => p.1 ⟨u, h⟩ := by
      funext p
      exact recon_of_mem h
    rw [hfun]
    exact (measurable_pi_apply (⟨u, h⟩ : NoPrefix A)).comp measurable_fst
  · have hfun : (fun p : (NoPrefix A → (ℝ × Bool)) × (ASub A → Tree) =>
        reconFun A p u) = fun p => p.2 (blockV u h) (blockW u h) := by
      funext p
      exact recon_of_not_mem h
    rw [hfun]
    have hinner : Measurable fun Y : ASub A → Tree => Y (blockV u h) :=
      measurable_pi_apply (blockV u h)
    have houter : Measurable fun T : Tree => T (blockW u h) :=
      measurable_pi_apply (blockW u h)
    exact (houter.comp hinner).comp measurable_snd

private lemma measurable_invReconFun (A : Finset (List Bool)) : Measurable (invReconFun A) := by
  classical
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_iff.mpr fun o => ?_
    exact (measurable_pi_apply o.1 : Measurable fun T : Tree => T o.1)
  · refine measurable_pi_iff.mpr fun v => ?_
    refine measurable_pi_iff.mpr fun w => ?_
    change Measurable fun T : Tree => T (v.1 ++ w)
    exact measurable_pi_apply (v.1 ++ w)

private noncomputable def reconEquiv (A : Finset (List Bool)) (hf : IsPrefixFree A) :
    (NoPrefix A → (ℝ × Bool)) × (ASub A → Tree) ≃ᵐ Tree where
  toEquiv :=
    { toFun := reconFun A
      invFun := invReconFun A
      left_inv := reconFun_right_inv A hf
      right_inv := reconFun_left_inv A }
  measurable_toFun := measurable_reconFun A
  measurable_invFun := measurable_invReconFun A

private lemma reconEquiv_apply (A : Finset (List Bool)) (hf : IsPrefixFree A)
    (p : (NoPrefix A → (ℝ × Bool)) × (ASub A → Tree)) :
    reconEquiv A hf p = reconFun A p := rfl

end TreeMarkov

namespace TreeMarkov

private noncomputable def finiteO (A : Finset (List Bool)) (s : Finset (List Bool)) :
    Finset (NoPrefix A) :=
  s.preimage Subtype.val (by
    intro x _ y _ h
    exact Subtype.ext h)

private lemma mem_finiteO {A : Finset (List Bool)} {s : Finset (List Bool)} {o : NoPrefix A} :
    o ∈ finiteO A s ↔ o.1 ∈ s :=
  Finset.mem_preimage

private lemma append_pair_injective {A : Finset (List Bool)} (hf : IsPrefixFree A) :
    Function.Injective (fun p : ASub A × List Bool => p.1.1 ++ p.2) := by
  rintro ⟨v, w⟩ ⟨v', w'⟩ h
  change v.1 ++ w = v'.1 ++ w' at h
  have hv : v.1 <+: v'.1 ++ w' := by
    rw [← h]
    exact List.prefix_append v.1 w
  have hv' : v'.1 <+: v'.1 ++ w' := List.prefix_append v'.1 w'
  rcases List.prefix_or_prefix_of_prefix hv hv' with hle | hge
  · have hword : v.1 = v'.1 := hf _ v.2 _ v'.2 hle
    have hvEq : v = v' := Subtype.ext hword
    have hw : w = w' := by
      have h2 : v'.1 ++ w = v'.1 ++ w' := by simpa [hvEq] using h
      exact List.append_cancel_left h2
    exact Prod.ext hvEq hw
  · have hword : v'.1 = v.1 := hf _ v'.2 _ v.2 hge
    have hvEq : v = v' := Subtype.ext hword.symm
    have hw : w = w' := by
      have h2 : v'.1 ++ w = v'.1 ++ w' := by simpa [hvEq] using h
      exact List.append_cancel_left h2
    exact Prod.ext hvEq hw

private noncomputable def finiteB (A : Finset (List Bool)) (hf : IsPrefixFree A)
    (s : Finset (List Bool)) : Finset (ASub A × List Bool) :=
  s.preimage (fun p : ASub A × List Bool => p.1.1 ++ p.2)
    (fun _ _ _ _ h => append_pair_injective hf h)

private lemma mem_finiteB {A : Finset (List Bool)} (hf : IsPrefixFree A)
    {s : Finset (List Bool)} {p : ASub A × List Bool} :
    p ∈ finiteB A hf s ↔ p.1.1 ++ p.2 ∈ s :=
  Finset.mem_preimage

private noncomputable def sv (A : Finset (List Bool)) (hf : IsPrefixFree A)
    (s : Finset (List Bool)) (v : ASub A) : Finset (List Bool) :=
  (finiteB A hf s).filter (fun p => p.1 = v) |>.image (fun p => p.2)

private lemma mem_sv {A : Finset (List Bool)} (hf : IsPrefixFree A)
    {s : Finset (List Bool)} {v : ASub A} {w : List Bool} :
    w ∈ sv A hf s v ↔ (v, w) ∈ finiteB A hf s := by
  classical
  unfold sv
  constructor
  · intro hw
    rw [Finset.mem_image] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    rw [Finset.mem_filter] at hp
    obtain ⟨hpB, hpv⟩ := hp
    have hp_eq : p = (v, p.2) := by
      rcases p with ⟨v', w'⟩
      change (v', w') = (v, w')
      exact Prod.ext hpv rfl
    rw [← hp_eq]
    exact hpB
  · intro hp
    rw [Finset.mem_image]
    refine ⟨(v, w), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨hp, rfl⟩

end TreeMarkov

namespace TreeMarkov

private lemma reconEquiv_preimage_pi {A : Finset (List Bool)} (hf : IsPrefixFree A)
    (s : Finset (List Bool)) (t : List Bool → Set (ℝ × Bool)) :
    (reconEquiv A hf) ⁻¹' (Set.pi (↑s) t) =
      (Set.pi (↑(finiteO A s)) (fun o => t o.1)) ×ˢ
      (Set.univ.pi (fun v : ASub A =>
        Set.pi (↑(sv A hf s v))
          (fun w => t (v.1 ++ w)))) := by
  classical
  ext p
  rcases p with ⟨X, Y⟩
  simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
    Set.mem_univ, true_implies]
  constructor
  · intro H
    constructor
    · intro o ho
      have hos : o.1 ∈ s := (mem_finiteO).mp ho
      have hrec : reconEquiv A hf (X, Y) o.1 = X o := by
        rw [reconEquiv_apply]
        change recon A X Y o.1 = X o
        rw [recon_of_mem o.2]
      rw [← hrec]
      exact H o.1 hos
    · intro v w hw
      have hmemB : (v, w) ∈ finiteB A hf s := (mem_sv hf).mp hw
      have hsv : v.1 ++ w ∈ s := (mem_finiteB hf).mp hmemB
      have hnot : v.1 ++ w ∉ noPrefixSet A := blockV_append_notMem v w
      have hrec : reconEquiv A hf (X, Y) (v.1 ++ w) = Y v w := by
        rw [reconEquiv_apply]
        change recon A X Y (v.1 ++ w) = Y v w
        rw [recon_of_not_mem hnot, blockV_of_append hf v w, blockW_of_append hf v w]
      rw [← hrec]
      exact H (v.1 ++ w) hsv
  · intro ⟨HX, HY⟩ u hu
    by_cases h : u ∈ noPrefixSet A
    · have hrec : reconEquiv A hf (X, Y) u = X ⟨u, h⟩ := by
        rw [reconEquiv_apply]
        change recon A X Y u = X ⟨u, h⟩
        rw [recon_of_mem h]
      rw [hrec]
      exact HX ⟨u, h⟩ ((mem_finiteO).mpr hu)
    · have hrec : reconEquiv A hf (X, Y) u = Y (blockV u h) (blockW u h) := by
        rw [reconEquiv_apply]
        change recon A X Y u = Y (blockV u h) (blockW u h)
        rw [recon_of_not_mem h]
      rw [hrec]
      have hmemB : (blockV u h, blockW u h) ∈ finiteB A hf s := by
        rw [mem_finiteB hf, blockV_append_blockW h]
        exact hu
      have hY := HY (blockV u h) (blockW u h) ((mem_sv hf).mpr hmemB)
      rwa [blockV_append_blockW h] at hY

end TreeMarkov

namespace TreeMarkov

private instance treeLaw_isProbabilityMeasure : IsProbabilityMeasure treeLaw := by
  unfold treeLaw
  infer_instance

private noncomputable def muO (A : Finset (List Bool)) : Measure (NoPrefix A → (ℝ × Bool)) :=
  Measure.infinitePi (fun _ : NoPrefix A => pairLaw)

private noncomputable def muY (A : Finset (List Bool)) : Measure (ASub A → Tree) :=
  Measure.pi (fun _ : ASub A => treeLaw)

private instance muO_isProbabilityMeasure (A : Finset (List Bool)) :
    IsProbabilityMeasure (muO A) := by
  unfold muO
  infer_instance

private instance muY_isProbabilityMeasure (A : Finset (List Bool)) :
    IsProbabilityMeasure (muY A) := by
  unfold muY
  infer_instance

private lemma prod_finiteO_sv {A : Finset (List Bool)} (hf : IsPrefixFree A)
    (s : Finset (List Bool)) (f : List Bool → ℝ≥0∞) :
    (∏ o ∈ finiteO A s, f o.1) *
      (∏ v : ASub A, ∏ w ∈ sv A hf s v, f (v.1 ++ w)) =
    ∏ u ∈ s, f u := by
  classical
  have hOprod : (∏ o ∈ finiteO A s, f o.1) =
      ∏ u ∈ s.filter (fun u => u ∈ noPrefixSet A), f u := by
    refine Finset.prod_bij
      (s := finiteO A s)
      (t := s.filter (fun u => u ∈ noPrefixSet A))
      (f := fun o : NoPrefix A => f o.1)
      (g := f)
      (fun o _ => o.1) ?_ ?_ ?_ ?_
    · intro o ho
      exact Finset.mem_filter.mpr ⟨(mem_finiteO).mp ho, o.2⟩
    · intro o₁ _ o₂ _ h
      exact Subtype.ext h
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨huS, huNP⟩ := hu
      refine ⟨⟨u, huNP⟩, (mem_finiteO).mpr huS, rfl⟩
    · intro o _
      rfl
  have hBprod : (∏ p ∈ finiteB A hf s, f (p.1.1 ++ p.2)) =
      ∏ u ∈ s.filter (fun u => u ∉ noPrefixSet A), f u := by
    refine Finset.prod_bij
      (s := finiteB A hf s)
      (t := s.filter (fun u => u ∉ noPrefixSet A))
      (f := fun p : ASub A × List Bool => f (p.1.1 ++ p.2))
      (g := f)
      (fun p _ => p.1.1 ++ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter]
      exact ⟨(mem_finiteB hf).mp hp, blockV_append_notMem p.1 p.2⟩
    · intro p₁ _ p₂ _ h
      exact append_pair_injective hf h
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨huS, huNP⟩ := hu
      refine ⟨(blockV u huNP, blockW u huNP), ?_, blockV_append_blockW huNP⟩
      rw [mem_finiteB hf, blockV_append_blockW huNP]
      exact huS
    · intro p _
      rfl
  have hSigma : (∏ p ∈ finiteB A hf s, f (p.1.1 ++ p.2)) =
      ∏ v : ASub A, ∏ w ∈ sv A hf s v, f (v.1 ++ w) := by
    have h := Finset.prod_finset_product (finiteB A hf s) Finset.univ (sv A hf s)
      (fun p : ASub A × List Bool => by
        constructor
        · intro hp
          exact ⟨Finset.mem_univ p.1, (mem_sv hf).mpr hp⟩
        · rintro ⟨_, hw⟩
          exact (mem_sv hf).mp hw)
      (f := fun p : ASub A × List Bool => f (p.1.1 ++ p.2))
    simpa using h
  rw [hOprod, ← hSigma, hBprod]
  exact Finset.prod_filter_mul_prod_filter_not s (fun u => u ∈ noPrefixSet A) f

private lemma measure_recon (A : Finset (List Bool)) (hf : IsPrefixFree A) :
    ((muO A).prod (muY A)).map (reconEquiv A hf) = treeLaw := by
  classical
  refine Measure.eq_infinitePi (μ := fun _ : List Bool => pairLaw) ?_
  intro s t ht
  have hS : MeasurableSet (Set.pi (↑s) t : Set (List Bool → (ℝ × Bool))) :=
    MeasurableSet.pi (Finset.countable_toSet s) (fun i _ => ht i)
  rw [Measure.map_apply (reconEquiv A hf).measurable hS, reconEquiv_preimage_pi hf s t,
    Measure.prod_prod]
  have hO : muO A (Set.pi (↑(finiteO A s)) (fun o => t o.1)) =
      ∏ o ∈ finiteO A s, pairLaw (t o.1) := by
    unfold muO
    exact Measure.infinitePi_pi (fun _ : NoPrefix A => pairLaw)
      (s := finiteO A s) (t := fun o => t o.1) (fun o _ => ht o.1)
  have hY : muY A (Set.univ.pi (fun v : ASub A =>
        Set.pi (↑(sv A hf s v)) (fun w => t (v.1 ++ w)))) =
      ∏ v : ASub A, treeLaw (Set.pi (↑(sv A hf s v)) (fun w => t (v.1 ++ w))) := by
    unfold muY
    exact Measure.pi_pi (fun _ : ASub A => treeLaw) _
  have hterm : ∀ v : ASub A,
      treeLaw (Set.pi (↑(sv A hf s v)) (fun w => t (v.1 ++ w))) =
        ∏ w ∈ sv A hf s v, pairLaw (t (v.1 ++ w)) := by
    intro v
    unfold treeLaw
    exact Measure.infinitePi_pi (fun _ : List Bool => pairLaw)
      (s := sv A hf s v) (t := fun w => t (v.1 ++ w))
      (fun w _ => ht (v.1 ++ w))
  rw [hO, hY]
  simp_rw [hterm]
  exact prod_finiteO_sv hf s (fun u => pairLaw (t u))

private lemma treeLaw_eq_prod_preimage {A : Finset (List Bool)} (hf : IsPrefixFree A)
    {S : Set Tree} (hS : MeasurableSet S) :
    treeLaw S = ((muO A).prod (muY A)) ((reconEquiv A hf) ⁻¹' S) := by
  rw [← measure_recon A hf, Measure.map_apply (reconEquiv A hf).measurable hS]

end TreeMarkov

namespace TreeMarkov

private lemma treePast_eq_comap (s : ℝ≥0) :
    treePast s =
      MeasurableSpace.comap (fun T (u : List Bool) => pastGen s u T) inferInstance := by
  exact (MeasurableSpace.comap_process_pi (fun (u : List Bool) (T : Tree) => pastGen s u T)).symm

private lemma mem_of_eq_pastGen {s : ℝ≥0} {T T' : Tree}
    (h : ∀ u : List Bool, pastGen s u T = pastGen s u T')
    {E : Set Tree} (hE : MeasurableSet[treePast s] E) : T ∈ E ↔ T' ∈ E := by
  rw [treePast_eq_comap s] at hE
  obtain ⟨E', hE', hpre⟩ := MeasurableSpace.measurableSet_comap.mp hE
  have hobs : (fun u : List Bool => pastGen s u T) = (fun u : List Bool => pastGen s u T') :=
    funext h
  have hA : (T ∈ E) ↔ ((fun u : List Bool => pastGen s u T) ∈ E') := by
    rw [← hpre]
    rfl
  have hB : (T' ∈ E) ↔ ((fun u : List Bool => pastGen s u T') ∈ E') := by
    rw [← hpre]
    rfl
  rw [hA, hB, hobs]

private def PosTree : Set Tree := {T | ∀ u, 0 < treeLife T u}

private lemma measure_treeLife_le_zero (u : List Bool) :
    treeLaw {T : Tree | treeLife T u ≤ 0} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × Bool | p.1 ≤ 0} :=
    measurableSet_le measurable_fst measurable_const
  have hpre : {T : Tree | treeLife T u ≤ 0} =
      (fun T : Tree => T u) ⁻¹' {p : ℝ × Bool | p.1 ≤ 0} := by
    ext T
    simp [treeLife]
  rw [hpre, ← Measure.map_apply (measurable_pi_apply u) hmeas]
  have hmap : treeLaw.map (fun T : Tree => T u) = pairLaw := by
    unfold treeLaw
    exact Measure.infinitePi_map_eval (fun _ : List Bool => pairLaw) u
  rw [hmap]
  unfold pairLaw
  have hprod : {p : ℝ × Bool | p.1 ≤ 0} = Set.Iic (0 : ℝ) ×ˢ Set.univ := by
    ext p
    simp
  rw [hprod, Measure.prod_prod, expMeasure_two_Iic_zero]
  simp

private lemma treeLaw_compl_PosTree : treeLaw PosTreeᶜ = 0 := by
  have hset : PosTreeᶜ = ⋃ u : List Bool, {T : Tree | treeLife T u ≤ 0} := by
    ext T
    simp [PosTree, not_forall, not_lt]
  rw [hset]
  exact measure_iUnion_null fun u => measure_treeLife_le_zero u

end TreeMarkov

namespace TreeMarkov

private lemma noPrefix_of_prefix {A : Finset (List Bool)} {u v : List Bool}
    (hu : u ∈ noPrefixSet A) (hv : v <+: u) : v ∈ noPrefixSet A := by
  intro a ha hap
  exact hu a ha (List.IsPrefix.trans hap hv)

private noncomputable def extendO (A : Finset (List Bool)) (s : ℝ≥0)
    (X : NoPrefix A → (ℝ × Bool)) : Tree :=
  recon A X (fun _ : ASub A => fun _ : List Bool => ((s : ℝ) + 1, false))

private lemma recon_eq_extendO_of_noPrefix {A : Finset (List Bool)} (s : ℝ≥0)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) {u : List Bool}
    (hu : u ∈ noPrefixSet A) :
    recon A X Y u = extendO A s X u := by
  rw [recon_of_mem hu]
  unfold extendO
  rw [recon_of_mem hu]

private lemma bornAt_recon_eq_extendO {A : Finset (List Bool)} (s : ℝ≥0)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) {u : List Bool}
    (hu : u ∈ noPrefixSet A) :
    IsBorn (recon A X Y) u ↔ IsBorn (extendO A s X) u := by
  constructor
  · intro hb k hk
    have hw : u.take k <+: u := List.take_prefix k u
    have hwNP : u.take k ∈ noPrefixSet A := noPrefix_of_prefix hu hw
    have hcoord : recon A X Y (u.take k) = extendO A s X (u.take k) :=
      recon_eq_extendO_of_noPrefix s X Y hwNP
    have hs := congrArg Prod.snd hcoord
    change (extendO A s X (u.take k)).2 = true
    rw [← hs]
    exact hb k hk
  · intro hb k hk
    have hw : u.take k <+: u := List.take_prefix k u
    have hwNP : u.take k ∈ noPrefixSet A := noPrefix_of_prefix hu hw
    have hcoord : recon A X Y (u.take k) = extendO A s X (u.take k) :=
      recon_eq_extendO_of_noPrefix s X Y hwNP
    have hs := congrArg Prod.snd hcoord
    change (recon A X Y (u.take k)).2 = true
    rw [hs]
    exact hb k hk

private lemma birthTime_recon_eq_extendO {A : Finset (List Bool)} (s : ℝ≥0)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) {u : List Bool}
    (hu : u ∈ noPrefixSet A) :
    birthTime (treeLife (recon A X Y)) u = birthTime (treeLife (extendO A s X)) u := by
  unfold birthTime
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < u.length := Finset.mem_range.mp hk
  have hw : u.take k <+: u := List.take_prefix k u
  have hwNP : u.take k ∈ noPrefixSet A := noPrefix_of_prefix hu hw
  have hcoord : recon A X Y (u.take k) = extendO A s X (u.take k) :=
    recon_eq_extendO_of_noPrefix s X Y hwNP
  have hs := congrArg Prod.fst hcoord
  simpa [treeLife] using hs

private lemma life_recon_eq_extendO {A : Finset (List Bool)} (s : ℝ≥0)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) {u : List Bool}
    (hu : u ∈ noPrefixSet A) :
    treeLife (recon A X Y) u = treeLife (extendO A s X) u :=
  congrArg Prod.fst (recon_eq_extendO_of_noPrefix s X Y hu)

private lemma split_recon_eq_extendO {A : Finset (List Bool)} (s : ℝ≥0)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) {u : List Bool}
    (hu : u ∈ noPrefixSet A) :
    treeSplit (recon A X Y) u = treeSplit (extendO A s X) u :=
  congrArg Prod.snd (recon_eq_extendO_of_noPrefix s X Y hu)

private lemma aliveAt_recon_eq_extendO {A : Finset (List Bool)} (s : ℝ≥0)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) {u : List Bool}
    (hu : u ∈ noPrefixSet A) :
    u ∈ aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s ↔
      u ∈ aliveAt (treeLife (extendO A s X)) (treeSplit (extendO A s X)) s := by
  rw [mem_aliveAt_iff, mem_aliveAt_iff]
  rw [bornAt_recon_eq_extendO s X Y hu,
    birthTime_recon_eq_extendO s X Y hu, life_recon_eq_extendO s X Y hu]

private lemma pastGen_recon_eq_extendO_of_noPrefix {A : Finset (List Bool)} (s : ℝ≥0)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) {u : List Bool}
    (hu : u ∈ noPrefixSet A) :
    pastGen s u (recon A X Y) = pastGen s u (extendO A s X) := by
  classical
  have halive := aliveAt_recon_eq_extendO s X Y hu
  have hborn := bornAt_recon_eq_extendO s X Y hu
  have hbt := birthTime_recon_eq_extendO s X Y hu
  have hlife := life_recon_eq_extendO s X Y hu
  have hsplit := split_recon_eq_extendO s X Y hu
  by_cases hA : u ∈ aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s
  · have hA' : u ∈ aliveAt (treeLife (extendO A s X)) (treeSplit (extendO A s X)) s :=
      halive.mp hA
    rw [pastGen_of_alive hA, pastGen_of_alive hA', hbt]
  · have hA' : u ∉ aliveAt (treeLife (extendO A s X)) (treeSplit (extendO A s X)) s :=
      fun h => hA (halive.mpr h)
    by_cases hD : DeadAt s u (recon A X Y)
    · have hD' : DeadAt s u (extendO A s X) := by
        unfold DeadAt at hD ⊢
        rw [← hborn, ← hbt, ← hlife]
        exact hD
      rw [pastGen_of_dead hA hD, pastGen_of_dead hA' hD', hbt, hlife, hsplit]
    · have hD' : ¬ DeadAt s u (extendO A s X) := by
        intro hD'
        apply hD
        unfold DeadAt at hD' ⊢
        rw [hborn, hbt, hlife]
        exact hD'
      rw [pastGen_of_none hA hD, pastGen_of_none hA' hD']

private lemma birthTime_recon_v {A : Finset (List Bool)} (hf : IsPrefixFree A)
    (s : ℝ≥0) (v : ASub A) (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) :
    birthTime (treeLife (recon A X Y)) v.1 =
      birthTime (treeLife (extendO A s X)) v.1 := by
  unfold birthTime
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < v.1.length := Finset.mem_range.mp hk
  have hw : v.1.take k <+: v.1 := List.take_prefix k v.1
  have hwNP : v.1.take k ∈ noPrefixSet A := by
    intro a ha hap
    have hav : a <+: v.1 := List.IsPrefix.trans hap hw
    have haeq : a = v.1 := hf _ ha _ v.2 hav
    subst haeq
    have hlen := hap.length_le
    rw [List.length_take] at hlen
    omega
  have hcoord : recon A X Y (v.1.take k) = extendO A s X (v.1.take k) :=
    recon_eq_extendO_of_noPrefix s X Y hwNP
  have hfst := congrArg Prod.fst hcoord
  simpa [treeLife] using hfst

private lemma subtree_recon {A : Finset (List Bool)} (hf : IsPrefixFree A)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) (v : ASub A) :
    subtree v.1 (recon A X Y) = Y v :=
  congrFun (recon_inv_right A hf X Y).2 v

private lemma treeShift_recon_v {A : Finset (List Bool)} (hf : IsPrefixFree A)
    (s : ℝ≥0) (v : ASub A) (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) :
    treeShift s v.1 (recon A X Y) =
      shiftHead ((s : ℝ) - birthTime (treeLife (extendO A s X)) v.1) (Y v) := by
  unfold treeShift
  rw [birthTime_recon_v hf s v X Y, subtree_recon hf X Y v]

end TreeMarkov

namespace TreeMarkov

private lemma birthTime_nonneg {l : List Bool → ℝ} (hl : ∀ u, 0 < l u) (u : List Bool) :
    0 ≤ birthTime l u := by
  unfold birthTime
  exact Finset.sum_nonneg fun k _ => le_of_lt (hl _)

private lemma life_recon_v {A : Finset (List Bool)} (hf : IsPrefixFree A)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) (v : ASub A) :
    treeLife (recon A X Y) v.1 = treeLife (Y v) [] := by
  have h := congrFun (subtree_recon hf X Y v) []
  have h' := congrArg Prod.fst h
  simpa [subtree, treeLife] using h'

private lemma bornAt_recon_v {A : Finset (List Bool)} (hf : IsPrefixFree A)
    (s : ℝ≥0) (v : ASub A) (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) :
    IsBorn (recon A X Y) v.1 ↔ IsBorn (extendO A s X) v.1 := by
  constructor
  · intro hb k hk
    have hw : v.1.take k <+: v.1 := List.take_prefix k v.1
    have hwNP : v.1.take k ∈ noPrefixSet A := by
      intro a ha hap
      have hav : a <+: v.1 := List.IsPrefix.trans hap hw
      have haeq : a = v.1 := hf _ ha _ v.2 hav
      subst haeq
      have hlen := hap.length_le
      rw [List.length_take] at hlen
      omega
    have hcoord : recon A X Y (v.1.take k) = extendO A s X (v.1.take k) :=
      recon_eq_extendO_of_noPrefix s X Y hwNP
    have hs := congrArg Prod.snd hcoord
    change (extendO A s X (v.1.take k)).2 = true
    rw [← hs]
    exact hb k hk
  · intro hb k hk
    have hw : v.1.take k <+: v.1 := List.take_prefix k v.1
    have hwNP : v.1.take k ∈ noPrefixSet A := by
      intro a ha hap
      have hav : a <+: v.1 := List.IsPrefix.trans hap hw
      have haeq : a = v.1 := hf _ ha _ v.2 hav
      subst haeq
      have hlen := hap.length_le
      rw [List.length_take] at hlen
      omega
    have hcoord : recon A X Y (v.1.take k) = extendO A s X (v.1.take k) :=
      recon_eq_extendO_of_noPrefix s X Y hwNP
    have hs := congrArg Prod.snd hcoord
    change (recon A X Y (v.1.take k)).2 = true
    rw [hs]
    exact hb k hk

private noncomputable def cOf (A : Finset (List Bool)) (s : ℝ≥0)
    (X : NoPrefix A → (ℝ × Bool)) (v : ASub A) : ℝ :=
  (s : ℝ) - birthTime (treeLife (extendO A s X)) v.1

private noncomputable def CA (A : Finset (List Bool)) (s : ℝ≥0)
    (X : NoPrefix A → (ℝ × Bool)) : Prop :=
  aliveAt (treeLife (extendO A s X)) (treeSplit (extendO A s X)) s = A

private lemma extendO_posTree {A : Finset (List Bool)} (s : ℝ≥0)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree)
    (hpos : recon A X Y ∈ PosTree) : extendO A s X ∈ PosTree := by
  intro u
  by_cases hu : u ∈ noPrefixSet A
  · have hlife : treeLife (extendO A s X) u = treeLife (recon A X Y) u :=
      (congrArg Prod.fst (recon_eq_extendO_of_noPrefix s X Y hu)).symm
    rw [hlife]
    exact hpos u
  · have hval : extendO A s X u = ((s : ℝ) + 1, false) := by
      unfold extendO
      rw [recon_of_not_mem hu]
    change 0 < (extendO A s X u).1
    rw [hval]
    change 0 < (s : ℝ) + 1
    positivity

private lemma life_extendO_of_mem_A {A : Finset (List Bool)} {s : ℝ≥0}
    (X : NoPrefix A → (ℝ × Bool)) {w : List Bool} (hwA : w ∈ A) :
    treeLife (extendO A s X) w = (s : ℝ) + 1 := by
  have hwNP : w ∉ noPrefixSet A := by
    intro h
    exact h w hwA (List.prefix_refl w)
  have hval : extendO A s X w = ((s : ℝ) + 1, false) := by
    unfold extendO
    rw [recon_of_not_mem hwNP]
  change (extendO A s X w).1 = (s : ℝ) + 1
  rw [hval]

private lemma aliveAt_recon_eq_iff {A : Finset (List Bool)} (hf : IsPrefixFree A)
    (s : ℝ≥0) (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree)
    (hpos : recon A X Y ∈ PosTree) :
    aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s = A ↔
      CA A s X ∧ ∀ v : ASub A, cOf A s X v < treeLife (Y v) [] := by
  classical
  have hposE : extendO A s X ∈ PosTree := extendO_posTree s X Y hpos
  constructor
  · intro hT
    have hCA : CA A s X := by
      ext w
      by_cases hw : w ∈ noPrefixSet A
      · have h1 := aliveAt_recon_eq_extendO s X Y hw
        have h2 : w ∈ aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s ↔
            w ∈ A := by
          rw [hT]
          simp
        exact h1.symm.trans h2
      · by_cases hwA : w ∈ A
        · have hwT : w ∈ aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s := by
            rw [hT]
            simpa using hwA
          have hwT' := (mem_aliveAt_iff (recon A X Y) s w).mp hwT
          have hborn : IsBorn (extendO A s X) w :=
            (bornAt_recon_v hf s ⟨w, hwA⟩ X Y).mp hwT'.1
          have hbt_eq : birthTime (treeLife (extendO A s X)) w =
              birthTime (treeLife (recon A X Y)) w :=
            (birthTime_recon_v hf s ⟨w, hwA⟩ X Y).symm
          have hbt_le : birthTime (treeLife (extendO A s X)) w ≤ (s : ℝ) := by
            rw [hbt_eq]
            exact hwT'.2.1
          have hbt_nonneg : 0 ≤ birthTime (treeLife (extendO A s X)) w :=
            birthTime_nonneg hposE w
          have hlt : (s : ℝ) < birthTime (treeLife (extendO A s X)) w +
              treeLife (extendO A s X) w := by
            have hlife : treeLife (extendO A s X) w = (s : ℝ) + 1 :=
              life_extendO_of_mem_A X hwA
            rw [hlife]
            linarith
          have hwE : w ∈ aliveAt (treeLife (extendO A s X))
              (treeSplit (extendO A s X)) s :=
            (mem_aliveAt_iff (extendO A s X) s w).mpr ⟨hborn, hbt_le, hlt⟩
          exact ⟨fun _ => by simpa using hwA, fun _ => hwE⟩
        · have hwE : w ∉ aliveAt (treeLife (extendO A s X))
              (treeSplit (extendO A s X)) s := by
            intro hwAlive
            have hne : (blockV w hw).1 ≠ w := by
              intro heq
              exact hwA (heq ▸ (blockV w hw).2)
            have hle := birthTime_lt_of_prefix hposE (blockV_prefix hw) hne
            have hlife_v : treeLife (extendO A s X) (blockV w hw).1 = (s : ℝ) + 1 :=
              life_extendO_of_mem_A X (blockV w hw).2
            have hbt_v_nonneg : 0 ≤ birthTime (treeLife (extendO A s X)) (blockV w hw).1 :=
              birthTime_nonneg hposE _
            have hbt_w : (s : ℝ) < birthTime (treeLife (extendO A s X)) w := by
              rw [hlife_v] at hle
              linarith
            have hwInfo := (mem_aliveAt_iff (extendO A s X) s w).mp hwAlive
            linarith [hwInfo.2.1]
          exact ⟨fun h => (hwE h).elim, fun h => (hwA h).elim⟩
    refine ⟨hCA, fun v => ?_⟩
    have hvT : v.1 ∈ aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s := by
      rw [hT]
      simp
    have hvInfo := (mem_aliveAt_iff (recon A X Y) s v.1).mp hvT
    have hbt_eq : birthTime (treeLife (extendO A s X)) v.1 =
        birthTime (treeLife (recon A X Y)) v.1 :=
      (birthTime_recon_v hf s v X Y).symm
    have hlife_eq : treeLife (recon A X Y) v.1 = treeLife (Y v) [] :=
      life_recon_v hf X Y v
    unfold cOf
    rw [hbt_eq, ← hlife_eq]
    linarith [hvInfo.2.1, hvInfo.2.2]
  · intro ⟨hCA, hl⟩
    ext w
    by_cases hw : w ∈ noPrefixSet A
    · have h1 := aliveAt_recon_eq_extendO s X Y hw
      have h2 : w ∈ aliveAt (treeLife (extendO A s X)) (treeSplit (extendO A s X)) s ↔
          w ∈ A := by
        rw [hCA]
        simp
      exact h1.trans h2
    · let v : ASub A := blockV w hw
      let u : List Bool := blockW w hw
      have hsplit : v.1 ++ u = w := blockV_append_blockW hw
      by_cases hu : u = []
      · have hwA : w ∈ A := by
          rw [← hsplit, hu, List.append_nil]
          exact v.2
        have hvAlive : v.1 ∈ aliveAt (treeLife (extendO A s X)) (treeSplit (extendO A s X)) s := by
          rw [hCA]
          simp
        have hvInfo := (mem_aliveAt_iff (extendO A s X) s v.1).mp hvAlive
        have hbornT : IsBorn (recon A X Y) v.1 :=
          (bornAt_recon_v hf s v X Y).mpr hvInfo.1
        have hbt_eq : birthTime (treeLife (recon A X Y)) v.1 =
            birthTime (treeLife (extendO A s X)) v.1 :=
          birthTime_recon_v hf s v X Y
        have hbt_le : birthTime (treeLife (recon A X Y)) v.1 ≤ (s : ℝ) := by
          rw [hbt_eq]
          exact hvInfo.2.1
        have hlife_gt : (s : ℝ) - birthTime (treeLife (extendO A s X)) v.1 <
            treeLife (recon A X Y) v.1 := by
          rw [life_recon_v hf X Y v]
          exact hl v
        have hlt : (s : ℝ) < birthTime (treeLife (recon A X Y)) v.1 +
            treeLife (recon A X Y) v.1 := by
          linarith
        have hvT : v.1 ∈ aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s :=
          (mem_aliveAt_iff (recon A X Y) s v.1).mpr ⟨hbornT, hbt_le, hlt⟩
        have hw_eq_v : w = v.1 := by rw [← hsplit, hu, List.append_nil]
        have hvA : v.1 ∈ A := by rwa [← hw_eq_v]
        rw [hw_eq_v]
        exact ⟨fun _ => hvA, fun _ => hvT⟩
      · have hne : v.1 ≠ w := by
          intro heq
          have hlen : w.length = v.1.length + u.length := by
            rw [← hsplit, List.length_append]
          rw [heq] at hlen
          have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
          omega
        have hwA : w ∉ A := by
          intro hA
          exact hne (hf _ v.2 _ hA (blockV_prefix hw))
        have hle := birthTime_lt_of_prefix hpos (blockV_prefix hw) hne
        have hbt_eq : birthTime (treeLife (recon A X Y)) v.1 =
            birthTime (treeLife (extendO A s X)) v.1 :=
          birthTime_recon_v hf s v X Y
        have hlife_gt : (s : ℝ) - birthTime (treeLife (extendO A s X)) v.1 <
            treeLife (recon A X Y) v.1 := by
          rw [life_recon_v hf X Y v]
          exact hl v
        rw [hbt_eq] at hle
        have hbt_w : (s : ℝ) < birthTime (treeLife (recon A X Y)) w := by
          linarith
        have hwNotAlive : w ∉ aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s := by
          intro hwAlive
          have hwInfo := (mem_aliveAt_iff (recon A X Y) s w).mp hwAlive
          linarith [hwInfo.2.1]
        exact ⟨fun h => (hwNotAlive h).elim, fun h => (hwA h).elim⟩

end TreeMarkov

namespace TreeMarkov

private lemma pastGen_recon_eq_extendO_on_pos {A : Finset (List Bool)} (hf : IsPrefixFree A)
    (s : ℝ≥0) (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree)
    (hpos : recon A X Y ∈ PosTree)
    (hT : aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s = A) :
    ∀ u : List Bool, pastGen s u (recon A X Y) = pastGen s u (extendO A s X) := by
  classical
  have hposE : extendO A s X ∈ PosTree := extendO_posTree s X Y hpos
  intro u
  by_cases hu : u ∈ noPrefixSet A
  · exact pastGen_recon_eq_extendO_of_noPrefix s X Y hu
  · let v : ASub A := blockV u hu
    let w : List Bool := blockW u hu
    have hsplit : v.1 ++ w = u := blockV_append_blockW hu
    by_cases hw : w = []
    · have hu_eq : u = v.1 := by
        rw [← hsplit, hw, List.append_nil]
      have huA : u ∈ A := hu_eq.symm ▸ v.2
      have huT : u ∈ aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s := by
        rw [hT]
        simpa using huA
      have huE : u ∈ aliveAt (treeLife (extendO A s X)) (treeSplit (extendO A s X)) s := by
        have hCA := ((aliveAt_recon_eq_iff hf s X Y hpos).mp hT).1
        rw [hCA]
        simpa using huA
      have hbt : birthTime (treeLife (recon A X Y)) u =
          birthTime (treeLife (extendO A s X)) u := by
        rw [hu_eq]
        exact birthTime_recon_v hf s v X Y
      rw [pastGen_of_alive huT, pastGen_of_alive huE, hbt]
    · have hne : v.1 ≠ u := by
        intro heq
        have hlen : u.length = v.1.length + w.length := by
          rw [← hsplit, List.length_append]
        rw [heq] at hlen
        have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw
        omega
      have hpref : v.1 <+: u := by
        rw [← hsplit]
        exact List.prefix_append v.1 w
      have hl_v : s - birthTime (treeLife (extendO A s X)) v.1 <
          treeLife (recon A X Y) v.1 := by
        rw [life_recon_v hf X Y v]
        exact ((aliveAt_recon_eq_iff hf s X Y hpos).mp hT).2 v
      have hbt_eq : birthTime (treeLife (recon A X Y)) v.1 =
          birthTime (treeLife (extendO A s X)) v.1 :=
        birthTime_recon_v hf s v X Y
      have hbt_T : (s : ℝ) < birthTime (treeLife (recon A X Y)) u := by
        have hle := birthTime_lt_of_prefix hpos hpref hne
        linarith
      have hbt_E : (s : ℝ) < birthTime (treeLife (extendO A s X)) u := by
        have hle := birthTime_lt_of_prefix hposE hpref hne
        have hlife_v : treeLife (extendO A s X) v.1 = (s : ℝ) + 1 :=
          life_extendO_of_mem_A X v.2
        have hb_nonneg : 0 ≤ birthTime (treeLife (extendO A s X)) v.1 :=
          birthTime_nonneg hposE _
        rw [hlife_v] at hle
        linarith
      have hnotAliveT : u ∉ aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s := by
        intro h
        have hinfo := (mem_aliveAt_iff (recon A X Y) s u).mp h
        linarith [hinfo.2.1]
      have hnotAliveE : u ∉ aliveAt (treeLife (extendO A s X)) (treeSplit (extendO A s X)) s := by
        intro h
        have hinfo := (mem_aliveAt_iff (extendO A s X) s u).mp h
        linarith [hinfo.2.1]
      have hnotDeadT : ¬ DeadAt s u (recon A X Y) := by
        rintro ⟨_, hd⟩
        have hlife_pos : 0 < treeLife (recon A X Y) u := hpos u
        linarith
      have hnotDeadE : ¬ DeadAt s u (extendO A s X) := by
        rintro ⟨_, hd⟩
        have hlife_pos : 0 < treeLife (extendO A s X) u := hposE u
        linarith
      rw [pastGen_of_none hnotAliveT hnotDeadT, pastGen_of_none hnotAliveE hnotDeadE]

end TreeMarkov

namespace TreeMarkov

private lemma measurable_shiftHead (c : ℝ) : Measurable (shiftHead c) := by
  refine measurable_pi_iff.mpr fun w => ?_
  cases w with
  | nil =>
    have hfun : (fun t : Tree => shiftHead c t []) =
        fun t => (((t []).1 - c), (t []).2) := by
      funext t
      rw [shiftHead]
      simp
    rw [hfun]
    exact ((measurable_fst.comp (measurable_pi_apply [])).sub measurable_const).prodMk
      (measurable_snd.comp (measurable_pi_apply []))
  | cons b w' =>
    have hfun : (fun t : Tree => shiftHead c t (b :: w')) = fun t => t (b :: w') := by
      funext t
      rw [shiftHead]
      simp
    rw [hfun]
    exact measurable_pi_apply (b :: w')

private lemma measurable_treeShift (s : ℝ≥0) (v : List Bool) :
    Measurable (treeShift s v) := by
  refine measurable_pi_iff.mpr fun w => ?_
  cases w with
  | nil =>
    have hfun : (fun T : Tree => treeShift s v T []) =
        fun T => (birthTime (treeLife T) v + (T v).1 - (s : ℝ), (T v).2) := by
      funext T
      rw [treeShift_nil]
    rw [hfun]
    exact ((measurable_birthTime v |>.add
      (measurable_fst.comp (measurable_pi_apply v))).sub measurable_const).prodMk
      (measurable_snd.comp (measurable_pi_apply v))
  | cons b w' =>
    have hfun : (fun T : Tree => treeShift s v T (b :: w')) =
        fun T => T (v ++ (b :: w')) := by
      funext T
      rw [treeShift_cons]
    rw [hfun]
    exact measurable_pi_apply (v ++ (b :: w'))

private lemma measurable_extendOMap (A : Finset (List Bool)) (hf : IsPrefixFree A) (s : ℝ≥0) :
    Measurable (fun X : NoPrefix A → (ℝ × Bool) => extendO A s X) := by
  let constY : ASub A → Tree := fun _ _ => ((s : ℝ) + 1, false)
  have h1 : Measurable (fun X : NoPrefix A → (ℝ × Bool) => (X, constY)) :=
    Measurable.prodMk measurable_id measurable_const
  have h2 : Measurable (reconEquiv A hf) := (reconEquiv A hf).measurable
  have hcomp : (fun X : NoPrefix A → (ℝ × Bool) => extendO A s X) =
      (reconEquiv A hf) ∘ (fun X : NoPrefix A → (ℝ × Bool) => (X, constY)) := by
    funext X
    change recon A X (fun _ : ASub A => fun _ : List Bool => ((s : ℝ) + 1, false)) =
      recon A X constY
    rfl
  rw [hcomp]
  exact h2.comp h1

private lemma measurable_cOf (A : Finset (List Bool)) (hf : IsPrefixFree A) (s : ℝ≥0)
    (v : ASub A) : Measurable fun X : NoPrefix A → (ℝ × Bool) => cOf A s X v := by
  unfold cOf
  exact measurable_const.sub ((measurable_birthTime v.1).comp (measurable_extendOMap A hf s))

private lemma measurableSet_PosTree : MeasurableSet PosTree := by
  have h : PosTree = ⋂ u : List Bool, {T : Tree | 0 < treeLife T u} := by
    ext T
    simp [PosTree]
  rw [h]
  exact MeasurableSet.iInter fun u => measurableSet_lt measurable_const (measurable_treeLife u)

private def posOSet (A : Finset (List Bool)) : Set (NoPrefix A → (ℝ × Bool)) :=
  ⋂ o : NoPrefix A, {X : NoPrefix A → (ℝ × Bool) | 0 < (X o).1}

private def posYSet (A : Finset (List Bool)) : Set (ASub A → Tree) :=
  Set.univ.pi (fun _ : ASub A => PosTree)

private lemma measurableSet_posOSet (A : Finset (List Bool)) : MeasurableSet (posOSet A) :=
  MeasurableSet.iInter fun o =>
    measurableSet_lt measurable_const (measurable_fst.comp (measurable_pi_apply o))

private lemma measurableSet_posYSet (A : Finset (List Bool)) : MeasurableSet (posYSet A) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_PosTree)

private lemma recon_mem_PosTree_iff {A : Finset (List Bool)} (hf : IsPrefixFree A)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) :
    recon A X Y ∈ PosTree ↔ X ∈ posOSet A ∧ Y ∈ posYSet A := by
  constructor
  · intro hpos
    constructor
    · rw [posOSet, Set.mem_iInter]
      intro o
      change 0 < (X o).1
      have hcoord : recon A X Y o.1 = X o := recon_of_mem o.2
      have hlife : treeLife (recon A X Y) o.1 = (X o).1 := by
        change (recon A X Y o.1).1 = (X o).1
        rw [hcoord]
      rw [← hlife]
      exact hpos o.1
    · rw [posYSet, Set.mem_pi]
      intro v _ w
      have hsub := congrFun (subtree_recon hf X Y v) w
      have hlife : treeLife (recon A X Y) (v.1 ++ w) = treeLife (Y v) w := by
        change (recon A X Y (v.1 ++ w)).1 = (Y v w).1
        rw [← hsub]
        rfl
      rw [← hlife]
      exact hpos (v.1 ++ w)
  · intro ⟨hO, hY⟩ u
    have hO' : ∀ o, 0 < (X o).1 := Set.mem_iInter.mp hO
    have hY' : ∀ v, Y v ∈ PosTree := by
      intro v
      exact (Set.mem_pi.mp hY) v (Set.mem_univ v)
    by_cases hu : u ∈ noPrefixSet A
    · have hcoord : recon A X Y u = X ⟨u, hu⟩ := recon_of_mem hu
      have hlife : treeLife (recon A X Y) u = (X ⟨u, hu⟩).1 := by
        change (recon A X Y u).1 = (X ⟨u, hu⟩).1
        rw [hcoord]
      rw [hlife]
      exact hO' ⟨u, hu⟩
    · let v : ASub A := blockV u hu
      let w : List Bool := blockW u hu
      have hsplit : v.1 ++ w = u := blockV_append_blockW hu
      have hnot : v.1 ++ w ∉ noPrefixSet A := blockV_append_notMem v w
      have hcoord : recon A X Y u = Y v w := by
        rw [← hsplit, recon_of_not_mem hnot, blockV_of_append hf v w, blockW_of_append hf v w]
      have hlife : treeLife (recon A X Y) u = treeLife (Y v) w := by
        change (recon A X Y u).1 = (Y v w).1
        rw [hcoord]
      rw [hlife]
      exact hY' v w

private lemma treeLaw_PosTree : treeLaw PosTree = 1 := by
  have h := treeLaw_compl_PosTree
  have hcompl := measure_compl measurableSet_PosTree (measure_ne_top treeLaw PosTree)
  rw [measure_univ, h] at hcompl
  have hle : (1 : ℝ≥0∞) ≤ treeLaw PosTree := tsub_eq_zero_iff_le.mp hcompl.symm
  have hprob : treeLaw PosTree ≤ 1 := by
    rw [← measure_univ (μ := treeLaw)]
    exact measure_mono (Set.subset_univ _)
  exact le_antisymm hprob hle

private lemma treeLaw_root_gt {c : ℝ} (hc : 0 ≤ c) :
    treeLaw {l : Tree | c < treeLife l []} = ENNReal.ofReal (Real.exp (-2 * c)) := by
  have hmeas : MeasurableSet {p : ℝ × Bool | c < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hpre : {l : Tree | c < treeLife l []} =
      (fun T : Tree => T []) ⁻¹' {p : ℝ × Bool | c < p.1} := by
    ext T
    simp [treeLife]
  rw [hpre, ← Measure.map_apply (measurable_pi_apply ([] : List Bool)) hmeas]
  have hmap : treeLaw.map (fun T : Tree => T []) = pairLaw := by
    unfold treeLaw
    exact Measure.infinitePi_map_eval (fun _ : List Bool => pairLaw) []
  rw [hmap]
  exact pairLaw_tail hc

private lemma treeLaw_shiftHead_inter {c : ℝ} (hc : 0 ≤ c) {B : Set Tree}
    (hB : MeasurableSet B) :
    treeLaw ({l : Tree | c < treeLife l []} ∩ shiftHead c ⁻¹' B) =
      ENNReal.ofReal (Real.exp (-2 * c)) * treeLaw B := by
  have hmeas_shift : Measurable (shiftHead c) := measurable_shiftHead c
  have hmeas_lt : MeasurableSet {l : Tree | c < treeLife l []} :=
    measurableSet_lt measurable_const (measurable_treeLife [])
  have hmem : (treeLaw.restrict {l : Tree | c < treeLife l []}).map (shiftHead c) =
      ENNReal.ofReal (Real.exp (-2 * c)) • treeLaw := by
    exact treeLaw_mem hc
  have hrestrict : (treeLaw.restrict {l : Tree | c < treeLife l []}) (shiftHead c ⁻¹' B) =
      treeLaw ({l : Tree | c < treeLife l []} ∩ shiftHead c ⁻¹' B) := by
    rw [Measure.restrict_apply (hmeas_shift hB), Set.inter_comm]
  rw [← hrestrict, ← Measure.map_apply hmeas_shift hB, hmem, Measure.smul_apply, smul_eq_mul]

end TreeMarkov

namespace TreeMarkov

private lemma muY_posYSet (A : Finset (List Bool)) : muY A (posYSet A) = 1 := by
  have h : muY A (posYSet A) = ∏ _v : ASub A, treeLaw PosTree := by
    unfold muY posYSet
    exact Measure.pi_pi (fun _ : ASub A => treeLaw) (fun _ => PosTree)
  rw [h]
  simp [treeLaw_PosTree]

private lemma muY_inter_posYSet_eq {A : Finset (List Bool)} {C : Set (ASub A → Tree)}
    (hC : MeasurableSet C) : muY A (C ∩ posYSet A) = muY A C := by
  have hcompl : muY A (posYSet A)ᶜ = 0 := by
    have := measure_compl (measurableSet_posYSet A) (measure_ne_top (muY A) (posYSet A))
    rw [measure_univ, muY_posYSet] at this
    simpa using this
  have hnull : muY A (C \ posYSet A) = 0 :=
    measure_mono_null (fun x hx => hx.2) hcompl
  have hdisj : Disjoint (C ∩ posYSet A) (C \ posYSet A) := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩
    exact hx2 hx1
  have hceq : C = (C ∩ posYSet A) ∪ (C \ posYSet A) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · intro hx
      by_cases hpos : x ∈ posYSet A
      · exact Or.inl ⟨hx, hpos⟩
      · exact Or.inr ⟨hx, hpos⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have h := measure_union (μ := muY A) hdisj (hC.inter (measurableSet_posYSet A).compl)
  rw [hnull, add_zero] at h
  rw [← hceq] at h
  exact h.symm

private lemma treeLaw_inter_PosTree {S : Set Tree} (hS : MeasurableSet S) :
    treeLaw S = treeLaw (S ∩ PosTree) := by
  have hnull : treeLaw (S \ PosTree) = 0 :=
    measure_mono_null (fun x hx => hx.2) treeLaw_compl_PosTree
  have hdisj : Disjoint (S ∩ PosTree) (S \ PosTree) := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩
    exact hx2 hx1
  have hceq : S = (S ∩ PosTree) ∪ (S \ PosTree) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    constructor
    · intro hx
      by_cases hpos : x ∈ PosTree
      · exact Or.inl ⟨hx, hpos⟩
      · exact Or.inr ⟨hx, hpos⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have h := measure_union (μ := treeLaw) hdisj (hS.inter measurableSet_PosTree.compl)
  rw [hnull, add_zero] at h
  rw [← hceq] at h
  exact h

private lemma cOf_nonneg_of_CA {A : Finset (List Bool)} {s : ℝ≥0}
    {X : NoPrefix A → (ℝ × Bool)} (hCA : CA A s X) (v : ASub A) :
    0 ≤ cOf A s X v := by
  have hv : v.1 ∈ aliveAt (treeLife (extendO A s X)) (treeSplit (extendO A s X)) s := by
    rw [show aliveAt (treeLife (extendO A s X)) (treeSplit (extendO A s X)) s = A from hCA]
    exact v.2
  have hinfo := (mem_aliveAt_iff (extendO A s X) s v.1).mp hv
  unfold cOf
  linarith [hinfo.2.1]

end TreeMarkov

namespace TreeMarkov

private lemma measurableSet_aliveAt_eq_borel {A : Finset (List Bool)} (s : ℝ≥0) :
    MeasurableSet {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} :=
  treePast_le s {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A}
    (measurableSet_treePast_aliveAt_eq (le_refl s) A)

private lemma mem_preimage_rhs0_iff {A : Finset (List Bool)} (hf : IsPrefixFree A) (s : ℝ≥0)
    {E : Set Tree} (hE : MeasurableSet[treePast s] E)
    (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) :
    (X, Y) ∈ (reconEquiv A hf) ⁻¹'
        (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} ∩ PosTree) ↔
      extendO A s X ∈ E ∧ CA A s X ∧ X ∈ posOSet A ∧ Y ∈ posYSet A ∧
        ∀ v : ASub A, cOf A s X v < treeLife (Y v) [] := by
  constructor
  · intro h
    rw [Set.mem_preimage] at h
    have hE' : recon A X Y ∈ E := h.1.1
    have hAlive : aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s = A := h.1.2
    have hPos : recon A X Y ∈ PosTree := h.2
    have hPosXY := (recon_mem_PosTree_iff hf X Y).mp hPos
    have hCA_hl := (aliveAt_recon_eq_iff hf s X Y hPos).mp hAlive
    refine ⟨?_, hCA_hl.1, hPosXY.1, hPosXY.2, hCA_hl.2⟩
    have hEiff := mem_of_eq_pastGen (s := s)
      (pastGen_recon_eq_extendO_on_pos hf s X Y hPos hAlive) hE
    exact hEiff.mp hE'
  · rintro ⟨hEA, hCA, hXO, hYO, hl⟩
    have hPos : recon A X Y ∈ PosTree := (recon_mem_PosTree_iff hf X Y).mpr ⟨hXO, hYO⟩
    have hAlive : aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s = A :=
      (aliveAt_recon_eq_iff hf s X Y hPos).mpr ⟨hCA, hl⟩
    have hEiff := mem_of_eq_pastGen (s := s)
      (pastGen_recon_eq_extendO_on_pos hf s X Y hPos hAlive) hE
    have hE' : recon A X Y ∈ E := hEiff.mpr hEA
    rw [Set.mem_preimage]
    exact ⟨⟨hE', hAlive⟩, hPos⟩

private lemma mem_preimage_lhs_iff {A : Finset (List Bool)} (hf : IsPrefixFree A) (s : ℝ≥0)
    {E : Set Tree} (hE : MeasurableSet[treePast s] E)
    {B : List Bool → Set Tree} (X : NoPrefix A → (ℝ × Bool)) (Y : ASub A → Tree) :
    (X, Y) ∈ (reconEquiv A hf) ⁻¹'
        ((E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} ∩
          ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v}) ∩ PosTree) ↔
      extendO A s X ∈ E ∧ CA A s X ∧ X ∈ posOSet A ∧ Y ∈ posYSet A ∧
        ∀ v : ASub A, cOf A s X v < treeLife (Y v) [] ∧
          shiftHead (cOf A s X v) (Y v) ∈ B v.1 := by
  constructor
  · intro h
    rw [Set.mem_preimage] at h
    have hE' : recon A X Y ∈ E := h.1.1.1
    have hAlive : aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s = A := h.1.1.2
    have hshift : recon A X Y ∈ ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v} := h.1.2
    have hPos : recon A X Y ∈ PosTree := h.2
    have hPosXY := (recon_mem_PosTree_iff hf X Y).mp hPos
    have hCA_hl := (aliveAt_recon_eq_iff hf s X Y hPos).mp hAlive
    refine ⟨?_, hCA_hl.1, hPosXY.1, hPosXY.2, fun v => ⟨hCA_hl.2 v, ?_⟩⟩
    · have hEiff := mem_of_eq_pastGen (s := s)
        (pastGen_recon_eq_extendO_on_pos hf s X Y hPos hAlive) hE
      exact hEiff.mp hE'
    · have hv := Set.mem_iInter₂.mp hshift v.1 v.2
      change treeShift s v.1 (recon A X Y) ∈ B v.1 at hv
      rw [treeShift_recon_v hf s v X Y] at hv
      exact hv
  · rintro ⟨hEA, hCA, hXO, hYO, hl⟩
    have hPos : recon A X Y ∈ PosTree := (recon_mem_PosTree_iff hf X Y).mpr ⟨hXO, hYO⟩
    have hAlive : aliveAt (treeLife (recon A X Y)) (treeSplit (recon A X Y)) s = A :=
      (aliveAt_recon_eq_iff hf s X Y hPos).mpr ⟨hCA, fun v => (hl v).1⟩
    have hEiff := mem_of_eq_pastGen (s := s)
      (pastGen_recon_eq_extendO_on_pos hf s X Y hPos hAlive) hE
    have hE' : recon A X Y ∈ E := hEiff.mpr hEA
    have hshift : recon A X Y ∈ ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v} := by
      refine Set.mem_iInter₂.mpr fun v hv => ?_
      have hshiftv := (hl ⟨v, hv⟩).2
      change treeShift s v (recon A X Y) ∈ B v
      rw [treeShift_recon_v hf s ⟨v, hv⟩ X Y]
      exact hshiftv
    rw [Set.mem_preimage]
    exact ⟨⟨⟨hE', hAlive⟩, hshift⟩, hPos⟩

end TreeMarkov

namespace TreeMarkov

private def goodSet (A : Finset (List Bool)) (s : ℝ≥0) (E : Set Tree) :
    Set (NoPrefix A → (ℝ × Bool)) :=
  {X | extendO A s X ∈ E} ∩ ({X | CA A s X} ∩ posOSet A)

private lemma mem_goodSet_iff {A : Finset (List Bool)} {s : ℝ≥0} {E : Set Tree}
    {X : NoPrefix A → (ℝ × Bool)} :
    X ∈ goodSet A s E ↔ extendO A s X ∈ E ∧ CA A s X ∧ X ∈ posOSet A := by
  simp [goodSet]

private lemma measurableSet_goodSet (A : Finset (List Bool)) (hf : IsPrefixFree A) (s : ℝ≥0)
    {E : Set Tree} (hE : MeasurableSet E) : MeasurableSet (goodSet A s E) := by
  have hEA : MeasurableSet {X : NoPrefix A → (ℝ × Bool) | extendO A s X ∈ E} :=
    (measurable_extendOMap A hf s) hE
  have hCA : MeasurableSet {X : NoPrefix A → (ℝ × Bool) | CA A s X} := by
    have hAlive : MeasurableSet {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} :=
      measurableSet_aliveAt_eq_borel s
    exact (measurable_extendOMap A hf s) hAlive
  have h := hEA.inter (hCA.inter (measurableSet_posOSet A))
  exact h

private lemma measure_rhs0 {A : Finset (List Bool)} (hf : IsPrefixFree A) (s : ℝ≥0)
    {E : Set Tree} (hE : MeasurableSet[treePast s] E) :
    treeLaw (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A}) =
      ∫⁻ X : NoPrefix A → (ℝ × Bool),
        (if X ∈ goodSet A s E then
          ∏ v : ASub A, ENNReal.ofReal (Real.exp (-2 * cOf A s X v))
        else 0) ∂muO A := by
  classical
  have hE_borel : MeasurableSet E := treePast_le s E hE
  have hAlive : MeasurableSet {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} :=
    measurableSet_aliveAt_eq_borel s
  have hS0 : MeasurableSet (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A}) :=
    hE_borel.inter hAlive
  have hS0pos : MeasurableSet
      ((E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A}) ∩ PosTree) :=
    hS0.inter measurableSet_PosTree
  rw [treeLaw_inter_PosTree hS0, treeLaw_eq_prod_preimage hf hS0pos]
  rw [Measure.prod_apply ((reconEquiv A hf).measurable hS0pos)]
  refine lintegral_congr fun X => ?_
  have hsec : (Prod.mk X ⁻¹' ((reconEquiv A hf) ⁻¹' (E ∩
        {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} ∩ PosTree))) =
      if X ∈ goodSet A s E then
        posYSet A ∩ Set.univ.pi (fun v : ASub A =>
          {Yl : Tree | cOf A s X v < treeLife Yl []})
      else ∅ := by
    ext Y
    by_cases hG : X ∈ goodSet A s E
    · rw [ite_eq_left hG]
      rw [Set.mem_preimage, mem_preimage_rhs0_iff hf s hE X Y]
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_ofPred_eq]
      rw [mem_goodSet_iff] at hG
      constructor
      · rintro ⟨_, _, _, h4, h5⟩
        exact ⟨h4, h5⟩
      · rintro ⟨h4, h5⟩
        exact ⟨hG.1, hG.2.1, hG.2.2, h4, h5⟩
    · rw [ite_eq_right hG]
      rw [Set.mem_empty_iff_false, iff_false]
      intro hmem
      rw [Set.mem_preimage, mem_preimage_rhs0_iff hf s hE X Y] at hmem
      apply hG
      rw [mem_goodSet_iff]
      exact ⟨hmem.1, hmem.2.1, hmem.2.2.1⟩
  rw [hsec]
  split_ifs with hG
  · have hCA : CA A s X := (mem_goodSet_iff.mp hG).2.1
    have hcov0 : ∀ v : ASub A,
        MeasurableSet {Yl : Tree | cOf A s X v < treeLife Yl []} :=
      fun v => measurableSet_lt measurable_const (measurable_treeLife [])
    have hpi0 : MeasurableSet (Set.univ.pi (fun v : ASub A =>
        {Yl : Tree | cOf A s X v < treeLife Yl []})) :=
      MeasurableSet.pi Set.countable_univ (fun v _ => hcov0 v)
    rw [Set.inter_comm, muY_inter_posYSet_eq hpi0]
    have hpi : muY A (Set.univ.pi (fun v : ASub A =>
        {Yl : Tree | cOf A s X v < treeLife Yl []})) =
        ∏ v : ASub A, treeLaw {Yl : Tree | cOf A s X v < treeLife Yl []} := by
      unfold muY
      exact Measure.pi_pi (fun _ : ASub A => treeLaw) _
    rw [hpi]
    refine Finset.prod_congr rfl fun v _ => ?_
    exact treeLaw_root_gt (cOf_nonneg_of_CA hCA v)
  · simp

end TreeMarkov

namespace TreeMarkov

private lemma measure_lhs {A : Finset (List Bool)} (hf : IsPrefixFree A) (s : ℝ≥0)
    {E : Set Tree} (hE : MeasurableSet[treePast s] E)
    {B : List Bool → Set Tree} (hB : ∀ v ∈ A, MeasurableSet (B v)) :
    treeLaw (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} ∩
        ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v}) =
      ∫⁻ X : NoPrefix A → (ℝ × Bool),
        (if X ∈ goodSet A s E then
          (∏ v : ASub A, ENNReal.ofReal (Real.exp (-2 * cOf A s X v))) *
            (∏ v : ASub A, treeLaw (B v.1))
        else 0) ∂muO A := by
  classical
  have hE_borel : MeasurableSet E := treePast_le s E hE
  have hAlive : MeasurableSet {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} :=
    measurableSet_aliveAt_eq_borel s
  have hShiftInter : MeasurableSet (⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v}) :=
    Finset.measurableSet_biInter A (fun v hv => (measurable_treeShift s v) (hB v hv))
  have hS1 : MeasurableSet (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} ∩
      ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v}) :=
    (hE_borel.inter hAlive).inter hShiftInter
  have hS1pos : MeasurableSet ((E ∩
      {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} ∩
      ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v}) ∩ PosTree) :=
    hS1.inter measurableSet_PosTree
  rw [treeLaw_inter_PosTree hS1, treeLaw_eq_prod_preimage hf hS1pos]
  rw [Measure.prod_apply ((reconEquiv A hf).measurable hS1pos)]
  refine lintegral_congr fun X => ?_
  have hsec : (Prod.mk X ⁻¹' ((reconEquiv A hf) ⁻¹'
        ((E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} ∩
          ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v}) ∩ PosTree))) =
      if X ∈ goodSet A s E then
        posYSet A ∩ Set.univ.pi (fun v : ASub A =>
          {Yl : Tree | cOf A s X v < treeLife Yl [] ∧
            shiftHead (cOf A s X v) Yl ∈ B v.1})
      else ∅ := by
    ext Y
    by_cases hG : X ∈ goodSet A s E
    · rw [ite_eq_left hG]
      rw [Set.mem_preimage, mem_preimage_lhs_iff hf s hE X Y]
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_ofPred_eq]
      rw [mem_goodSet_iff] at hG
      constructor
      · rintro ⟨_, _, _, h4, h5⟩
        exact ⟨h4, h5⟩
      · rintro ⟨h4, h5⟩
        exact ⟨hG.1, hG.2.1, hG.2.2, h4, h5⟩
    · rw [ite_eq_right hG]
      rw [Set.mem_empty_iff_false, iff_false]
      intro hmem
      rw [Set.mem_preimage, mem_preimage_lhs_iff hf s hE X Y] at hmem
      apply hG
      rw [mem_goodSet_iff]
      exact ⟨hmem.1, hmem.2.1, hmem.2.2.1⟩
  rw [hsec]
  split_ifs with hG
  · have hCA : CA A s X := (mem_goodSet_iff.mp hG).2.1
    have hcovB : ∀ v : ASub A,
        MeasurableSet {Yl : Tree | cOf A s X v < treeLife Yl [] ∧
          shiftHead (cOf A s X v) Yl ∈ B v.1} := by
      intro v
      exact (measurableSet_lt measurable_const (measurable_treeLife [])).inter
        ((measurable_shiftHead (cOf A s X v)) (hB v.1 v.2))
    have hpiB : MeasurableSet (Set.univ.pi (fun v : ASub A =>
        {Yl : Tree | cOf A s X v < treeLife Yl [] ∧
          shiftHead (cOf A s X v) Yl ∈ B v.1})) :=
      MeasurableSet.pi Set.countable_univ (fun v _ => hcovB v)
    rw [Set.inter_comm, muY_inter_posYSet_eq hpiB]
    have hpi : muY A (Set.univ.pi (fun v : ASub A =>
        {Yl : Tree | cOf A s X v < treeLife Yl [] ∧
          shiftHead (cOf A s X v) Yl ∈ B v.1})) =
        ∏ v : ASub A, treeLaw {Yl : Tree | cOf A s X v < treeLife Yl [] ∧
          shiftHead (cOf A s X v) Yl ∈ B v.1} := by
      unfold muY
      exact Measure.pi_pi (fun _ : ASub A => treeLaw) _
    rw [hpi]
    have hterm : ∀ v : ASub A, treeLaw {Yl : Tree | cOf A s X v < treeLife Yl [] ∧
          shiftHead (cOf A s X v) Yl ∈ B v.1} =
        ENNReal.ofReal (Real.exp (-2 * cOf A s X v)) * treeLaw (B v.1) := by
      intro v
      rw [← treeLaw_shiftHead_inter (cOf_nonneg_of_CA hCA v) (hB v.1 v.2)]
      congr 1
    rw [Finset.prod_congr rfl fun v _ => hterm v]
    rw [Finset.prod_mul_distrib]
  · simp

end TreeMarkov

namespace TreeMarkov

private lemma treeLaw_aliveAt_eq_zero_of_not_prefixFree {A : Finset (List Bool)} (s : ℝ≥0)
    (hnot : ¬ IsPrefixFree A) :
    treeLaw {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} = 0 := by
  have hex : ∃ u ∈ A, ∃ v ∈ A, u <+: v ∧ u ≠ v := by
    by_contra hcon
    apply hnot
    intro u hu v hv huv
    by_contra hne
    exact hcon ⟨u, hu, v, hv, huv, hne⟩
  obtain ⟨u, huA, v, hvA, huv, hne⟩ := hex
  have hsub : {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} ⊆ PosTreeᶜ := by
    intro T hT hpos
    have hu : u ∈ aliveAt (treeLife T) (treeSplit T) s := by
      rw [hT]
      exact huA
    have hv : v ∈ aliveAt (treeLife T) (treeSplit T) s := by
      rw [hT]
      exact hvA
    exact hne (aliveAt_prefix_free hpos hu hv huv)
  exact measure_mono_null hsub treeLaw_compl_PosTree

end TreeMarkov

/-- The Markov property of the genealogical tree: [kallenberg2021], Theorem 13.16 (iii). -/
theorem treeLaw_past_inter_shifts (s : ℝ≥0) (A : Finset (List Bool)) {E : Set Tree}
    (hE : MeasurableSet[treePast s] E) {B : List Bool → Set Tree}
    (hB : ∀ v ∈ A, MeasurableSet (B v)) :
    treeLaw (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} ∩
        ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v}) =
      treeLaw (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A}) *
        ∏ v ∈ A, treeLaw (B v) := by
  classical
  by_cases hf : TreeMarkov.IsPrefixFree A
  · have hR0 := TreeMarkov.measure_rhs0 hf s hE
    have hL := TreeMarkov.measure_lhs hf s hE hB
    let C : ENNReal := ∏ v : TreeMarkov.ASub A, treeLaw (B v.1)
    let G : (TreeMarkov.NoPrefix A → (ℝ × Bool)) → ENNReal :=
      fun X => if X ∈ TreeMarkov.goodSet A s E then
        ∏ v : TreeMarkov.ASub A,
          ENNReal.ofReal (Real.exp (-2 * TreeMarkov.cOf A s X v))
      else 0
    have hgood : MeasurableSet (TreeMarkov.goodSet A s E) :=
      TreeMarkov.measurableSet_goodSet A hf s (treePast_le s E hE)
    have hprod : Measurable fun X : TreeMarkov.NoPrefix A → (ℝ × Bool) =>
        ∏ v : TreeMarkov.ASub A,
          ENNReal.ofReal (Real.exp (-2 * TreeMarkov.cOf A s X v)) := by
      refine Finset.measurable_prod (Finset.univ) fun v _ => ?_
      have h1 : Measurable fun X : TreeMarkov.NoPrefix A → (ℝ × Bool) =>
          TreeMarkov.cOf A s X v :=
        TreeMarkov.measurable_cOf A hf s v
      have h2 : Measurable fun X : TreeMarkov.NoPrefix A → (ℝ × Bool) =>
          (-2 : ℝ) * TreeMarkov.cOf A s X v :=
        measurable_const.mul h1
      have h3 : Measurable fun X : TreeMarkov.NoPrefix A → (ℝ × Bool) =>
          Real.exp (-2 * TreeMarkov.cOf A s X v) :=
        Real.measurable_exp.comp h2
      exact ENNReal.measurable_ofReal.comp h3
    have hGmeas : Measurable G := by
      dsimp only [G]
      exact Measurable.indicator hprod hgood
    have hCeq : C = ∏ v ∈ A, treeLaw (B v) := by
      dsimp only [C, TreeMarkov.ASub]
      simpa using (Finset.prod_coe_sort A (fun v => treeLaw (B v)))
    have hL' : treeLaw (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} ∩
        ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v}) =
        ∫⁻ X, G X * C ∂TreeMarkov.muO A := by
      rw [hL]
      refine lintegral_congr fun X => ?_
      by_cases hX : X ∈ TreeMarkov.goodSet A s E
      · simp [G, C, hX]
      · simp [G, C, hX]
    rw [hL', hR0, lintegral_mul_const C hGmeas, hCeq]
  · have hzero := TreeMarkov.treeLaw_aliveAt_eq_zero_of_not_prefixFree s hf
    have hLzero : treeLaw (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A} ∩
        ⋂ v ∈ A, {T : Tree | treeShift s v T ∈ B v}) = 0 := by
      refine measure_mono_null ?_ hzero
      intro T hT
      exact hT.1.2
    have hRzero : treeLaw (E ∩ {T : Tree | aliveAt (treeLife T) (treeSplit T) s = A}) = 0 := by
      refine measure_mono_null ?_ hzero
      intro T hT
      exact hT.2
    rw [hLzero, hRzero, zero_mul]

end Kallenberg.Internal.JumpProcess
