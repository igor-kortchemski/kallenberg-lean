/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.BrownianCuts
public import Kallenberg.Internal.ParticleSystems.LabelPositions
public import Kallenberg.Internal.ParticleSystems.MotionAtCut
public import Kallenberg.Internal.JumpProcess.GenealogyLaw
public import Kallenberg.Internal.JumpProcess.GenealogyPaths
-- `import all` for the private `birthTime_treeShift_cons`, `treeLife_treeShift_cons`, `treeLife_treeShift_nil`
import all Kallenberg.Internal.JumpProcess.GenealogyPaths
public import Kallenberg.Internal.JumpProcess.GenealogyMarkov
-- `import all` for the private `measurable_pastGen`, `measurable_pastGen_treePast`, `pastGen_of_alive`, `pastGen_of_dead`
import all Kallenberg.Internal.JumpProcess.GenealogyMarkov
public import Kallenberg.Internal.JumpProcess.GenealogyAncestors
-- `import all` for the private `measurable_birthTime_anc`, `measurable_treeShift_anc`, `treeLaw_map_shifts_eq_smul`
import all Kallenberg.Internal.JumpProcess.GenealogyAncestors

/-! # Auxiliary results: Fresh marked trees at living labels

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.JumpProcess Kallenberg.Internal.ParticleSystems
open Kallenberg.Internal.ParticleSystems.BrownianCuts Kallenberg.Internal.ParticleSystems.LabelPositions

namespace Kallenberg.Internal.ParticleSystems.LivingForest

section Target

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Measure (EuclideanSpace ℝ (Fin d))
local notation "U" => List Bool
local notation "C₀" => C(ℝ≥0, E)
local notation "Wd" => U → C₀
local notation "F" => Tree × Wd
local notation "NodePast" => Bool × Bool × ℝ × ℝ × Bool

local instance livingForestIsProbabilityMeasureTreeLaw : IsProbabilityMeasure treeLaw := by
  unfold treeLaw
  infer_instance

local instance livingForestIsProbabilityMeasurePaths (n : ℕ) :
    IsProbabilityMeasure (MotionAtCut.paths n) := by
  have : IsProbabilityMeasure (MotionInputs.β n) := (MotionInputs.brown n).1
  unfold MotionAtCut.paths
  infer_instance

local instance livingForestIsProbabilityMeasureH (n : ℕ) : IsProbabilityMeasure (H n) :=
  BrownianCuts.prob n

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
  {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- The set of the labels alive at time `s`. -/
noncomputable def live {Ω : Type*} (L : List Bool → Ω → ℝ) (D : List Bool → Ω → Bool) (s : ℝ≥0) (ω : Ω) :
    Set (List Bool) :=
  aliveAt (fun u => L u ω) (fun u => D u ω) s

/-- The position at time `s` of the individual with label `v`. -/
noncomputable def pos {d : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin d)) (L : List Bool → Ω → ℝ)
    (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) (ω : Ω) (v : List Bool) :
    EuclideanSpace ℝ (Fin d) :=
  branchPosition x (fun u => L u ω) (fun u r => W u r ω) v s

/-! ### The descendants of a living individual -/

/-- The position of a descendant is its position in the shifted tree with the fresh paths. -/
private lemma branchPosition_append (x : E) (s h : ℝ≥0) (J : Finset U) (T : Tree) (w : Wd) (v : J)
    (hv : v.val ∈ aliveAt (treeLife T) (treeSplit T) s) (u : U) :
    branchPosition x (treeLife T) (fun a r => w a r) (v.val ++ u) (s + h) =
      branchPosition (branchPosition x (treeLife T) (fun a r => w a r) v s)
        (treeLife (treeShift s v T)) (fun a r => MotionAtCut.fresh s J T w v a r) u h := by
  have hb : birthTime (treeLife T) v ≤ s := hv.2.1
  have hd : (s : ℝ) < birthTime (treeLife T) v + treeLife T v := hv.2.2
  cases u with
  | nil =>
    have hr : (((s + h : ℝ≥0) : ℝ) - birthTime (treeLife T) v).toNNReal =
        ((s : ℝ) - birthTime (treeLife T) v).toNNReal + h := by
      rw [NNReal.coe_add, add_sub_right_comm, Real.toNNReal_add (sub_nonneg.2 hb) h.coe_nonneg,
        Real.toNNReal_coe]
    simp only [branchPosition, List.append_nil, List.length_nil, Finset.range_zero, Finset.sum_empty,
      birthTime_nil, sub_zero, Real.toNNReal_coe, MotionAtCut.fresh, ite_true, inc,
      ContinuousMap.coe_mk, add_zero, hr]
    abel
  | cons b u =>
    have hsum1 : ∑ k ∈ Finset.range v.val.length,
        w ((v.val ++ b :: u).take k) (treeLife T ((v.val ++ b :: u).take k)).toNNReal =
        ∑ k ∈ Finset.range v.val.length, w (v.val.take k) (treeLife T (v.val.take k)).toNNReal :=
      Finset.sum_congr rfl fun k hk => by
        rw [List.take_append_of_le_length (Finset.mem_range.1 hk).le]
    have hsum2 : ∀ j, (v.val ++ b :: u).take (v.val.length + j) = v.val ++ (b :: u).take j :=
      fun j => by rw [List.take_length_add_append]
    have hres : ((s : ℝ) - birthTime (treeLife T) v).toNNReal +
        (birthTime (treeLife T) v + treeLife T v - s).toNNReal = (treeLife T v).toNNReal := by
      rw [← Real.toNNReal_add (sub_nonneg.2 hb) (by linarith)]
      congr 1
      ring
    have hlast : ((s + h : ℝ≥0) : ℝ) - birthTime (treeLife T) (v.val ++ b :: u) =
        (h : ℝ) - (birthTime (treeLife T) (v.val ++ b :: u) - s) := by
      push_cast
      ring
    simp only [branchPosition, List.length_append, Finset.sum_range_add, hsum1, hsum2]
    rw [birthTime_treeShift_cons, hlast]
    simp only [List.length_cons, Finset.sum_range_succ', List.take_succ_cons, List.take_zero,
      List.append_nil, treeLife_treeShift_cons, treeLife_treeShift_nil, MotionAtCut.fresh,
      reduceCtorEq, ite_false, ite_true, inc, ContinuousMap.coe_mk, hres]
    abel

/-- The descendants of a living individual form the branching tree of the shifted tree and the fresh
paths, started from the position of this individual. -/
private lemma descendantCluster_eq (x : E) (s h : ℝ≥0) (J : Finset U) (T : Tree) (w : Wd) (v : J)
    (hp : ∀ u, 0 < treeLife T u) (hv : v.val ∈ aliveAt (treeLife T) (treeSplit T) s) :
    descendantCluster x (fun u (_ : Unit) => treeLife T u) (fun u _ => treeSplit T u)
        (fun u r _ => w u r) (s + h) v () =
      X (MotionAtCut.past x s J T w v) h (treeShift s v T, MotionAtCut.fresh s J T w v) := by
  let A : Set U := aliveAt (treeLife (treeShift s v T)) (treeSplit (treeShift s v T)) h
  let B : Set U := {v' | v' ∈ aliveAt (treeLife T) (treeSplit T) (s + h) ∧ v.val <+: v'}
  let f : A → B := fun u =>
    ⟨v.val ++ u.val, (mem_aliveAt_append_iff hp hv u.val).2 u.property, List.prefix_append _ _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact Subtype.ext (List.append_cancel_left (congrArg Subtype.val hab))
    · rintro ⟨_, hu, u, rfl⟩
      exact ⟨⟨u, (mem_aliveAt_append_iff hp hv u).1 hu⟩, rfl⟩
  refine Measure.ext fun S hS => ?_
  change (Measure.sum fun v' : B => Measure.dirac
      (branchPosition x (treeLife T) (fun a r => w a r) v' (s + h))) S =
    (Measure.sum fun u : A => Measure.dirac
      (branchPosition (branchPosition x (treeLife T) (fun a r => w a r) v s)
        (treeLife (treeShift s v T)) (fun a r => MotionAtCut.fresh s J T w v a r) u h)) S
  rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS, ← (Equiv.ofBijective f hf).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [← branchPosition_append x s h J T w v hv u.val]
  rfl

/-! ### The past of the tree and the shifted trees -/

/-- The trees in which the labels alive at time `s` are the elements of `J`. -/
private def sliceTree (s : ℝ≥0) (J : Finset U) : Set Tree :=
  {T : Tree | aliveAt (treeLife T) (treeSplit T) s = ↑J}

private lemma measurableSet_sliceTree (s : ℝ≥0) (J : Finset U) : MeasurableSet (sliceTree s J) :=
  treePast_le s _ (measurableSet_treePast_aliveAt_eq le_rfl J)

/-- The data of all the individuals that are observable at time `s`. -/
private noncomputable def gen (s : ℝ≥0) (T : Tree) (u : U) : NodePast := pastGen s u T

private lemma measurable_gen (s : ℝ≥0) : Measurable (gen s) :=
  measurable_pi_iff.2 fun u => measurable_pastGen s u

/-- The shifted trees at the labels of `J`. -/
private def shifts (s : ℝ≥0) (J : Finset U) (T : Tree) (v : J) : Tree := treeShift s v.val T

private lemma measurable_shifts (s : ℝ≥0) (J : Finset U) : Measurable (shifts s J) :=
  measurable_pi_iff.2 fun v => measurable_treeShift_anc s v.val

/-- On a slice, the shifted trees are fresh and independent of the past. -/
private lemma map_gen_shifts (s : ℝ≥0) (J : Finset U) :
    (treeLaw.restrict (sliceTree s J)).map (fun T => (gen s T, shifts s J T)) =
      ((treeLaw.restrict (sliceTree s J)).map (gen s)).prod (Measure.pi fun _ : J => treeLaw) := by
  have hg := measurable_gen s
  have hs := measurable_shifts s J
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hpast : MeasurableSet[treePast s] (gen s ⁻¹' A) := by
    have h : Measurable[treePast s] (gen s) :=
      (@measurable_pi_iff _ _ _ (treePast s) _ _).2 fun u => measurable_pastGen_treePast s u
    exact h hA
  have h := congrArg (fun μ => μ B) (treeLaw_map_shifts_eq_smul s J hpast)
  simp only [Measure.smul_apply, smul_eq_mul] at h
  change ((treeLaw.restrict (gen s ⁻¹' A ∩ sliceTree s J)).map (shifts s J)) B =
    treeLaw (gen s ⁻¹' A ∩ sliceTree s J) * _ at h
  rw [Measure.map_apply hs hB, Measure.restrict_apply (hs hB)] at h
  rw [Measure.map_apply (hg.prodMk hs) (hA.prod hB),
    Measure.restrict_apply ((hg.prodMk hs) (hA.prod hB)), Measure.prod_prod,
    Measure.map_apply hg hA, Measure.restrict_apply (hg hA), ← h]
  congr 1
  ext T
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
  tauto

/-- The positions at time `s`, from the past of the tree and the paths. -/
private noncomputable def posOf (x : E) (s : ℝ≥0) (J : Finset U) (y : U → NodePast) (w : Wd) (v : J) : E :=
  x + ∑ k ∈ Finset.range v.val.length, w (v.val.take k) (y (v.val.take k)).2.2.2.1.toNNReal +
    w v ((s : ℝ) - (y v).2.2.1).toNNReal

private lemma measurable_eval_label (u : U) {τ : (U → NodePast) × Wd → ℝ} (hτ : Measurable τ) :
    Measurable fun p : (U → NodePast) × Wd => p.2 u (τ p).toNNReal := by
  have he : Measurable fun q : C₀ × ℝ≥0 => q.1 q.2 := ContinuousEval.continuous_eval.measurable
  exact he.comp (((measurable_pi_apply u).comp measurable_snd).prodMk hτ.real_toNNReal)

private lemma measurable_posOf (x : E) (s : ℝ≥0) (J : Finset U) :
    Measurable fun p : (U → NodePast) × Wd => posOf x s J p.1 p.2 := by
  refine measurable_pi_iff.2 fun v => ?_
  have hy : ∀ u : U, Measurable fun p : (U → NodePast) × Wd => p.1 u :=
    fun u => (measurable_pi_apply u).comp measurable_fst
  refine (measurable_const.add (Finset.measurable_sum _ fun k _ => ?_)).add ?_
  · exact measurable_eval_label _ (hy _).snd.snd.snd.fst
  · exact measurable_eval_label _ (measurable_const.sub (hy _).snd.snd.fst)

/-- On a slice, the positions at time `s` depend on the tree through its past only. -/
private lemma past_eq_posOf (x : E) (s : ℝ≥0) (J : Finset U) (T : Tree) (w : Wd)
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    MotionAtCut.past x s J T w = posOf x s J (gen s T) w := by
  funext v
  have hv : v.val ∈ aliveAt (treeLife T) (treeSplit T) s := by
    rw [hj]; exact v.property
  have hanc : ∀ k ∈ Finset.range v.val.length,
      pastGen s (v.val.take k) T = (false, true, birthTime (treeLife T) (v.val.take k),
        treeLife T (v.val.take k), treeSplit T (v.val.take k)) := by
    intro k hk
    have hk' : k < v.val.length := Finset.mem_range.1 hk
    have hne : v.val.take k ≠ v.val := by
      intro h
      have := congrArg List.length h
      rw [List.length_take] at this
      omega
    have hle := birthTime_lt_of_prefix hp (List.take_prefix k v.val) hne
    have hbs : birthTime (treeLife T) (v.val.take k) + treeLife T (v.val.take k) ≤ s :=
      hle.trans hv.2.1
    refine TreeMarkov.pastGen_of_dead (fun h => absurd h.2.2 (not_lt.2 hbs)) ⟨?_, hbs⟩
    intro i hi
    rw [List.length_take] at hi
    rw [List.take_take, min_eq_left (by omega)]
    exact hv.1 i (by omega)
  simp only [MotionAtCut.past, branchPosition, posOf, gen, TreeMarkov.pastGen_of_alive hv]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by rw [hanc k hk]

/-! ### Integration over a slice -/

/-- Pairing the trees and the path families label by label. -/
private def pairUp (J : Finset U) (p : (J → Tree) × (J → Wd)) (v : J) : F := (p.1 v, p.2 v)

private lemma measurable_pairUp (J : Finset U) : Measurable (pairUp (d := d) J) :=
  measurable_pi_iff.2 fun v => ((measurable_pi_apply v).comp measurable_fst).prodMk
    ((measurable_pi_apply v).comp measurable_snd)

private lemma map_pairUp (J : Finset U) :
    ((Measure.pi fun _ : J => treeLaw).prod (Measure.pi fun _ : J => MotionAtCut.paths d)).map
      (pairUp J) = Measure.pi fun _ : J => H d := by
  have h := map_prodArrow_pi_prod (ι := J) treeLaw (MotionAtCut.paths d)
  rw [← h, Measure.map_map (measurable_pairUp J) (MeasurableEquiv.measurable _)]
  exact Measure.map_id

private lemma measurable_fresh (s : ℝ≥0) (J : Finset U) :
    Measurable fun z : F => MotionAtCut.fresh s J z.1 z.2 := by
  refine measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun u => ?_
  have hw : ∀ a : U, Measurable fun z : F => z.2 a :=
    fun a => (measurable_pi_apply a).comp measurable_snd
  by_cases hu : u = []
  · simp only [MotionAtCut.fresh, hu, ite_true]
    exact BrownianCuts.measurable_inc_joint.comp ((measurable_const.sub
      ((measurable_birthTime_anc v.val).comp measurable_fst)).real_toNNReal.prodMk (hw v))
  · simp only [MotionAtCut.fresh, hu, ite_false]
    exact hw _

private lemma measurable_posOf_gen (x : E) (s : ℝ≥0) (J : Finset U) :
    Measurable fun z : F => posOf x s J (gen s z.1) z.2 := by
  have hg : Measurable fun z : F => gen s z.1 := (measurable_gen s).comp measurable_fst
  have hm : Measurable fun z : F => (gen s z.1, z.2) := hg.prodMk measurable_snd
  have h := (measurable_posOf x s J).comp hm
  simpa only [Function.comp_def] using h

private lemma measurable_marks (s : ℝ≥0) (J : Finset U) :
    Measurable fun z : F => pairUp J (shifts s J z.1, MotionAtCut.fresh s J z.1 z.2) :=
  (measurable_pairUp J).comp
    (((measurable_shifts s J).comp measurable_fst).prodMk (measurable_fresh s J))

private lemma measurable_cutIntegrand (x : E) (s : ℝ≥0) (J : Finset U)
    {Φ : (J → E) × (J → F) → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun z : F => Φ (posOf x s J (gen s z.1) z.2,
      pairUp J (shifts s J z.1, MotionAtCut.fresh s J z.1 z.2)) :=
  hΦ.comp ((measurable_posOf_gen x s J).prodMk (measurable_marks s J))

private lemma measurable_freshIntegral (x : E) (s : ℝ≥0) (J : Finset U)
    {Φ : (J → E) × (J → F) → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun z : F => ∫⁻ z', Φ (posOf x s J (gen s z.1) z.2, z')
      ∂(Measure.pi fun _ : J => H d) := by
  have hm : Measurable fun q : F × (J → F) => (posOf x s J (gen s q.1.1) q.1.2, q.2) :=
    ((measurable_posOf_gen x s J).comp measurable_fst).prodMk measurable_snd
  exact (hΦ.comp hm).lintegral_prod_right'

/-- The integral over all the paths, for a given past and given shifted trees. -/
private noncomputable def pathIntegral (x : E) (s : ℝ≥0) (J : Finset U)
    (Φ : (J → E) × (J → F) → ℝ≥0∞) (p : (U → NodePast) × (J → Tree)) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ w', Φ (posOf x s J p.1 w, pairUp J (p.2, w'))
    ∂(Measure.pi fun _ : J => MotionAtCut.paths d) ∂(MotionAtCut.paths d)

private lemma measurable_freshPaths (x : E) (s : ℝ≥0) (J : Finset U)
    {Φ : (J → E) × (J → F) → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun q : ((U → NodePast) × (J → Tree)) × Wd =>
      ∫⁻ w', Φ (posOf x s J q.1.1 q.2, pairUp J (q.1.2, w'))
        ∂(Measure.pi fun _ : J => MotionAtCut.paths d) := by
  have h1 : Measurable fun q : (((U → NodePast) × (J → Tree)) × Wd) × (J → Wd) =>
      (q.1.1.1, q.1.2) := measurable_fst.fst.fst.prodMk measurable_fst.snd
  have h2 : Measurable fun q : (((U → NodePast) × (J → Tree)) × Wd) × (J → Wd) =>
      (q.1.1.2, q.2) := measurable_fst.fst.snd.prodMk measurable_snd
  exact (hΦ.comp (((measurable_posOf x s J).comp h1).prodMk
    ((measurable_pairUp J).comp h2))).lintegral_prod_right'

private lemma measurable_pathIntegral (x : E) (s : ℝ≥0) (J : Finset U)
    {Φ : (J → E) × (J → F) → ℝ≥0∞} (hΦ : Measurable Φ) : Measurable (pathIntegral x s J Φ) :=
  (measurable_freshPaths x s J hΦ).lintegral_prod_right'

/-- On a slice, the fresh paths are integrated independently of the positions. -/
private lemma lintegral_cut (x : E) (s : ℝ≥0) (J : Finset U) {Φ : (J → E) × (J → F) → ℝ≥0∞}
    (hΦ : Measurable Φ) (T : Tree) (hT : ∀ u, 0 < treeLife T u)
    (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    ∫⁻ w, Φ (posOf x s J (gen s T) w, pairUp J (shifts s J T, MotionAtCut.fresh s J T w))
        ∂(MotionAtCut.paths d) = pathIntegral x s J Φ (gen s T, shifts s J T) := by
  have hpast : MotionAtCut.past x s J T = posOf x s J (gen s T) :=
    funext fun w => past_eq_posOf x s J T w hT hj
  have hTm : Measurable fun w : Wd => (gen s T, w) := measurable_const.prodMk measurable_id
  have hpm : Measurable fun w : Wd => posOf x s J (gen s T) w := by
    have h := (measurable_posOf x s J).comp hTm
    simpa only [Function.comp_def] using h
  have hfm : Measurable (MotionAtCut.fresh (d := d) s J T) :=
    (measurable_fresh s J).comp measurable_prodMk_left
  have hc := MotionAtCut.cut x s J T hT hj
  rw [hpast] at hc
  have hG : Measurable fun q : (J → E) × (J → Wd) => Φ (q.1, pairUp J (shifts s J T, q.2)) :=
    hΦ.comp (measurable_fst.prodMk
      ((measurable_pairUp J).comp (measurable_const.prodMk measurable_snd)))
  have h1 := lintegral_map (μ := MotionAtCut.paths d) hG (hpm.prodMk hfm)
  rw [hc, lintegral_prod _ hG.aemeasurable, lintegral_map hG.lintegral_prod_right' hpm] at h1
  exact h1.symm

/-- Integrating the shifted trees and the paths label by label. -/
private lemma lintegral_pathIntegral (x : E) (s : ℝ≥0) (J : Finset U)
    {Φ : (J → E) × (J → F) → ℝ≥0∞} (hΦ : Measurable Φ) (y : U → NodePast) :
    ∫⁻ t, pathIntegral x s J Φ (y, t) ∂(Measure.pi fun _ : J => treeLaw) =
      ∫⁻ w, ∫⁻ z', Φ (posOf x s J y w, z') ∂(Measure.pi fun _ : J => H d)
        ∂(MotionAtCut.paths d) := by
  have hm : Measurable fun q : (J → Tree) × Wd =>
      (((y, q.1), q.2) : ((U → NodePast) × (J → Tree)) × Wd) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hsw := (measurable_freshPaths x s J hΦ).comp hm
  refine (lintegral_lintegral_swap (f := fun (t : J → Tree) (w : Wd) =>
    ∫⁻ w', Φ (posOf x s J y w, pairUp J (t, w')) ∂(Measure.pi fun _ : J => MotionAtCut.paths d))
    hsw.aemeasurable).trans (lintegral_congr fun w => ?_)
  have hΦp : Measurable fun z' : J → F => Φ (posOf x s J y w, z') :=
    hΦ.comp measurable_prodMk_left
  rw [← map_pairUp (d := d) J, lintegral_map hΦp (measurable_pairUp J)]
  exact (lintegral_prod _ (hΦp.comp (measurable_pairUp J)).aemeasurable).symm

/-- On a slice, the shifted trees are integrated independently of the past. -/
private lemma lintegral_shifts (s : ℝ≥0) (J : Finset U) {Θ : (U → NodePast) × (J → Tree) → ℝ≥0∞}
    (hΘ : Measurable Θ) :
    ∫⁻ T in sliceTree s J, Θ (gen s T, shifts s J T) ∂treeLaw =
      ∫⁻ T in sliceTree s J, ∫⁻ t, Θ (gen s T, t) ∂(Measure.pi fun _ : J => treeLaw) ∂treeLaw := by
  have h := lintegral_map (μ := treeLaw.restrict (sliceTree s J)) hΘ
    ((measurable_gen s).prodMk (measurable_shifts s J))
  rw [map_gen_shifts, lintegral_prod _ hΘ.aemeasurable,
    lintegral_map hΘ.lintegral_prod_right' (measurable_gen s)] at h
  exact h.symm

private lemma restrict_slice (s : ℝ≥0) (J : Finset U) :
    (H d).restrict (sliceTree s J ×ˢ (Set.univ : Set Wd)) =
      (treeLaw.restrict (sliceTree s J)).prod (MotionAtCut.paths d) := by
  change (treeLaw.prod (MotionAtCut.paths d)).restrict _ = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

/-- The integral over a slice of a function of the positions, the shifted trees and the fresh paths.
-/
private lemma lintegral_slice (x : E) (s : ℝ≥0) (J : Finset U) {Φ : (J → E) × (J → F) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ z in sliceTree s J ×ˢ (Set.univ : Set Wd), Φ (posOf x s J (gen s z.1) z.2,
        pairUp J (shifts s J z.1, MotionAtCut.fresh s J z.1 z.2)) ∂H d =
      ∫⁻ z in sliceTree s J ×ˢ (Set.univ : Set Wd), ∫⁻ z', Φ (posOf x s J (gen s z.1) z.2, z')
        ∂(Measure.pi fun _ : J => H d) ∂H d := by
  rw [restrict_slice, lintegral_prod _ (measurable_cutIntegrand x s J hΦ).aemeasurable,
    lintegral_prod _ (measurable_freshIntegral x s J hΦ).aemeasurable]
  have hcut : ∀ᵐ T ∂treeLaw, T ∈ sliceTree s J →
      ∫⁻ w, Φ (posOf x s J (gen s T) w, pairUp J (shifts s J T, MotionAtCut.fresh s J T w))
        ∂(MotionAtCut.paths d) = pathIntegral x s J Φ (gen s T, shifts s J T) := by
    filter_upwards [ae_treeLife_pos] with T hT hj
    exact lintegral_cut x s J hΦ T hT hj
  refine (setLIntegral_congr_fun_ae (measurableSet_sliceTree s J) hcut).trans ?_
  refine (lintegral_shifts s J (measurable_pathIntegral x s J hΦ)).trans ?_
  exact lintegral_congr fun T => lintegral_pathIntegral x s J hΦ (gen s T)

/-! ### Transport to the probability space -/

private lemma measurable_clusters (h : ℝ≥0) (J : Finset U) {g : (J → E) × (J → M) → ℝ≥0∞}
    (hg : Measurable g) :
    Measurable fun p : (J → E) × (J → F) => g (p.1, fun v => X (p.1 v) h (p.2 v)) := by
  refine hg.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun v => ?_))
  have hm : Measurable fun p : (J → E) × (J → F) => (p.1 v, h, p.2 v) :=
    ((measurable_pi_apply v).comp measurable_fst).prodMk
      (measurable_const.prodMk ((measurable_pi_apply v).comp measurable_snd))
  exact LabelPositions.measurable_branchingTree.comp hm

private lemma ae_life_pos (ht : IsBrownianBranching L D W P) :
    ∀ᵐ ω ∂P, ∀ u, 0 < treeLife (cfg ht ω).1 u := by
  obtain ⟨hcfg, hlaw⟩ := BrownianCuts.law ht
  have hH : ∀ᵐ z ∂H d, ∀ u, 0 < treeLife z.1 u :=
    Measure.quasiMeasurePreserving_fst.ae ae_treeLife_pos
  rw [← hlaw] at hH
  exact ae_of_ae_map hcfg.aemeasurable hH

private lemma setOf_live_eq (ht : IsBrownianBranching L D W P) (s : ℝ≥0) (J : Finset U) :
    {ω | live L D s ω = ↑J} = cfg ht ⁻¹' (sliceTree s J ×ˢ (Set.univ : Set Wd)) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
  rfl

private lemma pos_eq_posOf (ht : IsBrownianBranching L D W P) (x : E) (s : ℝ≥0) (J : Finset U) {ω : Ω}
    (hp : ∀ u, 0 < treeLife (cfg ht ω).1 u) (hω : live L D s ω = ↑J) :
    (fun v : J => pos x L W s ω v) = posOf x s J (gen s (cfg ht ω).1) (cfg ht ω).2 :=
  past_eq_posOf x s J (cfg ht ω).1 (cfg ht ω).2 hp hω

private lemma cluster_eq (ht : IsBrownianBranching L D W P) (x : E) (s h : ℝ≥0) (J : Finset U) {ω : Ω}
    (hp : ∀ u, 0 < treeLife (cfg ht ω).1 u) (hω : live L D s ω = ↑J) (v : J) :
    descendantCluster x L D W (s + h) v ω =
      X (pos x L W s ω v) h
        (pairUp J (shifts s J (cfg ht ω).1, MotionAtCut.fresh s J (cfg ht ω).1 (cfg ht ω).2) v) := by
  have hv : v.val ∈ live L D s ω := by
    rw [hω]; exact v.property
  exact descendantCluster_eq x s h J (cfg ht ω).1 (cfg ht ω).2 v hp hv

/-- Fresh marked trees at the living labels: on the event that the living labels at time `s` are the
elements of `J`, the clusters of their descendants after a further time `h` can be replaced under
the integral by the branching trees of independent trees and path families with law `H d`, started
from the positions at time `s`. No normalization by the probability of the event is made. -/
theorem slice (ht : IsBrownianBranching L D W P) (x : EuclideanSpace ℝ (Fin d)) (s h : ℝ≥0)
    (J : Finset (List Bool))
    (g : ((J → EuclideanSpace ℝ (Fin d)) × (J → Measure (EuclideanSpace ℝ (Fin d)))) → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ ω in {ω | live L D s ω = ↑J},
        g ((fun v => pos x L W s ω v), fun v => descendantCluster x L D W (s + h) v ω) ∂P) =
      ∫⁻ ω in {ω | live L D s ω = ↑J}, ∫⁻ z,
        g ((fun v => pos x L W s ω v), fun v => X (pos x L W s ω v) h (z v))
          ∂Measure.pi (fun _ : J => H d) ∂P := by
  obtain ⟨hcfg, hlaw⟩ := BrownianCuts.law ht
  have hΦ := measurable_clusters (d := d) h J hg
  have hS : MeasurableSet (sliceTree s J ×ˢ (Set.univ : Set Wd)) :=
    (measurableSet_sliceTree s J).prod MeasurableSet.univ
  have key := lintegral_slice x s J hΦ
  have h₁ := setLIntegral_map (μ := P) hS (measurable_cutIntegrand x s J hΦ) hcfg
  have h₂ := setLIntegral_map (μ := P) hS (measurable_freshIntegral x s J hΦ) hcfg
  rw [hlaw] at h₁ h₂
  have hmeas := hcfg hS
  rw [← setOf_live_eq ht s J] at h₁ h₂ hmeas
  refine (setLIntegral_congr_fun_ae hmeas ?_).trans
    ((h₁.symm.trans (key.trans h₂)).trans (setLIntegral_congr_fun_ae hmeas ?_))
  · filter_upwards [ae_life_pos ht] with ω hp hω
    rw [← pos_eq_posOf ht x s J hp hω, funext fun v => cluster_eq ht x s h J hp hω v]
  · filter_upwards [ae_life_pos ht] with ω hp hω
    rw [← pos_eq_posOf ht x s J hp hω]

end Target

end Kallenberg.Internal.ParticleSystems.LivingForest
