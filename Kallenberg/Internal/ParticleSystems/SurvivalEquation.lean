/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.RootSegments
-- `import all` for the private `N_eq_map_trajN`, `measurable_J_integrand`, `measurable_add_Z`, `measurable_pre`, `measurable_trajN_fixed`, `trajN`
import all Kallenberg.Internal.ParticleSystems.RootSegments
public import Kallenberg.Internal.ParticleSystems.LabelPositions
import Kallenberg.Internal.JumpProcess.GenealogyGeneratingFunctions
-- `import all` for the private `aliveAt_cons_iff`, `treeDecomp`, `treeLaw_map_treeDecomp`
import all Kallenberg.Internal.JumpProcess.GenealogyGeneratingFunctions
import Mathlib.MeasureTheory.Group.Arithmetic
import Kallenberg.Internal.ParticleSystems.TimedBirths
-- `import all` for the private `branchPosition_cons`
import all Kallenberg.Internal.ParticleSystems.TimedBirths

/-! # Auxiliary results: First death decomposition of surviving paths

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval
open Kallenberg.Internal.JumpProcess Kallenberg.Internal.ParticleSystems.MotionInputs
  Kallenberg.Internal.ParticleSystems.BrownianCuts Kallenberg.Internal.ParticleSystems.LabelPositions
  Kallenberg.Internal.ParticleSystems.RootSegments

namespace Kallenberg.Internal.ParticleSystems.SurvivalEquation

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Measure E
local notation "Z" => ℝ → M
local notation "C₀" => C(ℝ≥0, E)
local notation "Wd" => List Bool → C₀
local notation "F" => Tree × Wd

/-- The law, restricted to the survival up to time `t`, of the path of the ancestors on `[b, t]` of
the population at time `t`, for a branching tree started at time `b` from one particle at `x`. -/
noncomputable def ancestralPathLaw (t : ℝ≥0) (b : ℝ) (x : E) : Measure Z :=
  ((H d).restrict {z | (aliveAt (treeLife z.1) (treeSplit z.1) ((t : ℝ) - b).toNNReal).Nonempty}).map
    fun z u => if b ≤ u ∧ u ≤ t then A x ((t : ℝ) - b).toNNReal (u - b).toNNReal z else 0

/-- The joint law of the tree and of its paths is a probability measure. -/
local instance survivalEquationIsProbabilityMeasureH (n : ℕ) : IsProbabilityMeasure (H n) := prob n

/-- The Brownian path law is a probability measure. -/
local instance survivalEquationIsProbabilityMeasureBeta (n : ℕ) : IsProbabilityMeasure (β n) :=
  (brown n).1

/-- The law of the tree is a probability measure. -/
local instance survivalEquationIsProbabilityMeasureTreeLaw : IsProbabilityMeasure treeLaw := by
  unfold treeLaw; infer_instance

attribute [local instance] rootSegmentsMeasurableAdd₂Z rootSegmentsMeasurableAddZ

/-! ### Survival set and ancestral path -/

private def Sv (r : ℝ≥0) : Set F := {z | (aliveAt (treeLife z.1) (treeSplit z.1) r).Nonempty}

private noncomputable def φ (t : ℝ≥0) (b : ℝ) (x : E) (z : F) : Z :=
  fun u => if b ≤ u ∧ u ≤ t then A x ((t : ℝ) - b).toNNReal (u - b).toNNReal z else 0

private lemma R_eq (t : ℝ≥0) (b : ℝ) (x : E) :
    ancestralPathLaw t b x = ((H d).restrict (Sv ((t : ℝ) - b).toNNReal)).map (φ t b x) := rfl

private lemma measurableSet_Sv_joint :
    MeasurableSet {p : ℝ≥0 × F | p.2 ∈ Sv (d := d) p.1} := by
  have h : {p : ℝ≥0 × F | p.2 ∈ Sv (d := d) p.1} =
      ⋃ u : List Bool, (fun p : ℝ≥0 × F => (p.1, p.2.1)) ⁻¹'
        {z : ℝ≥0 × Tree | u ∈ aliveAt (treeLife z.2) (treeSplit z.2) z.1} := by
    ext p
    simp [Sv, Set.Nonempty]
  rw [h]
  exact MeasurableSet.iUnion fun u => (member u).preimage (by fun_prop)

private lemma measurableSet_Sv (r : ℝ≥0) : MeasurableSet (Sv (d := d) r) :=
  measurableSet_Sv_joint.preimage (measurable_const.prodMk measurable_id)

private lemma measurable_φ_joint (t : ℝ≥0) :
    Measurable fun p : ℝ × E × F => φ t p.1 p.2.1 p.2.2 := by
  refine measurable_pi_iff.2 fun u => ?_
  have hc : MeasurableSet {p : ℝ × E × F | p.1 ≤ u ∧ u ≤ (t : ℝ)} :=
    (measurableSet_le measurable_fst measurable_const).inter (MeasurableSet.const _)
  refine Measurable.ite hc ?_ measurable_const
  have hm : Measurable fun p : ℝ × E × F =>
      (p.2.1, ((t : ℝ) - p.1).toNNReal, (u - p.1).toNNReal, p.2.2) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_const.sub measurable_fst).real_toNNReal.prodMk
        ((measurable_const.sub measurable_fst).real_toNNReal.prodMk
          (measurable_snd.comp measurable_snd)))
  exact (measurable_ancestralTree (d := d)).comp hm

private lemma measurable_φ (t : ℝ≥0) (b : ℝ) (x : E) : Measurable (φ t b x) :=
  (measurable_φ_joint t).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- The restricted ancestral path law depends measurably on the starting time and point. -/
theorem measurable_ancestralPathLaw (t : ℝ≥0) : Measurable (Function.uncurry (ancestralPathLaw (d := d) t)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hS : MeasurableSet {q : (ℝ × E) × F |
      q.2 ∈ Sv (d := d) ((t : ℝ) - q.1.1).toNNReal ∧ φ t q.1.1 q.1.2 q.2 ∈ B} := by
    refine MeasurableSet.inter ?_ ?_
    · have hm : Measurable fun q : (ℝ × E) × F => (((t : ℝ) - q.1.1).toNNReal, q.2) :=
        (measurable_const.sub (measurable_fst.comp measurable_fst)).real_toNNReal.prodMk
          measurable_snd
      exact measurableSet_Sv_joint.preimage hm
    · have hm : Measurable fun q : (ℝ × E) × F => (q.1.1, q.1.2, q.2) := by fun_prop
      exact hB.preimage ((measurable_φ_joint t).comp hm)
  have h := measurable_measure_prodMk_left (ν := H d) hS
  convert h using 1
  funext a
  rw [Function.uncurry, R_eq, Measure.map_apply (measurable_φ t _ _) hB,
    Measure.restrict_apply (hB.preimage (measurable_φ t _ _))]
  congr 1
  ext z
  simp [and_comm]

private lemma R_univ_le (t : ℝ≥0) (b : ℝ) (x : E) : ancestralPathLaw t b x Set.univ ≤ 1 := by
  rw [R_eq, Measure.map_apply (measurable_φ t b x) MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ]
  exact prob_le_one

/-- The restricted ancestral path law is a finite measure. -/
local instance survivalEquationIsFiniteMeasureR(t : ℝ≥0) (b : ℝ) (x : E) :
    IsFiniteMeasure (ancestralPathLaw t b x) := ⟨(R_univ_le t b x).trans_lt ENNReal.one_lt_top⟩

private lemma H_Sv (r : ℝ≥0) : H d (Sv r) = ENNReal.ofReal ((1 + (r : ℝ))⁻¹) := by
  have hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0, (aliveAt (treeLife T) (treeSplit T) t).Finite := by
    filter_upwards [ae_finite_born] with T hT t
    exact aliveAt_finite (fun s => hT s) t
  rw [← treeLaw_treePop_pos hfin r]
  have h1 : (H d).map Prod.fst = treeLaw := by
    rw [H, Measure.map_fst_prod, measure_univ, one_smul]
  have hm : MeasurableSet {T : Tree | 0 < treePop T r} :=
    measurable_treePop r measurableSet_Ioi
  rw [← h1, Measure.map_apply measurable_fst hm]
  have hfin' : ∀ᵐ z ∂H d, ∀ t : ℝ≥0, (aliveAt (treeLife z.1) (treeSplit z.1) t).Finite :=
    Measure.quasiMeasurePreserving_fst.ae hfin
  refine measure_congr ?_
  filter_upwards [hfin'] with z hz
  refine propext ?_
  change (aliveAt (treeLife z.1) (treeSplit z.1) r).Nonempty ↔ 0 < treePop z.1 r
  rw [treePop, Set.ncard_pos (hz r)]

private lemma mass {t : ℝ≥0} {b : ℝ} (ht : b ≤ t) : H d (Sv ((t : ℝ) - b).toNNReal) = p t b := by
  rw [H_Sv, Real.coe_toNNReal _ (sub_nonneg.2 ht), p, add_sub_assoc]

/-! ### Decomposition of the tree at the root -/

private def dec (z : F) : ((ℝ × Bool) × C₀) × (F × F) :=
  ((z.1 [], z.2 []), ((subtree [false] z.1, fun u => z.2 (false :: u)),
    (subtree [true] z.1, fun u => z.2 (true :: u))))

private lemma map_comm₄ {α β' γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β']
    [MeasurableSpace γ] [MeasurableSpace δ] (a : Measure α) (b : Measure β') (c : Measure γ)
    (e : Measure δ) [SFinite a] [SFinite b] [SFinite c] [SFinite e] :
    ((a.prod b).prod (c.prod e)).map (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      (a.prod c).prod (b.prod e) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hs : Measurable fun q : (α × β') × (γ × δ) => ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by
    fun_prop
  have hfs : Measurable fun q : (α × β') × (γ × δ) => f ((q.1.1, q.2.1), (q.1.2, q.2.2)) :=
    hf.comp hs
  rw [lintegral_map hf hs, lintegral_prod _ hfs.aemeasurable,
    lintegral_prod _ hfs.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ hf.aemeasurable, lintegral_prod _ hf.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun x => ?_
  have h1 : ∀ y : β', ∫⁻ q : γ × δ, f ((x, q.1), (y, q.2)) ∂c.prod e =
      ∫⁻ u, ∫⁻ v, f ((x, u), (y, v)) ∂e ∂c := fun y =>
    lintegral_prod _ (hf.comp (by fun_prop)).aemeasurable
  have h2 : ∀ u : γ, ∫⁻ q : β' × δ, f ((x, u), q) ∂b.prod e =
      ∫⁻ y, ∫⁻ v, f ((x, u), (y, v)) ∂e ∂b := fun u =>
    lintegral_prod _ (hf.comp (by fun_prop)).aemeasurable
  simp only [h1, h2]
  refine lintegral_lintegral_swap ?_
  have h3 : Measurable fun q : (β' × γ) × δ => f ((x, q.1.2), (q.1.1, q.2)) :=
    hf.comp (by fun_prop)
  exact h3.lintegral_prod_right'.aemeasurable

private lemma measurable_treeDecomp : Measurable treeDecomp :=
  (measurable_pi_apply _).prodMk
    ((measurable_pi_iff.2 fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun _ => measurable_pi_apply _))

private lemma measurable_dec: Measurable (dec (d := d)) := by
  have h1 : Measurable fun z : F => treeDecomp z.1 := measurable_treeDecomp.comp measurable_fst
  have h2 : ∀ u, Measurable fun z : F => z.2 u := fun u =>
    (measurable_pi_apply u).comp measurable_snd
  exact ((measurable_fst.comp h1).prodMk (h2 [])).prodMk
    (((measurable_fst.comp (measurable_snd.comp h1)).prodMk
        (measurable_pi_iff.2 fun u => h2 (false :: u))).prodMk
      ((measurable_snd.comp (measurable_snd.comp h1)).prodMk
        (measurable_pi_iff.2 fun u => h2 (true :: u))))

private lemma map_dec :
    (H d).map dec = (pairLaw.prod (β d)).prod ((H d).prod (H d)) := by
  let Q : Measure Wd := Measure.infinitePi fun _ : List Bool => β d
  let c : Wd → C₀ × (Wd × Wd) := fun z =>
    (z [], (fun u => z (false :: u)), (fun u => z (true :: u)))
  have hc : Measurable c :=
    (measurable_pi_apply _).prodMk
      ((measurable_pi_iff.2 fun u => measurable_pi_apply _).prodMk
        (measurable_pi_iff.2 fun u => measurable_pi_apply _))
  have hcone : Q.map c = (β d).prod (Q.prod Q) := cones (β d)
  let σ₁ : ((ℝ × Bool) × (Tree × Tree)) × (C₀ × (Wd × Wd)) →
      ((ℝ × Bool) × C₀) × ((Tree × Tree) × (Wd × Wd)) :=
    fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
  let σ₂ : (Tree × Tree) × (Wd × Wd) → F × F := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
  have hσ₁ : Measurable σ₁ := by fun_prop
  have hσ₂ : Measurable σ₂ := by fun_prop
  have hd : (dec : F → _) = Prod.map id σ₂ ∘ σ₁ ∘ Prod.map treeDecomp c := rfl
  have hH : H d = treeLaw.prod Q := rfl
  rw [hd, ← Measure.map_map (measurable_id.prodMap hσ₂)
      (hσ₁.comp (measurable_treeDecomp.prodMap hc)),
    ← Measure.map_map hσ₁ (measurable_treeDecomp.prodMap hc), hH,
    ← Measure.map_prod_map _ _ measurable_treeDecomp hc, treeLaw_map_treeDecomp, hcone]
  have e1 : ((pairLaw.prod (treeLaw.prod treeLaw)).prod ((β d).prod (Q.prod Q))).map σ₁ =
      (pairLaw.prod (β d)).prod ((treeLaw.prod treeLaw).prod (Q.prod Q)) := map_comm₄ _ _ _ _
  have e2 : ((treeLaw.prod treeLaw).prod (Q.prod Q)).map σ₂ =
      (treeLaw.prod Q).prod (treeLaw.prod Q) := map_comm₄ _ _ _ _
  rw [e1, ← Measure.map_prod_map _ _ measurable_id hσ₂, Measure.map_id, e2]

/-! ### Pointwise description of the path on the event of positive lifetimes -/

private noncomputable def pos (x : E) (z : F) (r : ℝ≥0) (v : List Bool) : E :=
  branchPosition x (treeLife z.1) (fun u q => z.2 u q) v r

private lemma A_apply (x : E) (τ r : ℝ≥0) (z : F) {B : Set E} (hB : MeasurableSet B) :
    A x τ r z B = ∑' v : ancestorsAt (treeLife z.1) (treeSplit z.1) r τ,
      Measure.dirac (pos x z r v) B := Measure.sum_apply _ hB

private lemma A_of_empty {x : E} {τ r : ℝ≥0} {z : F}
    (h : ancestorsAt (treeLife z.1) (treeSplit z.1) r τ = ∅) : A x τ r z = 0 := by
  refine Measure.ext fun B hB => ?_
  rw [A_apply x τ r z hB, h]
  simp

private lemma pos_nil (x : E) (z : F) (r : ℝ≥0) : pos x z r [] = x + z.2 [] r := by
  simp [pos, branchPosition, birthTime_nil]

private lemma A_of_root {x : E} {τ r : ℝ≥0} {z : F}
    (h : ancestorsAt (treeLife z.1) (treeSplit z.1) r τ = {[]}) :
    A x τ r z = Measure.dirac (x + z.2 [] r) := by
  refine Measure.ext fun B hB => ?_
  rw [A_apply x τ r z hB, h, tsum_singleton ([] : List Bool)
    (fun v => Measure.dirac (pos x z r v) B), pos_nil]

private lemma φ_of_notMem {t : ℝ≥0} {b : ℝ} {z : F} (x : E)
    (h : z ∉ Sv ((t : ℝ) - b).toNNReal) : φ t b x z = 0 := by
  funext u
  rw [φ]
  split_ifs
  · refine A_of_empty (Set.eq_empty_of_forall_notMem ?_)
    rintro v ⟨-, w, hw, -⟩
    exact h ⟨w, hw⟩
  · rfl

private lemma aliveAt_of_lt_root {T : Tree} (hpos : ∀ u, 0 < treeLife T u) {r : ℝ≥0}
    (hlt : (r : ℝ) < treeLife T []) : aliveAt (treeLife T) (treeSplit T) r = {[]} := by
  ext u
  rw [Set.mem_singleton_iff]
  constructor
  · intro hu
    by_contra hne
    have h := birthTime_lt_of_prefix hpos (List.nil_prefix (l := u)) (Ne.symm hne)
    rw [birthTime_nil, zero_add] at h
    linarith [hu.2.1]
  · rintro rfl
    refine ⟨fun k hk => by simp at hk, ?_, ?_⟩
    · simp [birthTime_nil]
    · simpa [birthTime_nil] using hlt

private lemma ancestorsAt_of_lt_root {T : Tree} (hpos : ∀ u, 0 < treeLife T u) {r τ : ℝ≥0}
    (hlt : (r : ℝ) < treeLife T []) (h : (aliveAt (treeLife T) (treeSplit T) τ).Nonempty) :
    ancestorsAt (treeLife T) (treeSplit T) r τ = {[]} := by
  obtain ⟨w, hw⟩ := h
  rw [ancestorsAt, aliveAt_of_lt_root hpos hlt]
  ext v
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact ⟨fun hv => hv.1, fun hv => ⟨hv, w, hw, by simp [hv]⟩⟩

private lemma toNNReal_sub_lt {b l u : ℝ} (hl : 0 < l) (h : u < b + l) :
    ((u - b).toNNReal : ℝ) < l := by
  rw [Real.coe_toNNReal', max_lt_iff]
  exact ⟨by linarith, hl⟩

private lemma case_lt {t : ℝ≥0} {b : ℝ} (x : E) {z : F}
    (hpos : ∀ u, 0 < treeLife z.1 u) (hlt : (t : ℝ) < b + treeLife z.1 []) :
    z ∈ Sv ((t : ℝ) - b).toNNReal ∧ φ t b x z = trajN b t x (z.2 []) := by
  have hS : z ∈ Sv (d := d) ((t : ℝ) - b).toNNReal := by
    change (aliveAt _ _ _).Nonempty
    rw [aliveAt_of_lt_root hpos (toNNReal_sub_lt (hpos []) hlt)]
    exact ⟨[], rfl⟩
  refine ⟨hS, ?_⟩
  funext u
  rw [φ, trajN]
  split_ifs with hu
  · exact A_of_root (ancestorsAt_of_lt_root hpos
      (toNNReal_sub_lt (hpos []) (hu.2.trans_lt hlt)) hS)
  · rfl

private lemma case_false {τ : ℝ≥0} {z : F} (hle : treeLife z.1 [] ≤ (τ : ℝ))
    (hc : treeSplit z.1 [] = false) : z ∉ Sv τ := by
  rintro ⟨u, hu⟩
  cases u with
  | nil =>
    have := hu.2.2
    rw [birthTime_nil, zero_add] at this
    linarith
  | cons c w =>
    have h := hu.1 0 (by simp)
    simp [hc] at h

private def sub (c : Bool) (z : F) : F := (subtree [c] z.1, fun u => z.2 (c :: u))

private lemma aliveAt_cons {z : F} {l τ : ℝ≥0} (hl : (l : ℝ) = treeLife z.1 []) (hle : l ≤ τ)
    (hc : treeSplit z.1 [] = true) (c : Bool) (w : List Bool) :
    c :: w ∈ aliveAt (treeLife z.1) (treeSplit z.1) τ ↔
      w ∈ aliveAt (treeLife (sub c z).1) (treeSplit (sub c z).1) (τ - l) :=
  aliveAt_cons_iff z.1 c w τ l hl hle hc

private lemma nil_notMem {z : F} {l τ : ℝ≥0} (hl : (l : ℝ) = treeLife z.1 []) (hle : l ≤ τ) :
    [] ∉ aliveAt (treeLife z.1) (treeSplit z.1) τ := by
  intro h
  have h2 := h.2.2
  rw [birthTime_nil, zero_add, ← hl] at h2
  exact absurd (NNReal.coe_lt_coe.1 h2) (not_lt.2 hle)

private lemma mem_Sv_iff {z : F} {l τ : ℝ≥0} (hl : (l : ℝ) = treeLife z.1 []) (hle : l ≤ τ)
    (hc : treeSplit z.1 [] = true) :
    z ∈ Sv τ ↔ sub false z ∈ Sv (τ - l) ∨ sub true z ∈ Sv (τ - l) := by
  constructor
  · rintro ⟨u, hu⟩
    cases u with
    | nil => exact absurd hu (nil_notMem hl hle)
    | cons c w =>
      have h := (aliveAt_cons hl hle hc c w).1 hu
      cases c
      · exact Or.inl ⟨w, h⟩
      · exact Or.inr ⟨w, h⟩
  · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
    · exact ⟨false :: w, (aliveAt_cons hl hle hc false w).2 hw⟩
    · exact ⟨true :: w, (aliveAt_cons hl hle hc true w).2 hw⟩

private lemma ancestorsAt_split {z : F} {l r τ : ℝ≥0} (hl : (l : ℝ) = treeLife z.1 [])
    (hlr : l ≤ r) (hle : l ≤ τ) (hc : treeSplit z.1 [] = true) :
    ancestorsAt (treeLife z.1) (treeSplit z.1) r τ =
      (false :: ·) '' ancestorsAt (treeLife (sub false z).1) (treeSplit (sub false z).1)
          (r - l) (τ - l) ∪
        (true :: ·) '' ancestorsAt (treeLife (sub true z).1) (treeSplit (sub true z).1)
          (r - l) (τ - l) := by
  have key : ∀ (c : Bool) (w : List Bool),
      c :: w ∈ ancestorsAt (treeLife z.1) (treeSplit z.1) r τ ↔
        w ∈ ancestorsAt (treeLife (sub c z).1) (treeSplit (sub c z).1) (r - l) (τ - l) := by
    intro c w
    constructor
    · rintro ⟨h, v, hv, hwv⟩
      refine ⟨(aliveAt_cons hl hlr hc c w).1 h, ?_⟩
      cases v with
      | nil => simp at hwv
      | cons c' v =>
        obtain ⟨rfl, hwv'⟩ := List.cons_prefix_cons.1 hwv
        exact ⟨v, (aliveAt_cons hl hle hc c v).1 hv, hwv'⟩
    · rintro ⟨h, v, hv, hwv⟩
      exact ⟨(aliveAt_cons hl hlr hc c w).2 h, c :: v, (aliveAt_cons hl hle hc c v).2 hv,
        List.cons_prefix_cons.2 ⟨rfl, hwv⟩⟩
  ext u
  cases u with
  | nil =>
    simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false, or_self,
      iff_false]
    exact fun h => nil_notMem hl hlr h.1
  | cons c w =>
    rw [key]
    cases c <;> simp

private lemma A_split {z : F} {l r τ : ℝ≥0} (hl : (l : ℝ) = treeLife z.1 [])
    (hlr : l ≤ r) (hle : l ≤ τ) (hc : treeSplit z.1 [] = true) (x : E) :
    A x τ r z = A (x + z.2 [] l) (τ - l) (r - l) (sub false z) +
      A (x + z.2 [] l) (τ - l) (r - l) (sub true z) := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.add_apply, A_apply _ _ _ _ hB, A_apply _ _ _ _ hB, A_apply _ _ _ _ hB,
    ancestorsAt_split hl hlr hle hc]
  have hdisj : Disjoint
      ((false :: ·) '' ancestorsAt (treeLife (sub false z).1) (treeSplit (sub false z).1)
          (r - l) (τ - l))
      ((true :: ·) '' ancestorsAt (treeLife (sub true z).1) (treeSplit (sub true z).1)
          (r - l) (τ - l)) := by
    rw [Set.disjoint_left]
    rintro u ⟨v, -, rfl⟩ ⟨w, -, h⟩
    simp at h
  rw [ENNReal.summable.tsum_union_disjoint (f := fun v => Measure.dirac (pos x z r v) B) hdisj
      ENNReal.summable,
    tsum_image (fun v => Measure.dirac (pos x z r v) B) (List.cons_injective.injOn),
    tsum_image (fun v => Measure.dirac (pos x z r v) B) (List.cons_injective.injOn)]
  have hpos : ∀ (c : Bool) (w : List Bool),
      pos x z r (c :: w) = pos (x + z.2 [] l) (sub c z) (r - l) w := by
    intro c w
    have h := TimedBirths.branchPosition_cons x (treeLife z.1) z.2 c w r l hl hlr
    change branchPosition x (treeLife z.1) (fun u q => z.2 u q) (c :: w) r =
      branchPosition (x + z.2 [] l) (treeLife (subtree [c] z.1))
        (fun u q => z.2 (c :: u) q) w (r - l)
    have hsub : treeLife (subtree [c] z.1) = fun u => treeLife z.1 (c :: u) := rfl
    rw [hsub]
    exact h
  simp only [hpos]

private lemma case_true {t : ℝ≥0} {b s : ℝ} (x : E) {z : F}
    (hpos : ∀ u, 0 < treeLife z.1 u) (hs : s = b + treeLife z.1 []) (hle : s ≤ t)
    (hc : treeSplit z.1 [] = true) (y : E) (hy : y = x + z.2 [] (s - b).toNNReal) :
    (z ∈ Sv ((t : ℝ) - b).toNNReal ↔ sub false z ∈ Sv ((t : ℝ) - s).toNNReal ∨
        sub true z ∈ Sv ((t : ℝ) - s).toNNReal) ∧
      (z ∈ Sv ((t : ℝ) - b).toNNReal →
        φ t b x z = pre b s x (z.2 []) + (φ t s y (sub false z) + φ t s y (sub true z))) := by
  have hl0 := hpos []
  let l : ℝ≥0 := (s - b).toNNReal
  have hl : (l : ℝ) = treeLife z.1 [] := by
    simp only [l]
    rw [Real.coe_toNNReal _ (by linarith)]
    linarith
  have hsub : ∀ u : ℝ, s ≤ u → l ≤ (u - b).toNNReal ∧ (u - b).toNNReal - l = (u - s).toNNReal := by
    intro u hu
    have h1 : l ≤ (u - b).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
    refine ⟨h1, ?_⟩
    rw [← NNReal.coe_inj, NNReal.coe_sub h1, hl, Real.coe_toNNReal _ (by linarith),
      Real.coe_toNNReal _ (by linarith)]
    linarith
  obtain ⟨hτ, hτ'⟩ := hsub t hle
  refine ⟨by rw [mem_Sv_iff hl hτ hc, hτ'], fun hS => ?_⟩
  funext u
  simp only [Pi.add_apply, φ, pre]
  by_cases hbu : b ≤ u
  · by_cases hus : u < s
    · have h1 : ¬ (s ≤ u ∧ u ≤ t) := fun h => absurd h.1 (not_le.2 hus)
      rw [ite_eq_left ⟨hbu, hus.le.trans hle⟩, ite_eq_left ⟨hbu, hus⟩, ite_eq_right h1,
        ite_eq_right h1, add_zero, add_zero]
      exact A_of_root (ancestorsAt_of_lt_root hpos
        (toNNReal_sub_lt (hpos []) (by linarith)) hS)
    · have hsu : s ≤ u := not_lt.1 hus
      rw [ite_eq_right (fun h : b ≤ u ∧ u < s => hus h.2), zero_add]
      by_cases hut : u ≤ t
      · rw [ite_eq_left ⟨hbu, hut⟩, ite_eq_left ⟨hsu, hut⟩, ite_eq_left ⟨hsu, hut⟩]
        obtain ⟨hr, hr'⟩ := hsub u hsu
        rw [A_split hl hr hτ hc x, hτ', hr', hy]
      · rw [ite_eq_right (fun h : b ≤ u ∧ u ≤ t => hut h.2),
          ite_eq_right (fun h : s ≤ u ∧ u ≤ t => hut h.2),
          ite_eq_right (fun h : s ≤ u ∧ u ≤ t => hut h.2), add_zero]
  · have hsu : ¬ s ≤ u := fun h => hbu (by linarith)
    rw [ite_eq_right (fun h : b ≤ u ∧ u ≤ t => hbu h.1),
      ite_eq_right (fun h : b ≤ u ∧ u < s => hbu h.1),
      ite_eq_right (fun h : s ≤ u ∧ u ≤ t => hsu h.1),
      ite_eq_right (fun h : s ≤ u ∧ u ≤ t => hsu h.1), add_zero, add_zero]

/-! ### The event in the decomposed space -/

private def Ev (t : ℝ≥0) (b : ℝ) (x : E) (B : Set Z) : Set (((ℝ × Bool) × C₀) × (F × F)) :=
  {q | ((t : ℝ) < b + q.1.1.1 ∧ trajN b t x q.1.2 ∈ B) ∨
    (b + q.1.1.1 ≤ t ∧ q.1.1.2 = true ∧
      (q.2.1 ∈ Sv ((t : ℝ) - (b + q.1.1.1)).toNNReal ∨
        q.2.2 ∈ Sv ((t : ℝ) - (b + q.1.1.1)).toNNReal) ∧
      pre b (b + q.1.1.1) x q.1.2 +
        (φ t (b + q.1.1.1) (x + q.1.2 (b + q.1.1.1 - b).toNNReal) q.2.1 +
          φ t (b + q.1.1.1) (x + q.1.2 (b + q.1.1.1 - b).toNNReal) q.2.2) ∈ B)}

private lemma measurableSet_Ev (t : ℝ≥0) (b : ℝ) (x : E) {B : Set Z} (hB : MeasurableSet B) :
    MeasurableSet (Ev t b x B) := by
  have hl : Measurable fun q : ((ℝ × Bool) × C₀) × (F × F) => b + q.1.1.1 := by fun_prop
  have hw : Measurable fun q : ((ℝ × Bool) × C₀) × (F × F) => q.1.2 := by fun_prop
  have hc : Measurable fun q : ((ℝ × Bool) × C₀) × (F × F) => q.1.1.2 := by fun_prop
  have hz1 : Measurable fun q : ((ℝ × Bool) × C₀) × (F × F) => q.2.1 := by fun_prop
  have hz2 : Measurable fun q : ((ℝ × Bool) × C₀) × (F × F) => q.2.2 := by fun_prop
  have hr : Measurable fun q : ((ℝ × Bool) × C₀) × (F × F) =>
      ((t : ℝ) - (b + q.1.1.1)).toNNReal := (measurable_const.sub hl).real_toNNReal
  have hy : Measurable fun q : ((ℝ × Bool) × C₀) × (F × F) =>
      x + q.1.2 (b + q.1.1.1 - b).toNNReal :=
    measurable_const.add (ContinuousEval.continuous_eval.measurable.comp
      (hw.prodMk (hl.sub_const b).real_toNNReal))
  have hpre : Measurable fun q : ((ℝ × Bool) × C₀) × (F × F) => pre b (b + q.1.1.1) x q.1.2 :=
    measurable_pre.comp (measurable_const.prodMk (hl.prodMk (measurable_const.prodMk hw)))
  have hφ1 := (measurable_φ_joint (d := d) t).comp (hl.prodMk (hy.prodMk hz1))
  have hφ2 := (measurable_φ_joint (d := d) t).comp (hl.prodMk (hy.prodMk hz2))
  refine MeasurableSet.union ?_ ?_
  · exact (measurableSet_lt measurable_const hl).inter
      (hB.preimage ((measurable_trajN_fixed b t x).comp hw))
  · refine (measurableSet_le hl measurable_const).inter
      ((hc (measurableSet_singleton true)).inter (MeasurableSet.inter ?_ ?_))
    · exact (measurableSet_Sv_joint.preimage (hr.prodMk hz1)).union
        (measurableSet_Sv_joint.preimage (hr.prodMk hz2))
    · exact hB.preimage (hpre.add (hφ1.add hφ2))

private lemma R_apply_eq (t : ℝ≥0) (b : ℝ) (ht : b ≤ t) (x : E) {B : Set Z}
    (hB : MeasurableSet B) :
    ancestralPathLaw t b x B = ((pairLaw.prod (β d)).prod ((H d).prod (H d))) (Ev t b x B) := by
  rw [← map_dec, Measure.map_apply measurable_dec (measurableSet_Ev t b x hB), R_eq,
    Measure.map_apply (measurable_φ t b x) hB,
    Measure.restrict_apply (hB.preimage (measurable_φ t b x))]
  have hae : ∀ᵐ z ∂H d, ∀ u, 0 < treeLife z.1 u :=
    Measure.quasiMeasurePreserving_fst.ae ae_treeLife_pos
  refine measure_congr ?_
  filter_upwards [hae] with z hpos
  refine propext ?_
  change (φ t b x z ∈ B ∧ z ∈ Sv ((t : ℝ) - b).toNNReal) ↔
    (((t : ℝ) < b + treeLife z.1 [] ∧ trajN b t x (z.2 []) ∈ B) ∨
      (b + treeLife z.1 [] ≤ t ∧ treeSplit z.1 [] = true ∧
        (sub false z ∈ Sv ((t : ℝ) - (b + treeLife z.1 [])).toNNReal ∨
          sub true z ∈ Sv ((t : ℝ) - (b + treeLife z.1 [])).toNNReal) ∧
        pre b (b + treeLife z.1 []) x (z.2 []) +
          (φ t (b + treeLife z.1 []) (x + z.2 [] (b + treeLife z.1 [] - b).toNNReal)
              (sub false z) +
            φ t (b + treeLife z.1 []) (x + z.2 [] (b + treeLife z.1 [] - b).toNNReal)
              (sub true z)) ∈ B))
  by_cases hlt : (t : ℝ) < b + treeLife z.1 []
  · obtain ⟨h1, h2⟩ := case_lt x hpos hlt
    simp [h1, h2, hlt, not_le.2 hlt]
  · have hle := not_lt.1 hlt
    cases hc : treeSplit z.1 [] with
    | false =>
      have h1 : z ∉ Sv (d := d) ((t : ℝ) - b).toNNReal :=
        case_false (by rw [Real.coe_toNNReal _ (sub_nonneg.2 ht)]; linarith) hc
      simp [h1, hlt]
    | true =>
      obtain ⟨h1, h2⟩ := case_true x hpos rfl hle hc _ rfl
      constructor
      · rintro ⟨h3, h4⟩
        exact Or.inr ⟨hle, rfl, h1.1 h4, h2 h4 ▸ h3⟩
      · rintro (h | ⟨-, -, h3, h4⟩)
        · exact absurd h.1 hlt
        · exact ⟨(h2 (h1.2 h3)).symm ▸ h4, h1.2 h3⟩

/-! ### Integration over the two subtrees -/

private lemma section_pair (t : ℝ≥0) (s : ℝ) (hs : s ≤ t) (y : E) (c : Z) {B : Set Z}
    (hB : MeasurableSet B) :
    ((H d).prod (H d)) {q | (q.1 ∈ Sv ((t : ℝ) - s).toNNReal ∨ q.2 ∈ Sv ((t : ℝ) - s).toNNReal) ∧
        c + (φ t s y q.1 + φ t s y q.2) ∈ B} =
      ((ancestralPathLaw t s y ∗ ancestralPathLaw t s y).map (c + ·)) B +
        2 * (1 - p t s) * ((ancestralPathLaw t s y).map (c + ·)) B := by
  let S : Set F := Sv ((t : ℝ) - s).toNNReal
  have hS : MeasurableSet S := measurableSet_Sv _
  have hφ : Measurable (φ (d := d) t s y) := measurable_φ t s y
  have hc : Measurable fun z : Z => c + z := measurable_const_add c
  have hSc : H d Sᶜ = 1 - p t s := by rw [prob_compl_eq_one_sub hS, mass hs]
  let T : Set F := {z | c + φ t s y z ∈ B} ∩ S
  have hT : MeasurableSet T := (hB.preimage (hc.comp hφ)).inter hS
  have hTm : H d T = ((ancestralPathLaw t s y).map (c + ·)) B := by
    rw [Measure.map_apply hc hB, R_eq, Measure.map_apply hφ (hB.preimage hc),
      Measure.restrict_apply ((hB.preimage hc).preimage hφ)]
    rfl
  let W : Set (F × F) := {q | c + (φ t s y q.1 + φ t s y q.2) ∈ B} ∩ S ×ˢ S
  have hadd : Measurable fun q : F × F => φ t s y q.1 + φ t s y q.2 :=
    (hφ.comp measurable_fst).add (hφ.comp measurable_snd)
  have hW : MeasurableSet W := (hB.preimage (hc.comp hadd)).inter (hS.prod hS)
  have hWm : ((H d).prod (H d)) W = ((ancestralPathLaw t s y ∗ ancestralPathLaw t s y).map (c + ·)) B := by
    have hconv : ancestralPathLaw t s y ∗ ancestralPathLaw t s y = (((H d).prod (H d)).restrict (S ×ˢ S)).map
        fun q => φ t s y q.1 + φ t s y q.2 := by
      rw [Measure.conv, R_eq, Measure.map_prod_map _ _ hφ hφ, Measure.prod_restrict,
        Measure.map_map measurable_add_Z (hφ.prodMap hφ)]
      rfl
    rw [hconv, Measure.map_apply hc hB, Measure.map_apply hadd (hB.preimage hc),
      Measure.restrict_apply ((hB.preimage hc).preimage hadd)]
    rfl
  have hset : {q : F × F | (q.1 ∈ S ∨ q.2 ∈ S) ∧ c + (φ t s y q.1 + φ t s y q.2) ∈ B} =
      W ∪ (T ×ˢ Sᶜ ∪ Sᶜ ×ˢ T) := by
    ext ⟨z1, z2⟩
    by_cases h1 : z1 ∈ S <;> by_cases h2 : z2 ∈ S
    · simp [W, T, h1, h2]
    · simp [W, T, h1, h2, φ_of_notMem y h2]
    · simp [W, T, h1, h2, φ_of_notMem y h1]
    · simp [W, T, h1, h2]
  have hd1 : Disjoint W (T ×ˢ Sᶜ ∪ Sᶜ ×ˢ T) := by
    rw [Set.disjoint_left]
    rintro q ⟨-, h1, h2⟩ (h | h)
    · exact h.2 h2
    · exact h.1 h1
  have hd2 : Disjoint (T ×ˢ Sᶜ) (Sᶜ ×ˢ T) := by
    rw [Set.disjoint_left]
    rintro q h h'
    exact h'.1 h.1.2
  change ((H d).prod (H d)) {q : F × F | (q.1 ∈ S ∨ q.2 ∈ S) ∧
    c + (φ t s y q.1 + φ t s y q.2) ∈ B} = _
  rw [hset, measure_union hd1 ((hT.prod hS.compl).union (hS.compl.prod hT)),
    measure_union hd2 (hS.compl.prod hT), Measure.prod_prod, Measure.prod_prod, hWm, hTm, hSc]
  ring

private lemma measurable_R (t : ℝ≥0) (s : ℝ) : Measurable (ancestralPathLaw (d := d) t s) :=
  (measurable_ancestralPathLaw t).comp (measurable_const.prodMk measurable_id)

private lemma measurable_conv {G : E → Measure Z} (hG : Measurable G)
    (h1 : ∀ y, G y Set.univ ≤ 1) : Measurable fun y : E => G y ∗ G y := by
  let κ : Kernel E Z := ⟨G, hG⟩
  have hκ : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, h1⟩
  have h := ((κ ×ₖ κ).map fun q : Z × Z => q.1 + q.2).measurable
  convert h using 1
  funext y
  rw [Kernel.map_apply _ measurable_add_Z, Kernel.prod_apply]
  rfl

private lemma conv_univ_le {G : E → Measure Z}
    (h1 : ∀ y, G y Set.univ ≤ 1) (y : E) : (G y ∗ G y) Set.univ ≤ 1 := by
  have : IsFiniteMeasure (G y) := ⟨(h1 y).trans_lt ENNReal.one_lt_top⟩
  rw [Measure.conv, Measure.map_apply measurable_add_Z MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod]
  exact mul_le_one' (h1 y) (h1 y)

private lemma J_apply (b s : ℝ) (x : E) (G : E → Measure Z) (hG : Measurable G)
    (hGfin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y, G y Set.univ ≤ C) {B : Set Z} (hB : MeasurableSet B) :
    J b s G x B = ∫⁻ w, ((G (x + w (s - b).toNNReal)).map (pre b s x w + ·)) B ∂β d := by
  rw [J, Measure.bind_apply hB (measurable_J_integrand x G hG hGfin).aemeasurable]

/-- The integral over the root path and the two subtrees, for a split of the root at time `s`. -/
private lemma integral_split (t : ℝ≥0) (b s : ℝ) (hs : s ≤ t) (x : E) {B : Set Z}
    (hB : MeasurableSet B) :
    ∫⁻ w, ((H d).prod (H d)) {q | (q.1 ∈ Sv ((t : ℝ) - s).toNNReal ∨
          q.2 ∈ Sv ((t : ℝ) - s).toNNReal) ∧
        pre b s x w + (φ t s (x + w (s - b).toNNReal) q.1 +
          φ t s (x + w (s - b).toNNReal) q.2) ∈ B} ∂β d =
      J b s (fun y => ancestralPathLaw t s y ∗ ancestralPathLaw t s y) x B + 2 * (1 - p t s) * J b s (ancestralPathLaw t s) x B := by
  simp only [section_pair t s hs _ _ hB]
  have h1 := measurable_J_integrand (b := b) (s := s) x _
    (measurable_conv (measurable_R (d := d) t s) (R_univ_le (d := d) t s))
    ⟨1, ENNReal.one_lt_top, conv_univ_le (R_univ_le (d := d) t s)⟩
  have h2 := measurable_J_integrand (b := b) (s := s) x _ (measurable_R (d := d) t s)
    ⟨1, ENNReal.one_lt_top, R_univ_le (d := d) t s⟩
  have h1' : Measurable fun w : C₀ => ((ancestralPathLaw t s (x + w (s - b).toNNReal) ∗
      ancestralPathLaw t s (x + w (s - b).toNNReal)).map (pre b s x w + ·)) B :=
    (Measure.measurable_coe hB).comp h1
  have h2' : Measurable fun w : C₀ =>
      ((ancestralPathLaw t s (x + w (s - b).toNNReal)).map (pre b s x w + ·)) B :=
    (Measure.measurable_coe hB).comp h2
  rw [lintegral_add_left h1', lintegral_const_mul _ h2',
    J_apply b s x _ (measurable_conv (measurable_R t s) (R_univ_le t s))
      ⟨1, ENNReal.one_lt_top, conv_univ_le (R_univ_le t s)⟩ hB,
    J_apply b s x _ (measurable_R t s) ⟨1, ENNReal.one_lt_top, R_univ_le t s⟩ hB]

/-! ### Integration over the first lifetime -/

private lemma lintegral_fairCoin (g : Bool → ℝ≥0∞) :
    ∫⁻ c, g c ∂fairCoin = 2⁻¹ * g true + 2⁻¹ * g false := by
  rw [fairCoin, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

private lemma lintegral_life {t b : ℝ} (ht : b ≤ t) (n : ℝ≥0∞) (K : ℝ → ℝ≥0∞) :
    ∫⁻ l, (if t < b + l then n else 2⁻¹ * K (b + l)) ∂expMeasure 2 =
      e b t * n + ∫⁻ s in Set.Ioc b t, e b s * K s := by
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := t - b))]
  congr 1
  · rw [setLIntegral_congr_fun (g := fun _ => n) measurableSet_Ioi fun l hl => ?_,
      setLIntegral_const, expMeasure_two_Ioi _ (sub_nonneg.2 ht), mul_comm, e]
    exact ite_eq_left (by have : t - b < l := hl; linarith)
  · have hdm : Measurable fun l : ℝ =>
        ENNReal.ofReal (if 0 ≤ l then 2 * Real.exp (-(2 * l)) else 0) :=
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).ennreal_ofReal
    rw [Set.compl_Ioi, expMeasure_two_eq_withDensity,
      restrict_withDensity measurableSet_Iic,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hdm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      ← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_left_eq_self (μ := volume)
        ((Set.Ioc b t).indicator fun s => e b s * K s) b]
    refine lintegral_congr_ae ?_
    have h0 : ∀ᵐ l : ℝ, l ≠ 0 := Measure.ae_ne volume 0
    filter_upwards [h0] with l hl
    by_cases h1 : l ≤ t - b
    · have h1' : ¬ t < b + l := by linarith
      rw [Set.indicator_of_mem (show l ∈ Set.Iic (t - b) from h1), Pi.mul_apply,
        ite_eq_right h1']
      rcases lt_or_gt_of_ne hl with h2 | h2
      · rw [ite_eq_right (not_le.2 h2), Set.indicator_of_notMem]
        · simp
        · exact fun h => by linarith [h.1]
      · rw [ite_eq_left h2.le, Set.indicator_of_mem (show b + l ∈ Set.Ioc b t from
          ⟨by linarith, by linarith⟩), e, add_sub_cancel_left,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, neg_mul, mul_comm 2, mul_assoc,
          ← mul_assoc 2, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    · rw [Set.indicator_of_notMem (show l ∉ Set.Iic (t - b) from h1), Set.indicator_of_notMem]
      exact fun h => h1 (by linarith [h.2])

/-- The survival mass of the ancestral path law, and its decomposition at the first death: either
the root lives beyond `t`, or it splits at a time `s` with two surviving children, or with exactly
one surviving child. -/
theorem ancestralPathLaw_univ_and_decomposition {d : ℕ} (t : ℝ≥0) (b : ℝ) (ht : b ≤ t) (x : EuclideanSpace ℝ (Fin d))
    {B : Set (ℝ → Measure (EuclideanSpace ℝ (Fin d)))} (hm : MeasurableSet B) :
    ancestralPathLaw t b x Set.univ = p t b ∧
      ancestralPathLaw t b x B = e b t * N b t x B + ∫⁻ s in Set.Ioc b (t : ℝ),
        e b s * (J b s (fun y => ancestralPathLaw t s y ∗ ancestralPathLaw t s y) x B +
          2 * (1 - p t s) * J b s (ancestralPathLaw t s) x B) := by
  refine ⟨?_, ?_⟩
  · rw [R_eq, Measure.map_apply (measurable_φ t b x) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, mass ht]
  have hE := measurableSet_Ev (d := d) t b x hm
  have hΘ := measurable_measure_prodMk_left (ν := (H d).prod (H d)) hE
  rw [R_apply_eq t b ht x hm, Measure.prod_apply hE, lintegral_prod _ hΘ.aemeasurable, pairLaw,
    lintegral_prod _ hΘ.lintegral_prod_right'.aemeasurable, ← lintegral_life ht]
  refine lintegral_congr fun l => ?_
  rw [lintegral_fairCoin]
  by_cases hlt : (t : ℝ) < b + l
  · have key : ∀ c : Bool, ∫⁻ w, ((H d).prod (H d))
        (Prod.mk ((l, c), w) ⁻¹' Ev t b x B) ∂β d = N b t x B := by
      intro c
      rw [N_eq_map_trajN, Measure.map_apply (measurable_trajN_fixed b t x) hm,
        ← lintegral_indicator_one (hm.preimage (measurable_trajN_fixed b t x))]
      refine lintegral_congr fun w => ?_
      by_cases hw : trajN b t x w ∈ B
      · have h : Prod.mk ((l, c), w) ⁻¹' Ev t b x B = Set.univ := by
          ext q; simp [Ev, hlt, hw]
        rw [h, measure_univ, Set.indicator_of_mem (show w ∈ trajN b t x ⁻¹' B from hw)]
        rfl
      · have h : Prod.mk ((l, c), w) ⁻¹' Ev t b x B = ∅ := by
          ext q; simp [Ev, hw, not_le.2 hlt]
        rw [h, measure_empty, Set.indicator_of_notMem (show w ∉ trajN b t x ⁻¹' B from hw)]
    rw [key, key, ite_eq_left hlt, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  · have hle := not_lt.1 hlt
    have hf : ∀ w, Prod.mk ((l, false), w) ⁻¹' Ev t b x B = ∅ := by
      intro w; ext q; simp [Ev, hlt]
    rw [ite_eq_right hlt, ← integral_split t b (b + l) hle x hm]
    simp only [hf, measure_empty, lintegral_zero, mul_zero, add_zero]
    congr 1
    refine lintegral_congr fun w => ?_
    congr 1
    ext q
    simp [Ev, hlt, hle]

end Kallenberg.Internal.ParticleSystems.SurvivalEquation
