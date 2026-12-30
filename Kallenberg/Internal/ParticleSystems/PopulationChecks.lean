/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsPopulations
public import Kallenberg.Internal.ParticleSystems.BrownianCuts
import Kallenberg.Internal.BrownianCalculus.BrownianPaths
-- `import all` for the private `branchingTree_props_of_finite`, `ancestralTree_props_of_finite`,
-- `branchingTree_zero_of_pos_of_eval_zero`, `ancestralTree_self`
import all Kallenberg.Internal.ParticleSystems.LabelPositions
-- `import all` for the private `indepFun_comp_measurePreserving`,
-- `isBrownianMotionFamily_of_measurePreserving`, `iIndepFun_of_comap_eq`
import all Kallenberg.Internal.ParticleSystems.MotionInputs

/-! # Auxiliary results: Existence, one root, and measurability of the forests

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BranchingPopulations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval
open Kallenberg.Internal.JumpProcess Kallenberg.Internal.ParticleSystems

universe u

namespace Kallenberg.Internal.ParticleSystems

local instance populationChecksIsProbabilityMeasureTreeLaw : IsProbabilityMeasure treeLaw := by
  unfold treeLaw
  infer_instance

local instance populationChecksIsProbabilityMeasureBeta (n : ℕ) : IsProbabilityMeasure (MotionInputs.β n) :=
  (MotionInputs.brown n).1

local instance populationChecksIsProbabilityMeasureH (d : ℕ) : IsProbabilityMeasure (BrownianCuts.H d) :=
  BrownianCuts.prob d

private lemma treeLaw_map_split :
    treeLaw.map (MeasurableEquiv.arrowProdEquivProdArrow ℝ Bool (List Bool)) =
      (Measure.infinitePi fun _ : List Bool => expMeasure 2).prod
        (Measure.infinitePi fun _ : List Bool => fairCoin) := by
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  symm
  refine Measure.eq_infinitePi (μ := fun _ : List Bool => (expMeasure 2).prod fairCoin) ?_
  intro s t ht
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ Bool (List Bool)
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let r : (List Bool → ℝ) × (List Bool → Bool) → (s → ℝ) × (s → Bool) :=
    Prod.map (Finset.restrict s) (Finset.restrict s)
  let es := MeasurableEquiv.arrowProdEquivProdArrow ℝ Bool s
  have hpre : e.symm ⁻¹' Set.pi (s : Set (List Bool)) t =
      r ⁻¹' (es.symm ⁻¹' Set.univ.pi fun i : s => t i) := by
    ext p
    simp [e, es, r, MeasurableEquiv.arrowProdEquivProdArrow, Finset.restrict]
  rw [hpre]
  have hrm : Measurable r := by
    exact (Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s)
  have hA : MeasurableSet (Set.univ.pi fun i : s => t i) :=
    MeasurableSet.univ_pi fun i => ht i.1
  have hmeasA : MeasurableSet (es.symm ⁻¹' Set.univ.pi fun i : s => t i) :=
    es.symm.measurable hA
  rw [← Measure.map_apply hrm hmeasA]
  have hmapr : ((Measure.infinitePi fun _ : List Bool => expMeasure 2).prod
      (Measure.infinitePi fun _ : List Bool => fairCoin)).map r =
      (Measure.pi fun _ : s => expMeasure 2).prod (Measure.pi fun _ : s => fairCoin) := by
    change Measure.map (Prod.map (Finset.restrict s) (Finset.restrict s))
      ((Measure.infinitePi fun _ : List Bool => expMeasure 2).prod
        (Measure.infinitePi fun _ : List Bool => fairCoin)) = _
    rw [← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s)]
    rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  rw [hmapr]
  rw [← Measure.map_apply es.symm.measurable hA]
  rw [← map_prodArrow_pi_prod (expMeasure 2) fairCoin]
  rw [Measure.map_map es.symm.measurable es.measurable]
  have hcomp : (es.symm ∘ es) = id := funext fun x => es.symm_apply_apply x
  rw [hcomp, Measure.map_id]
  rw [Measure.pi_pi]
  exact Finset.prod_coe_sort (s := s) (f := fun i : List Bool => ((expMeasure 2).prod fairCoin) (t i))

private lemma measurable_treeLife_coord (u : List Bool) :
    Measurable fun T : Tree => treeLife T u :=
  measurable_fst.comp (measurable_pi_apply u)

private lemma measurable_treeSplit_coord (u : List Bool) :
    Measurable fun T : Tree => treeSplit T u :=
  measurable_snd.comp (measurable_pi_apply u)

private lemma treeLaw_map_treeLife (u : List Bool) :
    treeLaw.map (fun T : Tree => treeLife T u) = expMeasure 2 := by
  calc treeLaw.map (fun T : Tree => treeLife T u)
      = treeLaw.map (Prod.fst ∘ fun T : Tree => T u) := rfl
    _ = (treeLaw.map (fun T : Tree => T u)).map Prod.fst := by
        rw [Measure.map_map measurable_fst (measurable_pi_apply u)]
    _ = pairLaw.map Prod.fst := by rw [treeLaw, Measure.infinitePi_map_eval]
    _ = expMeasure 2 := by rw [pairLaw, Measure.map_fst_prod, measure_univ, one_smul]

private lemma treeLaw_map_treeSplit (u : List Bool) :
    treeLaw.map (fun T : Tree => treeSplit T u) = fairCoin := by
  calc treeLaw.map (fun T : Tree => treeSplit T u)
      = treeLaw.map (Prod.snd ∘ fun T : Tree => T u) := rfl
    _ = (treeLaw.map (fun T : Tree => T u)).map Prod.snd := by
        rw [Measure.map_map measurable_snd (measurable_pi_apply u)]
    _ = pairLaw.map Prod.snd := by rw [treeLaw, Measure.infinitePi_map_eval]
    _ = fairCoin := by rw [pairLaw, Measure.map_snd_prod, measure_univ, one_smul]

private lemma treeLaw_map_lifeFamily :
    treeLaw.map (fun T : Tree => fun u => treeLife T u) =
      Measure.infinitePi (fun _ : List Bool => expMeasure 2) := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : List Bool => pairLaw)
    (f := fun _ (p : ℝ × Bool) => p.1) (fun _ => measurable_fst)
  have hfst : pairLaw.map Prod.fst = expMeasure 2 := by
    rw [pairLaw, Measure.map_fst_prod, measure_univ, one_smul]
  simpa [treeLaw, treeLife, hfst] using h

private lemma treeLaw_map_splitFamily :
    treeLaw.map (fun T : Tree => fun u => treeSplit T u) =
      Measure.infinitePi (fun _ : List Bool => fairCoin) := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : List Bool => pairLaw)
    (f := fun _ (p : ℝ × Bool) => p.2) (fun _ => measurable_snd)
  have hsnd : pairLaw.map Prod.snd = fairCoin := by
    rw [pairLaw, Measure.map_snd_prod, measure_univ, one_smul]
  simpa [treeLaw, treeSplit, hsnd] using h

private lemma iIndepFun_treeLife_treeLaw :
    iIndepFun (fun (u : List Bool) (T : Tree) => treeLife T u) treeLaw := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun u T => treeLife T u)
    (fun u => measurable_treeLife_coord u)]
  rw [treeLaw_map_lifeFamily]
  simp_rw [treeLaw_map_treeLife]

private lemma iIndepFun_treeSplit_treeLaw :
    iIndepFun (fun (u : List Bool) (T : Tree) => treeSplit T u) treeLaw := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun u T => treeSplit T u)
    (fun u => measurable_treeSplit_coord u)]
  rw [treeLaw_map_splitFamily]
  simp_rw [treeLaw_map_treeSplit]

private lemma indepFun_treeLife_treeSplit :
    IndepFun (fun (T : Tree) => fun u => treeLife T u)
      (fun (T : Tree) => fun u => treeSplit T u) treeLaw := by
  have hm1 : Measurable fun (T : Tree) => fun u : List Bool => treeLife T u :=
    measurable_pi_iff.2 fun u => measurable_treeLife_coord u
  have hm2 : Measurable fun (T : Tree) => fun u : List Bool => treeSplit T u :=
    measurable_pi_iff.2 fun u => measurable_treeSplit_coord u
  rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable]
  have heq : (fun T : Tree => ((fun u => treeLife T u), (fun u => treeSplit T u))) =
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ Bool (List Bool)) := by
    funext T; simp [MeasurableEquiv.arrowProdEquivProdArrow, treeLife, treeSplit]
  rw [heq, treeLaw_map_split]
  have h1 : treeLaw.map (fun T : Tree => fun u => treeLife T u) =
      Measure.infinitePi (fun _ : List Bool => expMeasure 2) :=
    treeLaw_map_lifeFamily
  have h2 : treeLaw.map (fun T : Tree => fun u => treeSplit T u) =
      Measure.infinitePi (fun _ : List Bool => fairCoin) :=
    treeLaw_map_splitFamily
  rw [h1, h2]

private lemma treeLaw_measure_split (u : List Bool) :
    treeLaw {T : Tree | treeSplit T u = true} = 1 / 2 := by
  have hpre : {T : Tree | treeSplit T u = true} = (fun T : Tree => treeSplit T u) ⁻¹' {true} := rfl
  rw [hpre, ← Measure.map_apply (measurable_treeSplit_coord u) (measurableSet_singleton true),
    treeLaw_map_treeSplit]
  simp [fairCoin]

private lemma isCriticalSplitting_treeLaw :
    IsCriticalSplitting (fun (u : List Bool) (T : Tree) => treeLife T u)
      (fun (u : List Bool) (T : Tree) => treeSplit T u) treeLaw where
  measurable_life := measurable_treeLife_coord
  measurable_split := measurable_treeSplit_coord
  hasLaw_life u := by
    refine ⟨(measurable_treeLife_coord u).aemeasurable, ?_⟩
    exact treeLaw_map_treeLife u
  measure_split := treeLaw_measure_split
  iIndepFun_life := iIndepFun_treeLife_treeLaw
  iIndepFun_split := iIndepFun_treeSplit_treeLaw
  indepFun := indepFun_treeLife_treeSplit

private lemma isCriticalSplitting_comp_measurePreserving
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    (h : IsCriticalSplitting L D P) {f : Ω' → Ω} (hf : MeasurePreserving f P' P) :
    IsCriticalSplitting (fun u ω => L u (f ω)) (fun u ω => D u (f ω)) P' where
  measurable_life u := (h.measurable_life u).comp hf.measurable
  measurable_split u := (h.measurable_split u).comp hf.measurable
  hasLaw_life u := (h.hasLaw_life u).comp hf.hasLaw
  measure_split u := by
    have hpre : {ω | D u (f ω) = true} = f ⁻¹' (D u ⁻¹' {true}) := rfl
    rw [hpre, hf.measure_preimage (h.measurable_split u (measurableSet_singleton true)).nullMeasurableSet]
    exact h.measure_split u
  iIndepFun_life := Kallenberg.Internal.InfinitelyDivisible.iIndepFun.comp_measurePreserving hf
    (fun u => h.measurable_life u) h.iIndepFun_life
  iIndepFun_split := Kallenberg.Internal.InfinitelyDivisible.iIndepFun.comp_measurePreserving hf
    (fun u => h.measurable_split u) h.iIndepFun_split
  indepFun := by
    have : IsProbabilityMeasure P := (h.hasLaw_life []).isProbabilityMeasure
    have : IsProbabilityMeasure P' := hf.hasLaw.isProbabilityMeasure
    have h' := MotionInputs.indepFun_comp_measurePreserving hf
      (X := fun ω u => L u ω) (Y := fun ω u => D u ω)
      (measurable_pi_iff.2 h.measurable_life) (measurable_pi_iff.2 h.measurable_split) h.indepFun
    simpa [Function.comp_def] using h'

private lemma isBrownianBranching_comp_measurePreserving {d : ℕ}
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsBrownianBranching L D W P) {f : Ω' → Ω} (hf : MeasurePreserving f P' P) :
    IsBrownianBranching (fun u ω => L u (f ω)) (fun u ω => D u (f ω))
      (fun u r ω => W u r (f ω)) P' where
  isCriticalSplitting := isCriticalSplitting_comp_measurePreserving h.isCriticalSplitting hf
  isBrownianMotionFamily := by
    have hW := h.isBrownianMotionFamily
    have : IsProbabilityMeasure P := (h.isCriticalSplitting.hasLaw_life []).isProbabilityMeasure
    have : IsProbabilityMeasure P' := hf.hasLaw.isProbabilityMeasure
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u r
      exact (hW.measurable u r).comp hf.measurable
    · intro u ω
      exact hW.continuous u (f ω)
    · intro u
      exact Kallenberg.Internal.BrownianCalculus.isBrownianVec_comp_measurePreserving hf
        (W := fun r z => W u r z) (fun r => hW.measurable u r) (hW.isBrownianVec u)
    · have h' := Kallenberg.Internal.InfinitelyDivisible.iIndepFun.comp_measurePreserving hf
        (fun u => measurable_pi_iff.2 (hW.measurable u)) hW.iIndepFun
      simpa [Function.comp_def] using h'
  indepFun := by
    have : IsProbabilityMeasure P := (h.isCriticalSplitting.hasLaw_life []).isProbabilityMeasure
    have : IsProbabilityMeasure P' := hf.hasLaw.isProbabilityMeasure
    have h' := MotionInputs.indepFun_comp_measurePreserving hf
      (X := fun ω => ((fun u => L u ω), (fun u => D u ω)))
      (Y := fun ω u r => W u r ω)
      ((measurable_pi_iff.2 h.isCriticalSplitting.measurable_life).prodMk
        (measurable_pi_iff.2 h.isCriticalSplitting.measurable_split))
      (measurable_pi_iff.2 fun u => measurable_pi_iff.2 fun r => h.isBrownianMotionFamily.measurable u r)
      h.indepFun
    simpa [Function.comp_def] using h'

private lemma isBrownianBranching_H (d : ℕ) :
    IsBrownianBranching (fun (u : List Bool) (z : Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) =>
        treeLife z.1 u)
      (fun (u : List Bool) (z : Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) =>
        treeSplit z.1 u)
      (fun (u : List Bool) (r : ℝ≥0) (z : Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) =>
        (z.2 u) r)
      (BrownianCuts.H d) where
  isCriticalSplitting := by
    have hfst : MeasurePreserving (fun z : Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) => z.1)
        (BrownianCuts.H d) treeLaw := by
      change MeasurePreserving Prod.fst
        (treeLaw.prod (Measure.infinitePi fun _ : List Bool => MotionInputs.β d)) treeLaw
      exact measurePreserving_fst
    exact isCriticalSplitting_comp_measurePreserving isCriticalSplitting_treeLaw hfst
  isBrownianMotionFamily := by
    have hfamsnd : MeasurePreserving
        (fun z : Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) => z.2)
        (BrownianCuts.H d) (Measure.infinitePi fun _ : List Bool => MotionInputs.β d) := by
      change MeasurePreserving Prod.snd
        (treeLaw.prod (Measure.infinitePi fun _ : List Bool => MotionInputs.β d)) _
      exact measurePreserving_snd
    exact MotionInputs.isBrownianMotionFamily_of_measurePreserving hfamsnd
  indepFun := by
    let φ : Tree → (List Bool → ℝ) × (List Bool → Bool) :=
      fun T => (fun u => treeLife T u, fun u => treeSplit T u)
    let ψ : (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) →
        List Bool → ℝ≥0 → EuclideanSpace ℝ (Fin d) :=
      fun w u r => (w u) r
    have hprod : IndepFun
        (fun z : Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) => z.1)
        (fun z : Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) => z.2)
        (BrownianCuts.H d) := by
      have h := indepFun_prod (μ := treeLaw)
        (ν := Measure.infinitePi fun _ : List Bool => MotionInputs.β d)
        (X := id) (Y := id) measurable_id measurable_id
      simpa [BrownianCuts.H, Function.comp_def] using h
    have hφ : Measurable φ := by
      refine (measurable_pi_iff.2 fun u => measurable_treeLife_coord u).prodMk
        (measurable_pi_iff.2 fun u => measurable_treeSplit_coord u)
    have hψ : Measurable ψ := by
      refine measurable_pi_iff.2 fun u => measurable_pi_iff.2 fun r => ?_
      exact (ContinuousMap.measurable_eval r).comp (measurable_pi_apply u)
    simpa [φ, ψ, Function.comp_def] using hprod.comp hφ hψ

section

variable {ι : Type*} {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma measurable_rootConfiguration_iff {α : Type*} [MeasurableSpace α]
    (f : RootConfiguration ι d → α) :
    Measurable f ↔ ∀ s : Finset ι, Measurable (fun x : s → E => f ⟨s, x⟩) := by
  rw [measurable_iff_comap_le, Sigma.instMeasurableSpace, le_iInf_iff]
  constructor
  · intro h s
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap (f ∘ Sigma.mk s) inferInstance ≤
      (inferInstance : MeasurableSpace (s → E))
    rw [← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_le_iff_le_map).mpr (h s)
  · intro h s
    have h' : MeasurableSpace.comap (f ∘ Sigma.mk s) inferInstance ≤
        (inferInstance : MeasurableSpace (s → E)) := measurable_iff_comap_le.mp (h s)
    rw [← MeasurableSpace.comap_comp] at h'
    exact (MeasurableSpace.comap_le_iff_le_map).mp h'

open Classical in
private noncomputable def rootAt (i : ι) (c : RootConfiguration ι d) : E :=
  if hi : i ∈ c.1 then c.2 ⟨i, hi⟩ else 0

private lemma measurable_rootAt (i : ι) : Measurable (rootAt (d := d) i) := by
  rw [measurable_rootConfiguration_iff]
  intro s
  by_cases hi : i ∈ s
  · have hfun : (fun x : s → E => rootAt (d := d) i ⟨s, x⟩) = fun x => x ⟨i, hi⟩ := by
      funext x; simp [rootAt, hi]
    rw [hfun]
    exact measurable_pi_apply (X := fun _ : s => E) (⟨i, hi⟩ : s)
  · have hfun : (fun x : s → E => rootAt (d := d) i ⟨s, x⟩) = fun _ => (0 : E) := by
      funext x; simp [rootAt, hi]
    rw [hfun]
    exact measurable_const

open Classical in
private noncomputable def rootMemIndicator (i : ι) (c : RootConfiguration ι d) : ℝ :=
  if i ∈ c.1 then 1 else 0

private lemma measurable_rootMemIndicator (i : ι) :
    Measurable (rootMemIndicator (d := d) i) := by
  rw [measurable_rootConfiguration_iff]
  intro s
  by_cases hi : i ∈ s
  · have hfun : (fun x : s → E => rootMemIndicator (d := d) i ⟨s, x⟩) = fun _ => (1 : ℝ) := by
      funext x; simp [rootMemIndicator, hi]
    rw [hfun]
    exact measurable_const
  · have hfun : (fun x : s → E => rootMemIndicator (d := d) i ⟨s, x⟩) = fun _ => (0 : ℝ) := by
      funext x; simp [rootMemIndicator, hi]
    rw [hfun]
    exact measurable_const

private lemma measurableSet_rootConfiguration_mem (i : ι) :
    MeasurableSet {c : RootConfiguration ι d | i ∈ c.1} := by
  have hpre : {c : RootConfiguration ι d | i ∈ c.1} =
      (rootMemIndicator (d := d) i) ⁻¹' {1} := by
    ext c
    simp [rootMemIndicator]
  rw [hpre]
  exact (measurableSet_singleton (1 : ℝ)).preimage (measurable_rootMemIndicator i)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {X₀ : Ω → RootConfiguration ι d}
  {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
  {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

private lemma measurable_label_branchingTree (hF : IsBrownianForest X₀ L D W P) (i : ι) (t : ℝ≥0) :
    Measurable fun ω => branchingTree (rootAt i (X₀ ω)) (L i) (D i) (W i) t ω := by
  let T : Ω → Tree := fun ω u => (L i u ω, D i u ω)
  let Pth : Ω → (List Bool → C(ℝ≥0, E)) := fun ω u =>
    ⟨fun r => W i u r ω, (hF.isBrownianBranching i).isBrownianMotionFamily.continuous u ω⟩
  have hT : Measurable T := measurable_pi_iff.2 fun u =>
    ((hF.isBrownianBranching i).isCriticalSplitting.measurable_life u).prodMk
      ((hF.isBrownianBranching i).isCriticalSplitting.measurable_split u)
  have hPth : Measurable Pth := measurable_pi_iff.2 fun u =>
    ContinuousMap.measurable_iff_eval.2 fun r =>
      (hF.isBrownianBranching i).isBrownianMotionFamily.measurable u r
  have hroot : Measurable fun ω => rootAt i (X₀ ω) := (measurable_rootAt i).comp hF.measurable_roots
  have hpair : Measurable fun ω : Ω => (rootAt i (X₀ ω), t, (T ω, Pth ω)) :=
    hroot.prodMk (measurable_const.prodMk (hT.prodMk hPth))
  have h := (LabelPositions.measurable_branchingTree (d := d)).comp hpair
  convert h using 1
  funext ω
  rfl

private lemma measurable_label_ancestralTree (hF : IsBrownianForest X₀ L D W P) (i : ι) (t s : ℝ≥0) :
    Measurable fun ω => ancestralTree (rootAt i (X₀ ω)) (L i) (D i) (W i) t s ω := by
  let T : Ω → Tree := fun ω u => (L i u ω, D i u ω)
  let Pth : Ω → (List Bool → C(ℝ≥0, E)) := fun ω u =>
    ⟨fun r => W i u r ω, (hF.isBrownianBranching i).isBrownianMotionFamily.continuous u ω⟩
  have hT : Measurable T := measurable_pi_iff.2 fun u =>
    ((hF.isBrownianBranching i).isCriticalSplitting.measurable_life u).prodMk
      ((hF.isBrownianBranching i).isCriticalSplitting.measurable_split u)
  have hPth : Measurable Pth := measurable_pi_iff.2 fun u =>
    ContinuousMap.measurable_iff_eval.2 fun r =>
      (hF.isBrownianBranching i).isBrownianMotionFamily.measurable u r
  have hroot : Measurable fun ω => rootAt i (X₀ ω) := (measurable_rootAt i).comp hF.measurable_roots
  have hpair : Measurable fun ω : Ω => (rootAt i (X₀ ω), t, s, (T ω, Pth ω)) :=
    hroot.prodMk (measurable_const.prodMk (measurable_const.prodMk (hT.prodMk hPth)))
  have h := (LabelPositions.measurable_ancestralTree (d := d)).comp hpair
  convert h using 1
  funext ω
  rfl

private lemma measurable_finset_sum_measure [Countable ι]
    {Ω : Type*} {m : MeasurableSpace Ω}
    {X₀ : Ω → RootConfiguration ι d} (hX₀ : Measurable X₀)
    {μ : ι → Ω → Measure E} (hμ : ∀ i, Measurable (μ i)) :
    Measurable fun ω => ∑ i : (X₀ ω).1, μ i ω := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hmem : ∀ i : ι, MeasurableSet {ω : Ω | i ∈ (X₀ ω).1} := fun i =>
    (measurableSet_rootConfiguration_mem i).preimage hX₀
  have heq : ∀ ω, (∑ i : (X₀ ω).1, μ i ω) B =
      ∑' i : ι, if hi : i ∈ (X₀ ω).1 then (μ i ω) B else 0 := by
    intro ω
    rw [Measure.finsetSum_apply]
    let f : ι → ℝ≥0∞ := fun i => (μ i ω) B
    have h : ∑ i : (X₀ ω).1, (μ (i : ι) ω) B = ∑' i : (X₀ ω).1, (μ (i : ι) ω) B :=
      (tsum_fintype (L := SummationFilter.unconditional _) _).symm
    calc ∑ i : (X₀ ω).1, (μ (i : ι) ω) B
        = ∑' i : (X₀ ω).1, (μ (i : ι) ω) B := h
      _ = ∑ i ∈ (X₀ ω).1, f i := Finset.tsum_subtype (X₀ ω).1 f
      _ = ∑' i : ι, ((X₀ ω).1 : Set ι).indicator f i := sum_eq_tsum_indicator f (X₀ ω).1
      _ = ∑' i : ι, if hi : i ∈ (X₀ ω).1 then f i else 0 := by
          congr 1 with i
          by_cases hi : i ∈ (X₀ ω).1 <;> simp [Set.indicator, hi]
  simp_rw [heq]
  exact Measurable.tsum fun i =>
    Measurable.ite (hmem i) ((Measure.measurable_coe hB).comp (hμ i)) measurable_const

/-- The branching forest is measurable as a map to the space of measures. -/
theorem PopulationChecks.measurable_branchingForest [Countable ι]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X₀ : Ω → RootConfiguration ι d}
    {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (t : ℝ≥0) :
    Measurable fun ω => branchingForest X₀ L D W t ω := by
  let μ : ι → Ω → Measure E := fun i ω =>
    branchingTree (rootAt i (X₀ ω)) (L i) (D i) (W i) t ω
  have hμ : ∀ i, Measurable (μ i) := fun i => measurable_label_branchingTree hF i t
  have hmeas_sum : Measurable fun ω => ∑ i : (X₀ ω).1, μ i ω :=
    measurable_finset_sum_measure hF.measurable_roots hμ
  convert hmeas_sum using 1
  funext ω
  rw [branchingForest]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [μ, rootAt]

/-- The ancestral forest is measurable as a map to the space of measures. -/
theorem PopulationChecks.measurable_ancestralForest [Countable ι]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X₀ : Ω → RootConfiguration ι d}
    {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (t s : ℝ≥0) :
    Measurable fun ω => ancestralForest X₀ L D W t s ω := by
  let μ : ι → Ω → Measure E := fun i ω =>
    ancestralTree (rootAt i (X₀ ω)) (L i) (D i) (W i) t s ω
  have hμ : ∀ i, Measurable (μ i) := fun i => measurable_label_ancestralTree hF i t s
  have hmeas_sum : Measurable fun ω => ∑ i : (X₀ ω).1, μ i ω :=
    measurable_finset_sum_measure hF.measurable_roots hμ
  convert hmeas_sum using 1
  funext ω
  rw [ancestralForest]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [μ, rootAt]

private lemma ae_aliveAt_finite_of_isBrownianBranching
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hT : IsBrownianBranching L D W P) (τ : ℝ≥0) :
    ∀ᵐ ω ∂P, (aliveAt (fun u => L u ω) (fun u => D u ω) τ).Finite := by
  have hP : IsProbabilityMeasure P := (hT.isCriticalSplitting.hasLaw_life []).isProbabilityMeasure
  let T : Ω → Tree := fun ω u => (L u ω, D u ω)
  have hlaw : HasLaw T treeLaw P := hasLaw_tree (h := hT.isCriticalSplitting)
  have hae := ae_of_ae_map hlaw.aemeasurable
    (p := fun T : Tree => ∀ τ : ℝ≥0, (aliveAt (treeLife T) (treeSplit T) τ).Finite)
    (by
      rw [hlaw.map_eq]
      filter_upwards [ae_finite_born] with T hT
      intro τ
      exact aliveAt_finite hT τ)
  filter_upwards [hae] with ω hω
  have hω' := hω τ
  change (aliveAt (fun u => L u ω) (fun u => D u ω) τ).Finite at hω'
  exact hω'

private lemma ae_treeLife_pos_of_isBrownianBranching
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hT : IsBrownianBranching L D W P) :
    ∀ᵐ ω ∂P, ∀ u, 0 < L u ω := by
  have hP : IsProbabilityMeasure P := (hT.isCriticalSplitting.hasLaw_life []).isProbabilityMeasure
  let T : Ω → Tree := fun ω u => (L u ω, D u ω)
  have hlaw : HasLaw T treeLaw P := hasLaw_tree (h := hT.isCriticalSplitting)
  have hae := ae_of_ae_map hlaw.aemeasurable
    (p := fun T : Tree => ∀ u, 0 < treeLife T u)
    (by rw [hlaw.map_eq]; exact ae_treeLife_pos)
  filter_upwards [hae] with ω hω
  simpa [T, treeLife] using hω

private lemma isBoundedlyFinite_sum_subtype {S : Type*} [MeasurableSpace S] [Bornology S]
    {κ : Type*} (s : Finset κ) (μ : κ → Measure S)
    (h : ∀ i ∈ s, (μ i).IsBoundedlyFinite) :
    (∑ i : s, μ i).IsBoundedlyFinite := by
  refine ⟨fun B hB => ?_⟩
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr fun i _ => (h i i.2).measure_lt_top_of_isBounded hB

private lemma isPointMeasure_sum_subtype {S : Type*} [MeasurableSpace S] [Bornology S]
    {κ : Type*} (s : Finset κ) (μ : κ → Measure S)
    (h : ∀ i ∈ s, (μ i).IsPointMeasure) :
    (∑ i : s, μ i).IsPointMeasure := by
  classical
  intro B hB hBd
  rw [Measure.finsetSum_apply]
  let n : s → ℕ := fun i => Classical.choose (h i.1 i.2 B hB hBd)
  have hn : ∀ i : s, μ i B = n i := fun i => Classical.choose_spec (h i.1 i.2 B hB hBd)
  refine ⟨∑ i : s, n i, ?_⟩
  calc ∑ i : s, μ i B = ∑ i : s, (n i : ℝ≥0∞) :=
        Finset.sum_congr rfl fun i _ => hn i
    _ = ((∑ i : s, n i : ℕ) : ℝ≥0∞) := (Nat.cast_sum Finset.univ n).symm

end

/-- The coded tree input of a label in a Brownian forest: its splitting tree and its continuous
paths. -/
noncomputable def PopulationChecks.codedInput {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (i : ι) (ω : Ω) :
    Kallenberg.Internal.JumpProcess.Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
  (fun u => (L i u ω, D i u ω), MotionInputs.pack (hF.isBrownianBranching i).isBrownianMotionFamily ω)

/-- The coded tree input of each label is measurable. -/
theorem PopulationChecks.measurable_codedInput {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (i : ι) : Measurable (PopulationChecks.codedInput hF i) :=
  (BrownianCuts.law (hF.isBrownianBranching i)).1

/-- The coded tree input of each label has law `BrownianCuts.H d`. -/
theorem PopulationChecks.hasLaw_codedInput {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (i : ι) :
    HasLaw (PopulationChecks.codedInput hF i) (BrownianCuts.H d) P := by
  have h := BrownianCuts.law (hF.isBrownianBranching i)
  exact ⟨h.1.aemeasurable, h.2⟩

private noncomputable def rawInput {Ω ι : Type*} {d : ℕ}
    {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (i : ι) (ω : Ω) :
    ((List Bool → ℝ) × (List Bool → Bool)) × (List Bool → ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
  (((fun u => L i u ω), fun u => D i u ω), fun u (t : ℝ≥0) => W i u t ω)

private lemma comap_tree_life_split {Ω ι : Type*}
    {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    (i : ι) :
    MeasurableSpace.comap (fun ω u => (L i u ω, D i u ω))
      (inferInstance : MeasurableSpace (List Bool → ℝ × Bool)) =
    MeasurableSpace.comap (fun ω u => L i u ω)
      (inferInstance : MeasurableSpace (List Bool → ℝ)) ⊔
    MeasurableSpace.comap (fun ω u => D i u ω)
      (inferInstance : MeasurableSpace (List Bool → Bool)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ Bool (List Bool)
  have hcomp : (fun ω => ((fun u => L i u ω), (fun u => D i u ω))) =
      e ∘ (fun ω u => (L i u ω, D i u ω)) := rfl
  have h1 : MeasurableSpace.comap (fun ω u => (L i u ω, D i u ω))
        (inferInstance : MeasurableSpace (List Bool → ℝ × Bool)) =
      MeasurableSpace.comap (fun ω => ((fun u => L i u ω), (fun u => D i u ω)))
        (inferInstance : MeasurableSpace ((List Bool → ℝ) × (List Bool → Bool))) := by
    rw [hcomp, ← MeasurableSpace.comap_comp]
    rw [e.measurableEmbedding.comap_eq]
  rw [h1]
  change MeasurableSpace.comap (fun ω => ((fun u => L i u ω), (fun u => D i u ω)))
      ((inferInstance : MeasurableSpace (List Bool → ℝ)).prod
        (inferInstance : MeasurableSpace (List Bool → Bool))) = _
  rw [MeasurableSpace.comap_prodMk]

private lemma comap_codedInput_eq_rawInput {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (i : ι) :
    MeasurableSpace.comap (PopulationChecks.codedInput hF i)
      (inferInstance : MeasurableSpace (Kallenberg.Internal.JumpProcess.Tree ×
        (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))))) =
    MeasurableSpace.comap (rawInput (L := L) (D := D) (W := W) i)
      (inferInstance : MeasurableSpace (((List Bool → ℝ) × (List Bool → Bool)) ×
        (List Bool → ℝ≥0 → EuclideanSpace ℝ (Fin d)))) := by
  have hTree := comap_tree_life_split (L := L) (D := D) i
  have hW := MotionInputs.field (hF.isBrownianBranching i).isBrownianMotionFamily
  have hC : MeasurableSpace.comap (PopulationChecks.codedInput hF i)
      (inferInstance : MeasurableSpace (Kallenberg.Internal.JumpProcess.Tree ×
        (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))))) =
      MeasurableSpace.comap (fun ω u => L i u ω)
        (inferInstance : MeasurableSpace (List Bool → ℝ)) ⊔
      MeasurableSpace.comap (fun ω u => D i u ω)
        (inferInstance : MeasurableSpace (List Bool → Bool)) ⊔
      MeasurableSpace.comap (fun ω u (t : ℝ≥0) => W i u t ω)
        (inferInstance : MeasurableSpace (List Bool → ℝ≥0 → EuclideanSpace ℝ (Fin d))) := by
    change MeasurableSpace.comap
      (fun ω => ((fun u => (L i u ω, D i u ω)),
        MotionInputs.pack (hF.isBrownianBranching i).isBrownianMotionFamily ω))
      ((inferInstance : MeasurableSpace (Kallenberg.Internal.JumpProcess.Tree)).prod
        (inferInstance : MeasurableSpace (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))))) = _
    rw [MeasurableSpace.comap_prodMk, hTree, hW]
  have hR : MeasurableSpace.comap (rawInput (L := L) (D := D) (W := W) i)
      (inferInstance : MeasurableSpace (((List Bool → ℝ) × (List Bool → Bool)) ×
        (List Bool → ℝ≥0 → EuclideanSpace ℝ (Fin d)))) =
      MeasurableSpace.comap (fun ω u => L i u ω)
        (inferInstance : MeasurableSpace (List Bool → ℝ)) ⊔
      MeasurableSpace.comap (fun ω u => D i u ω)
        (inferInstance : MeasurableSpace (List Bool → Bool)) ⊔
      MeasurableSpace.comap (fun ω u (t : ℝ≥0) => W i u t ω)
        (inferInstance : MeasurableSpace (List Bool → ℝ≥0 → EuclideanSpace ℝ (Fin d))) := by
    change MeasurableSpace.comap
      (fun ω => (((fun u => L i u ω), (fun u => D i u ω)), fun u (t : ℝ≥0) => W i u t ω))
      (((inferInstance : MeasurableSpace ((List Bool → ℝ) × (List Bool → Bool))).prod
        (inferInstance : MeasurableSpace (List Bool → ℝ≥0 → EuclideanSpace ℝ (Fin d))))) = _
    rw [MeasurableSpace.comap_prodMk]
    change MeasurableSpace.comap (fun ω => ((fun u => L i u ω), (fun u => D i u ω)))
        ((inferInstance : MeasurableSpace (List Bool → ℝ)).prod
          (inferInstance : MeasurableSpace (List Bool → Bool))) ⊔ _ = _
    rw [MeasurableSpace.comap_prodMk]
  rw [hC, hR]

/-- The coded tree inputs of the labels are jointly independent. -/
theorem PopulationChecks.iIndepFun_codedInputs {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) :
    iIndepFun (fun i ω => PopulationChecks.codedInput hF i ω) P := by
  refine MotionInputs.iIndepFun_of_comap_eq (fun i => comap_codedInput_eq_rawInput hF i) ?_
  change iIndepFun (fun i ω => rawInput (L := L) (D := D) (W := W) i ω) P
  have hraw : (fun i ω => rawInput (L := L) (D := D) (W := W) i ω) =
      (fun i ω => (((fun u => L i u ω), fun u => D i u ω), fun u (t : ℝ≥0) => W i u t ω)) := rfl
  rw [hraw]
  exact hF.iIndepFun_trees

private lemma comap_family_codedInputs_eq_rawInputs {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) :
    MeasurableSpace.comap (fun ω i => PopulationChecks.codedInput hF i ω)
      (inferInstance : MeasurableSpace (ι → Kallenberg.Internal.JumpProcess.Tree ×
        (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))))) =
    MeasurableSpace.comap (fun ω i => rawInput (L := L) (D := D) (W := W) i ω)
      (inferInstance : MeasurableSpace (ι → ((List Bool → ℝ) × (List Bool → Bool)) ×
        (List Bool → ℝ≥0 → EuclideanSpace ℝ (Fin d)))) := by
  rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
  exact iSup_congr fun i => comap_codedInput_eq_rawInput hF i

/-- The initial population is independent of the coded tree inputs of all labels. -/
theorem PopulationChecks.indepFun_roots_codedInputs {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) :
    IndepFun X₀ (fun ω i => PopulationChecks.codedInput hF i ω) P := by
  have hcomap := comap_family_codedInputs_eq_rawInputs hF
  have h := hF.indepFun_roots
  unfold ProbabilityTheory.IndepFun at h ⊢
  unfold Kernel.IndepFun at h ⊢
  rw [hcomap]
  exact h

/-- The coded branching tree is jointly measurable in the starting position and the coded tree
input, at a fixed time. -/
theorem PopulationChecks.measurable_branchingTree_joint (d : ℕ) (t : ℝ≥0) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) ×
        (Kallenberg.Internal.JumpProcess.Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) =>
      branchingTree p.1 (fun u (_ : Unit) => treeLife p.2.1 u) (fun u (_ : Unit) => treeSplit p.2.1 u)
        (fun u r (_ : Unit) => p.2.2 u r) t () := by
  let g : EuclideanSpace ℝ (Fin d) ×
      (Kallenberg.Internal.JumpProcess.Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) →
      EuclideanSpace ℝ (Fin d) × ℝ≥0 ×
      (Kallenberg.Internal.JumpProcess.Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) :=
    fun p => (p.1, t, p.2)
  have hg : Measurable g := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have h := (LabelPositions.measurable_branchingTree (d := d)).comp hg
  convert h using 1
  funext p
  simp [g, LabelPositions.X]

/-- The coded ancestral tree is jointly measurable in the starting position and the coded tree
input, at a fixed pair of times. -/
theorem PopulationChecks.measurable_ancestralTree_joint (d : ℕ) (t s : ℝ≥0) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) ×
        (Kallenberg.Internal.JumpProcess.Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) =>
      ancestralTree p.1 (fun u (_ : Unit) => treeLife p.2.1 u) (fun u (_ : Unit) => treeSplit p.2.1 u)
        (fun u r (_ : Unit) => p.2.2 u r) t s () := by
  let g : EuclideanSpace ℝ (Fin d) ×
      (Kallenberg.Internal.JumpProcess.Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) →
      EuclideanSpace ℝ (Fin d) × ℝ≥0 × ℝ≥0 ×
      (Kallenberg.Internal.JumpProcess.Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) :=
    fun p => (p.1, t, s, p.2)
  have hg : Measurable g :=
    measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd))
  have h := (LabelPositions.measurable_ancestralTree (d := d)).comp hg
  convert h using 1
  funext p
  simp [g, LabelPositions.A]

/-- Check of `IsBrownianForest`: for every law `ν` on the initial populations there are variables as
in `IsBrownianForest` such that the initial population has law `ν`. -/
theorem exists_isBrownianForest {ι : Type u} {d : ℕ}
    (ν : Measure (RootConfiguration ι d)) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X₀ : Ω → RootConfiguration ι d)
      (L : ι → List Bool → Ω → ℝ) (D : ι → List Bool → Ω → Bool)
      (W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ IsBrownianForest X₀ L D W P ∧ HasLaw X₀ ν P := by
  classical
  let F := Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
  let μF : Measure F := BrownianCuts.H d
  let μTree : Measure (ι → F) := Measure.infinitePi (fun _ : ι => μF)
  let Ω : Type u := RootConfiguration ι d × (ι → F)
  let P : Measure Ω := ν.prod μTree
  let X₀ : Ω → RootConfiguration ι d := fun ω => ω.1
  let L : ι → List Bool → Ω → ℝ := fun i u ω => treeLife (ω.2 i).1 u
  let D : ι → List Bool → Ω → Bool := fun i u ω => treeSplit (ω.2 i).1 u
  let W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun i u r ω => ((ω.2 i).2 u) r
  let code : F → ((List Bool → ℝ) × (List Bool → Bool)) × (List Bool → ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    fun z => ((fun u => treeLife z.1 u, fun u => treeSplit z.1 u), fun u r => (z.2 u) r)
  have hP : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (ν.prod μTree)
    infer_instance
  have hX₀meas : Measurable X₀ := measurable_fst
  have hX₀law : HasLaw X₀ ν P := by
    have hf : MeasurePreserving X₀ P ν := measurePreserving_fst
    exact hf.hasLaw
  have hcoordinate (i : ι) :
      MeasurePreserving (fun ω : Ω => ω.2 i) P μF := by
    have h1 : MeasurePreserving (fun ω : Ω => ω.2) P μTree := measurePreserving_snd
    have h2 : MeasurePreserving (Function.eval i) μTree μF :=
      measurePreserving_eval_infinitePi (fun _ : ι => μF) i
    exact h2.comp h1
  have hbranch (i : ι) :
      IsBrownianBranching (L i) (D i) (W i) P := by
    have h := isBrownianBranching_comp_measurePreserving (isBrownianBranching_H d) (hcoordinate i)
    simpa [L, D, W, F] using h
  have hcode : Measurable code := by
    have hL : Measurable fun (z : F) (u : List Bool) => treeLife z.1 u :=
      measurable_pi_iff.2 fun u => (measurable_treeLife_coord u).comp measurable_fst
    have hD : Measurable fun (z : F) (u : List Bool) => treeSplit z.1 u :=
      measurable_pi_iff.2 fun u => (measurable_treeSplit_coord u).comp measurable_fst
    have hW : Measurable fun (z : F) (u : List Bool) (r : ℝ≥0) => (z.2 u) r :=
      measurable_pi_iff.2 fun u => measurable_pi_iff.2 fun r =>
        (ContinuousMap.measurable_eval r).comp ((measurable_pi_apply u).comp measurable_snd)
    exact (hL.prodMk hD).prodMk hW
  have hiInd : iIndepFun (fun i (ω : Ω) => code (ω.2 i)) P := by
    have h1 : iIndepFun (fun i (z : ι → F) => z i) μTree :=
      iIndepFun_infinitePi (P := fun _ : ι => μF) (X := fun _ (z : F) => z)
        (fun _ => measurable_id)
    have h2 : iIndepFun (fun i (ω : Ω) => ω.2 i) P :=
      Kallenberg.Internal.InfinitelyDivisible.iIndepFun.comp_measurePreserving (measurePreserving_snd) (fun i => measurable_pi_apply i) h1
    exact h2.comp (g := fun (_ : ι) => code) (fun _ => hcode)
  have hrootInd : IndepFun X₀ (fun ω i => code (ω.2 i)) P := by
    have hprod : IndepFun (fun ω : Ω => ω.1) (fun ω : Ω => ω.2) P := by
      change IndepFun Prod.fst Prod.snd (ν.prod μTree)
      exact indepFun_prod (μ := ν) (ν := μTree) (X := id) (Y := id) measurable_id measurable_id
    let G : (ι → F) → (ι → ((List Bool → ℝ) × (List Bool → Bool)) × (List Bool → ℝ≥0 → EuclideanSpace ℝ (Fin d))) :=
      fun z i => code (z i)
    have hG : Measurable G := measurable_pi_iff.2 fun i => hcode.comp (measurable_pi_apply i)
    simpa [X₀, G, Function.comp_def] using hprod.comp measurable_id hG
  refine ⟨Ω, inferInstance, P, X₀, L, D, W, hP, ?_, hX₀law⟩
  refine
    { measurable_roots := hX₀meas
      isBrownianBranching := hbranch
      iIndepFun_trees := ?_
      indepFun_roots := ?_ }
  · simpa [L, D, W, code] using hiInd
  · simpa [L, D, W, code] using hrootInd

/-- Check of `IsBrownianForest`, `branchingForest` and `ancestralForest`: the case of one root. The
variables of a Brownian branching tree, with one label and a fixed position `x₀`, satisfy
`IsBrownianForest`, on the same probability space, and the two processes are those of the library.
-/
theorem isBrownianForest_of_isBrownianBranching {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hT : IsBrownianBranching L D W P) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsBrownianForest (fun _ ↦ (⟨Finset.univ, fun _ ↦ x₀⟩ : RootConfiguration Unit d)) (fun _ ↦ L) (fun _ ↦ D) (fun _ ↦ W) P ∧
      (∀ t, branchingForest (fun _ ↦ (⟨Finset.univ, fun _ ↦ x₀⟩ : RootConfiguration Unit d)) (fun _ ↦ L) (fun _ ↦ D) (fun _ ↦ W) t = branchingTree x₀ L D W t) ∧
      ∀ t s, ancestralForest (fun _ ↦ (⟨Finset.univ, fun _ ↦ x₀⟩ : RootConfiguration Unit d)) (fun _ ↦ L) (fun _ ↦ D) (fun _ ↦ W) t s = ancestralTree x₀ L D W t s := by
  have hP : IsProbabilityMeasure P := (hT.isCriticalSplitting.hasLaw_life []).isProbabilityMeasure
  have hind : IsBrownianForest (fun _ ↦ (⟨Finset.univ, fun _ ↦ x₀⟩ : RootConfiguration Unit d)) (fun _ ↦ L) (fun _ ↦ D) (fun _ ↦ W) P :=
    { measurable_roots := measurable_const
      isBrownianBranching := fun _ => hT
      iIndepFun_trees := iIndepFun.of_subsingleton
      indepFun_roots := by
        simpa [Function.comp_def] using indepFun_const_left (μ := P)
          (⟨Finset.univ, fun _ ↦ x₀⟩ : RootConfiguration Unit d)
          (fun ω (_ : Unit) ↦ (((fun u ↦ L u ω), fun u ↦ D u ω), fun u (t : ℝ≥0) ↦ W u t ω)) }
  refine ⟨hind, ?_, ?_⟩
  · intro t
    funext ω
    simp [branchingForest]
  · intro t s
    funext ω
    simp [ancestralForest]

/-- Check of `branchingForest` and `ancestralForest`: these are point processes; at time `0` the
forest is almost surely the initial population; and for `s = t` the ancestors are the population. -/
theorem isPointProcess_branchingForest {Ω ι : Type*} [Countable ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d}
    {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool} {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hF : IsBrownianForest X₀ L D W P) (s t : ℝ≥0) :
    IsPointProcess (branchingForest X₀ L D W t) P ∧ IsPointProcess (ancestralForest X₀ L D W t s) P ∧
      (∀ᵐ ω ∂P, branchingForest X₀ L D W 0 ω = ∑ i : (X₀ ω).1, Measure.dirac ((X₀ ω).2 i)) ∧
      ancestralForest X₀ L D W t t = branchingForest X₀ L D W t := by
  classical
  have hmeasB : Measurable (branchingForest X₀ L D W t) := PopulationChecks.measurable_branchingForest hF t
  have hmeasA : Measurable (ancestralForest X₀ L D W t s) := PopulationChecks.measurable_ancestralForest hF t s
  have hae_alive_t : ∀ᵐ ω ∂P, ∀ i, (aliveAt (fun u => L i u ω) (fun u => D i u ω) t).Finite :=
    ae_all_iff.2 fun i => ae_aliveAt_finite_of_isBrownianBranching (hF.isBrownianBranching i) t
  have hae_alive_s : ∀ᵐ ω ∂P, ∀ i, (aliveAt (fun u => L i u ω) (fun u => D i u ω) s).Finite :=
    ae_all_iff.2 fun i => ae_aliveAt_finite_of_isBrownianBranching (hF.isBrownianBranching i) s
  have hbfB : ∀ᵐ ω ∂P, (branchingForest X₀ L D W t ω).IsBoundedlyFinite := by
    filter_upwards [hae_alive_t] with ω hω
    let r : ι → EuclideanSpace ℝ (Fin d) := fun j => rootAt j (X₀ ω)
    have heq : branchingForest X₀ L D W t ω =
        ∑ i : (X₀ ω).1, branchingTree (r i) (L i) (D i) (W i) t ω := by
      change (∑ i : (X₀ ω).1, branchingTree ((X₀ ω).2 i) (L i) (D i) (W i) t ω) = _
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [r, rootAt]
    rw [heq]
    refine isBoundedlyFinite_sum_subtype (X₀ ω).1
      (fun i : ι => branchingTree (r i) (L i) (D i) (W i) t ω) ?_
    intro i hi
    exact (branchingTree_props_of_finite (x := r i) (L := L i) (D := D i) (W := W i) (ω := ω) (τ := t) (hω i)).1
  have hptB : ∀ᵐ ω ∂P, (branchingForest X₀ L D W t ω).IsPointMeasure := by
    filter_upwards [hae_alive_t] with ω hω
    let r : ι → EuclideanSpace ℝ (Fin d) := fun j => rootAt j (X₀ ω)
    have heq : branchingForest X₀ L D W t ω =
        ∑ i : (X₀ ω).1, branchingTree (r i) (L i) (D i) (W i) t ω := by
      change (∑ i : (X₀ ω).1, branchingTree ((X₀ ω).2 i) (L i) (D i) (W i) t ω) = _
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [r, rootAt]
    rw [heq]
    refine isPointMeasure_sum_subtype (X₀ ω).1
      (fun i : ι => branchingTree (r i) (L i) (D i) (W i) t ω) ?_
    intro i hi
    exact (branchingTree_props_of_finite (x := r i) (L := L i) (D := D i) (W := W i) (ω := ω) (τ := t) (hω i)).2.1
  have hbfA : ∀ᵐ ω ∂P, (ancestralForest X₀ L D W t s ω).IsBoundedlyFinite := by
    filter_upwards [hae_alive_s] with ω hω
    let r : ι → EuclideanSpace ℝ (Fin d) := fun j => rootAt j (X₀ ω)
    have heq : ancestralForest X₀ L D W t s ω =
        ∑ i : (X₀ ω).1, ancestralTree (r i) (L i) (D i) (W i) t s ω := by
      change (∑ i : (X₀ ω).1, ancestralTree ((X₀ ω).2 i) (L i) (D i) (W i) t s ω) = _
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [r, rootAt]
    rw [heq]
    refine isBoundedlyFinite_sum_subtype (X₀ ω).1
      (fun i : ι => ancestralTree (r i) (L i) (D i) (W i) t s ω) ?_
    intro i hi
    exact (ancestralTree_props_of_finite (x := r i) (L := L i) (D := D i) (W := W i) (ω := ω) (τ := t) (s := s) (hω i)).1
  have hptA : ∀ᵐ ω ∂P, (ancestralForest X₀ L D W t s ω).IsPointMeasure := by
    filter_upwards [hae_alive_s] with ω hω
    let r : ι → EuclideanSpace ℝ (Fin d) := fun j => rootAt j (X₀ ω)
    have heq : ancestralForest X₀ L D W t s ω =
        ∑ i : (X₀ ω).1, ancestralTree (r i) (L i) (D i) (W i) t s ω := by
      change (∑ i : (X₀ ω).1, ancestralTree ((X₀ ω).2 i) (L i) (D i) (W i) t s ω) = _
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [r, rootAt]
    rw [heq]
    refine isPointMeasure_sum_subtype (X₀ ω).1
      (fun i : ι => ancestralTree (r i) (L i) (D i) (W i) t s ω) ?_
    intro i hi
    exact (ancestralTree_props_of_finite (x := r i) (L := L i) (D := D i) (W := W i) (ω := ω) (τ := t) (s := s) (hω i)).2.1
  have hae_zero_i : ∀ i, ∀ᵐ ω ∂P, branchingTree (rootAt i (X₀ ω)) (L i) (D i) (W i) 0 ω = Measure.dirac (rootAt i (X₀ ω)) := by
    intro i
    have hB := hF.isBrownianBranching i
    have hpos := ae_treeLife_pos_of_isBrownianBranching hB
    have hW0 := Kallenberg.Internal.BrownianCalculus.eval_zero_ae_eq_zero_of_isBrownianVec
      (P := P) (B := W i []) (hB.isBrownianMotionFamily.isBrownianVec [])
    filter_upwards [hpos, hW0] with ω hωpos hωW0
    exact branchingTree_zero_of_pos_of_eval_zero (x := rootAt i (X₀ ω)) (L := L i) (D := D i) (W := W i) hωpos hωW0
  have hae_zero : ∀ᵐ ω ∂P, branchingForest X₀ L D W 0 ω = ∑ i : (X₀ ω).1, Measure.dirac ((X₀ ω).2 i) := by
    have hall : ∀ᵐ ω ∂P, ∀ i, branchingTree (rootAt i (X₀ ω)) (L i) (D i) (W i) 0 ω = Measure.dirac (rootAt i (X₀ ω)) :=
      ae_all_iff.2 hae_zero_i
    filter_upwards [hall] with ω hω
    rw [branchingForest]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hω (i : ι)
    rwa [show rootAt (i : ι) (X₀ ω) = (X₀ ω).2 i from by simp [rootAt, i.2]] at h
  have hself : ancestralForest X₀ L D W t t = branchingForest X₀ L D W t := by
    funext ω
    rw [ancestralForest, branchingForest]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrFun (ancestralTree_self (x := (X₀ ω).2 i) (L := L i) (D := D i) (W := W i) t) ω
  exact ⟨⟨⟨hmeasB, hbfB⟩, hptB⟩, ⟨⟨hmeasA, hbfA⟩, hptA⟩, hae_zero, hself⟩

end Kallenberg.Internal.ParticleSystems
