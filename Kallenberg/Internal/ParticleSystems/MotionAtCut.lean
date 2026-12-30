/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.MotionInputs
public import Kallenberg.Internal.ParticleSystems.BrownianCuts
-- `import all` for the private `law_inc`, `measurable_inc`, `measurable_stop`
import all Kallenberg.Internal.ParticleSystems.BrownianCuts
public import Kallenberg.Internal.JumpProcess.GenealogyLaw
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

/-! # Auxiliary results: Brownian families below a fixed living set

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.JumpProcess Kallenberg.Internal.ParticleSystems
open Kallenberg.Internal.ParticleSystems.MotionInputs Kallenberg.Internal.ParticleSystems.BrownianCuts

namespace Kallenberg.Internal.ParticleSystems.MotionAtCut

section Target

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "U" => List Bool
local notation "C₀" => C(ℝ≥0, E)
local notation "Wd" => U → C₀

local instance motionAtCutIsProbabilityMeasureBeta (n : ℕ) : IsProbabilityMeasure (β n) :=
  (brown n).1

/-- The i.i.d. Brownian path family on the labels `List Bool`. -/
noncomputable def paths (d : ℕ) :
    Measure (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
  Measure.infinitePi (fun _ : List Bool => β d)

local instance motionAtCutIsProbabilityMeasurePaths (n : ℕ) : IsProbabilityMeasure (paths n) := by
  rw [paths]
  infer_instance

/-- The positions at time `s` of the individuals in `J`, from their ancestor paths and terminal
positions. -/
noncomputable def past (x : E) (s : ℝ≥0) (J : Finset U) (T : Tree) (w : Wd) (v : J) : E :=
  branchPosition x (treeLife T) (fun u r => w u r) v s

/-- The family of paths seen freshly from the living individuals `J` at time `s`. -/
noncomputable def fresh (s : ℝ≥0) (J : Finset U) (T : Tree) (w : Wd) (v : J) (u : U) : C₀ :=
  if u = [] then inc ((s : ℝ) - birthTime (treeLife T) v).toNNReal (w v)
  else w (v.val ++ u)

/-- The labels that are strict ancestors of an element of `J`. -/
private def strictAnc (J : Finset U) : Set U :=
  {u | ∃ v : J, ∃ k < v.val.length, v.val.take k = u}

/-- The labels that are proper descendants of an element of `J`. -/
private def properDesc (J : Finset U) : Set U :=
  {u | ∃ v : J, ∃ w : U, w ≠ [] ∧ v.val ++ w = u}

private lemma disjoint_strictAnc_alive {J : Finset U} {T : Tree} {s : ℝ≥0}
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    Disjoint (strictAnc J) (↑J : Set U) := by
  rw [Set.disjoint_left]
  rintro u ⟨v, k, hk, rfl⟩ huJ
  have hu_mem : v.val.take k ∈ aliveAt (treeLife T) (treeSplit T) s := by
    rw [hj]; exact huJ
  have hv_mem : v.val ∈ aliveAt (treeLife T) (treeSplit T) s := by
    rw [hj]; exact v.property
  have hpref : v.val.take k <+: v.val := List.take_prefix k v.val
  have heq := aliveAt_prefix_free (l := treeLife T) (d := treeSplit T) hp hu_mem hv_mem hpref
  have hlen : (v.val.take k).length = k := by
    rw [List.length_take]
    exact min_eq_left (le_of_lt hk)
  have hlen2 : k = v.val.length := by
    rw [← hlen, heq]
  exact (ne_of_lt hk) hlen2

private lemma disjoint_strictAnc_properDesc {J : Finset U} {T : Tree} {s : ℝ≥0}
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    Disjoint (strictAnc J) (properDesc J) := by
  rw [Set.disjoint_left]
  rintro u ⟨v, k, hk, rfl⟩ ⟨v', w, hw, hvw⟩
  have hv_mem : v.val ∈ aliveAt (treeLife T) (treeSplit T) s := by
    rw [hj]; exact v.property
  have hv'_mem : v'.val ∈ aliveAt (treeLife T) (treeSplit T) s := by
    rw [hj]; exact v'.property
  have hpref1 : v'.val <+: v.val.take k := by
    rw [← hvw]
    exact List.prefix_append v'.val w
  have hpref2 : v.val.take k <+: v.val := List.take_prefix k v.val
  have hpref : v'.val <+: v.val := hpref1.trans hpref2
  have heq := aliveAt_prefix_free (l := treeLife T) (d := treeSplit T) hp hv'_mem hv_mem hpref
  have hlen_eq : (v'.val ++ w).length = (v.val.take k).length := congrArg List.length hvw
  have hlen_take : (v.val.take k).length = k := by
    rw [List.length_take]
    exact min_eq_left (le_of_lt hk)
  rw [List.length_append, heq, hlen_take] at hlen_eq
  have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
  linarith

private lemma disjoint_alive_properDesc {J : Finset U} {T : Tree} {s : ℝ≥0}
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    Disjoint (↑J : Set U) (properDesc J) := by
  rw [Set.disjoint_left]
  rintro u huJ ⟨v', w, hw, hvw⟩
  have hu_mem : u ∈ aliveAt (treeLife T) (treeSplit T) s := by
    rw [hj]; exact huJ
  have hv'_mem : v'.val ∈ aliveAt (treeLife T) (treeSplit T) s := by
    rw [hj]; exact v'.property
  have hpref : v'.val <+: u := by
    rw [← hvw]
    exact List.prefix_append v'.val w
  have heq := aliveAt_prefix_free (l := treeLife T) (d := treeSplit T) hp hv'_mem hu_mem hpref
  have hlen_eq : (v'.val ++ w).length = u.length := congrArg List.length hvw
  rw [List.length_append, heq] at hlen_eq
  have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
  linarith

/-- The nonempty suffixes of a label. -/
private abbrev Suffix : Type := ↥({u : U | u ≠ []} : Set U)

/-- Splitting an i.i.d. path family into its root path and its tail on nonempty suffixes. -/
private noncomputable def singleDecomp :
    Wd → C₀ × (Suffix → C₀) :=
  fun f => (f [], fun u => f u.val)

private lemma measurable_singleDecomp :
    Measurable (singleDecomp (d := d)) := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_apply []
  · exact measurable_pi_iff.2 fun u => measurable_pi_apply u.val

private lemma singleDecomp_law :
    (paths d).map (singleDecomp (d := d)) =
      (β d).prod (Measure.infinitePi (fun _ : Suffix => β d)) := by
  let f : Wd → C₀ := fun w => w []
  let g : Wd → (Suffix → C₀) := fun w u => w u.val
  have hf : Measurable f := measurable_pi_apply []
  have hg : Measurable g := measurable_pi_iff.2 fun u => measurable_pi_apply u.val
  have hsingle : singleDecomp (d := d) = fun w => (f w, g w) := by
    funext w; rfl
  have hX : iIndepFun (fun (u : U) (w : Wd) => w u) (paths d) := by
    simpa [paths] using
      (iIndepFun_infinitePi (P := fun _ : U => β d)
        (X := fun _ (c : C₀) => c) (fun _ => measurable_id))
  let S : Set U := {[]}
  let T : Set U := {u : U | u ≠ []}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    intro u huS huT
    simp [S] at huS
    exact huT huS
  have hIndSet : IndepFun (fun w (u : S) => w u.val) (fun w (u : T) => w u.val) (paths d) :=
    hX.indepFun_set S T hST (fun _ => measurable_pi_apply _)
  have hEvalS : Measurable (fun a : S → C₀ => a ⟨[], by simp [S]⟩) :=
    measurable_pi_apply _
  have hInd : IndepFun f g (paths d) := by
    have h := hIndSet.comp hEvalS measurable_id
    simpa [f, g, Function.comp_def, T, Suffix] using h
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).1 hInd
  have hg_law : (paths d).map g = Measure.infinitePi (fun _ : Suffix => β d) := by
    have hg_eq : g = Set.domRestrict ({u : U | u ≠ []} : Set U) := rfl
    rw [hg_eq]
    exact Measure.infinitePi_map_restrict' (fun _ : U => β d)
  have hf_law : (paths d).map f = β d := by
    simpa [f, paths] using (Measure.infinitePi_map_eval (fun _ : U => β d) [])
  rw [hsingle, hprod, hf_law, hg_law]

/-- Splitting an array of fresh path families into the root paths and the nonempty tails. -/
private noncomputable def decomposeW (J : Finset U) :
    (J → Wd) → ((J → C₀) × (J × Suffix → C₀)) :=
  fun wd => (fun v => wd v [], fun p => wd p.1 p.2.val)

/-- Recombining root paths and nonempty tails into path families. -/
private noncomputable def combineW (J : Finset U) :
    ((J → C₀) × (J × Suffix → C₀)) → (J → Wd) :=
  fun p v u => if h : u = [] then p.1 v else p.2 (v, ⟨u, show u ∈ ({u : U | u ≠ []} : Set U) from h⟩)

private lemma measurable_decomposeW (J : Finset U) :
    Measurable (decomposeW (d := d) J) := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_iff.2 fun v =>
      (measurable_pi_apply []).comp (measurable_pi_apply v)
  · exact measurable_pi_iff.2 fun p =>
      (measurable_pi_apply p.2.val).comp (measurable_pi_apply p.1)

private lemma measurable_combineW (J : Finset U) :
    Measurable (combineW (d := d) J) := by
  refine measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun u => ?_
  by_cases hu : u = []
  · have hfun : (fun x : (J → C₀) × (J × Suffix → C₀) => combineW (d := d) J x v u) =
        fun x => x.1 v := by
      funext x; simp [combineW, hu]
    rw [hfun]
    exact (measurable_pi_apply (X := fun _ : J => C₀) v).comp measurable_fst
  · have hfun : (fun x : (J → C₀) × (J × Suffix → C₀) => combineW (d := d) J x v u) =
        fun x => x.2 (v, ⟨u, hu⟩) := by
      funext x; simp [combineW, hu]
    rw [hfun]
    exact (measurable_pi_apply (X := fun _ : J × Suffix => C₀) (v, ⟨u, hu⟩)).comp measurable_snd

private lemma combineW_decomposeW (J : Finset U) (wd : J → Wd) :
    combineW J (decomposeW J wd) = wd := by
  funext v u
  by_cases hu : u = []
  · simp [combineW, decomposeW, hu]
  · simp [combineW, decomposeW, hu]

private lemma decomposeW_law (J : Finset U) :
    (Measure.pi (fun _ : J => paths d)).map (decomposeW (d := d) J) =
      (Measure.pi (fun _ : J => β d)).prod
        (Measure.infinitePi (fun _ : J × Suffix => β d)) := by
  let Dfun : (J → Wd) → (J → (C₀ × (Suffix → C₀))) :=
    fun wd v => singleDecomp (d := d) (wd v)
  have hDfun : Measurable Dfun :=
    measurable_pi_iff.2 fun v => (measurable_singleDecomp (d := d)).comp (measurable_pi_apply v)
  have hDfun_law : (Measure.pi (fun _ : J => paths d)).map Dfun =
      Measure.pi (fun _ : J => (paths d).map (singleDecomp (d := d))) := by
    simpa [Dfun] using
      (Measure.pi_map_pi (μ := fun _ : J => paths d)
        (f := fun _ : J => singleDecomp (d := d))
        (hμ := fun _ => inferInstance)
        (by intro v; exact (measurable_singleDecomp (d := d)).aemeasurable))
  have hArrow_law :
      (Measure.pi (fun _ : J => (paths d).map (singleDecomp (d := d)))).map
          (MeasurableEquiv.arrowProdEquivProdArrow C₀ (Suffix → C₀) J) =
        (Measure.pi (fun _ : J => β d)).prod
          (Measure.pi (fun _ : J => Measure.infinitePi (fun _ : Suffix => β d))) := by
    have h := (measurePreserving_arrowProdEquivProdArrow C₀ (Suffix → C₀) J
      (fun _ : J => β d) (fun _ : J => Measure.infinitePi (fun _ : Suffix => β d))).map_eq
    simpa [singleDecomp_law (d := d)] using h
  let cur : (J → (Suffix → C₀)) ≃ᵐ (J × Suffix → C₀) :=
    (MeasurableEquiv.curry J Suffix C₀).symm
  have hcur : Measurable cur := cur.measurable
  have hcur_law :
      (Measure.pi (fun _ : J => Measure.infinitePi (fun _ : Suffix => β d))).map cur =
        Measure.infinitePi (fun _ : J × Suffix => β d) := by
    have h := Measure.infinitePi_map_curry (ι := J) (κ := Suffix)
      (X := C₀) (μ := fun _ _ => β d)
    have hpi : (Measure.infinitePi fun i : J => Measure.infinitePi fun _ : Suffix => β d) =
        Measure.pi (fun _ : J => Measure.infinitePi (fun _ : Suffix => β d)) :=
      Measure.infinitePi_eq_pi _
    rw [hpi] at h
    exact ((MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq
      (MeasurableEquiv.curry J Suffix C₀)).1 h).symm
  have hprod_map :
      ((Measure.pi (fun _ : J => β d)).prod
        (Measure.pi (fun _ : J => Measure.infinitePi (fun _ : Suffix => β d)))).map
          (Prod.map id cur) =
        (Measure.pi (fun _ : J => β d)).prod
          (Measure.infinitePi (fun _ : J × Suffix => β d)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hcur]
    simp [hcur_law]
  have hcomp : decomposeW (d := d) J =
      Prod.map id cur ∘
        ((MeasurableEquiv.arrowProdEquivProdArrow C₀ (Suffix → C₀) J) ∘ Dfun) := by
    funext wd
    rfl
  calc
    (Measure.pi (fun _ : J => paths d)).map (decomposeW (d := d) J)
        = (Measure.pi (fun _ : J => paths d)).map
            (Prod.map id cur ∘
              ((MeasurableEquiv.arrowProdEquivProdArrow C₀ (Suffix → C₀) J) ∘ Dfun)) := by
          rw [hcomp]
    _ = ((Measure.pi (fun _ : J => paths d)).map Dfun).map
            (Prod.map id cur ∘
              (MeasurableEquiv.arrowProdEquivProdArrow C₀ (Suffix → C₀) J)) := by
          rw [Measure.map_map (by fun_prop) hDfun, Function.comp_assoc]
    _ = (Measure.pi (fun _ : J => (paths d).map (singleDecomp (d := d)))).map
            (Prod.map id cur ∘
              (MeasurableEquiv.arrowProdEquivProdArrow C₀ (Suffix → C₀) J)) := by
          rw [hDfun_law]
    _ = ((Measure.pi (fun _ : J => (paths d).map (singleDecomp (d := d)))).map
            (MeasurableEquiv.arrowProdEquivProdArrow C₀ (Suffix → C₀) J)).map
            (Prod.map id cur) := by
          rw [Measure.map_map (by fun_prop)
            (MeasurableEquiv.arrowProdEquivProdArrow C₀ (Suffix → C₀) J).measurable]
    _ = (Measure.pi (fun _ : J => β d)).prod
          (Measure.infinitePi (fun _ : J × Suffix => β d)) := by
          rw [hArrow_law, hprod_map]

/-- The elapsed time since the birth of `u`. -/
private noncomputable def ageOf (T : Tree) (s : ℝ≥0) (u : U) : ℝ≥0 :=
  ((s : ℝ) - birthTime (treeLife T) u).toNNReal

/-- The increment paths at the living labels `J`. -/
private noncomputable def incArr (T : Tree) (s : ℝ≥0) (J : Finset U) (w : Wd) : J → C₀ :=
  fun v => inc (ageOf T s v) (w v)

/-- The paths on the proper descendants of the living labels `J`, indexed by nonempty suffixes. -/
private noncomputable def descArr (J : Finset U) (w : Wd) : J × Suffix → C₀ :=
  fun p => w (p.1.val ++ p.2.val)

private lemma measurable_incArr (T : Tree) (s : ℝ≥0) (J : Finset U) :
    Measurable (incArr (d := d) T s J) := by
  refine measurable_pi_iff.2 fun v => ?_
  exact (BrownianCuts.measurable_inc_joint (d := d)).comp
    (measurable_const.prodMk (measurable_pi_apply (X := fun _ : U => C₀) v.val))

private lemma measurable_descArr (J : Finset U) :
    Measurable (descArr (d := d) J) := by
  refine measurable_pi_iff.2 fun p => ?_
  exact measurable_pi_apply (X := fun _ : U => C₀) (p.1.val ++ p.2.val)

private lemma fresh_eq_combineW (s : ℝ≥0) (J : Finset U) (T : Tree) (w : Wd) :
    fresh s J T w = combineW J (incArr T s J w, descArr J w) := by
  funext v u
  by_cases hu : u = []
  · simp [fresh, combineW, incArr, ageOf, hu]
  · simp [fresh, combineW, descArr, hu]

/-- The restriction of a path family to the living labels `J`. -/
private noncomputable def resJ (J : Finset U) (w : Wd) : J → C₀ :=
  J.restrict w

private lemma resJ_law (J : Finset U) :
    (paths d).map (resJ (d := d) J) = Measure.pi (fun _ : J => β d) := by
  have hfun : resJ (d := d) J = J.restrict := by
    funext w v; rfl
  rw [hfun]
  simpa [paths] using
    (Measure.infinitePi_map_restrict (μ := fun _ : U => β d) (I := J))

/-- Applying the increment map at each living label. -/
private noncomputable def incMapJ (T : Tree) (s : ℝ≥0) (J : Finset U) (f : J → C₀) : J → C₀ :=
  fun v => inc (ageOf T s v) (f v)

private lemma measurable_incMapJ (T : Tree) (s : ℝ≥0) (J : Finset U) :
    Measurable (incMapJ (d := d) T s J) := by
  refine measurable_pi_iff.2 fun v => ?_
  exact (measurable_inc (ageOf T s v)).comp (measurable_pi_apply v)

private lemma incArr_law (T : Tree) (s : ℝ≥0) (J : Finset U) :
    (paths d).map (incArr T s J) = Measure.pi (fun _ : J => β d) := by
  let res : Wd → (J → C₀) := resJ (d := d) J
  have hres : Measurable res := by
    refine measurable_pi_iff.2 fun v => measurable_pi_apply v.val
  have hres_law : (paths d).map res = Measure.pi (fun _ : J => β d) := resJ_law (d := d) J
  have hmap : (Measure.pi (fun _ : J => β d)).map (incMapJ (d := d) T s J) =
      Measure.pi (fun v : J => (β d).map (fun c : C₀ => inc (ageOf T s v) c)) := by
    have hinc : incMapJ (d := d) T s J = fun (x : J → C₀) (v : J) => inc (ageOf T s v) (x v) := by
      funext x v; rfl
    rw [hinc]
    exact Measure.pi_map_pi (μ := fun _ : J => β d)
      (f := fun v : J => fun c : C₀ => inc (ageOf T s v) c)
      (hμ := fun _ => inferInstance)
      (by intro v; exact (measurable_inc (ageOf T s v)).aemeasurable)
  have hlaw : (Measure.pi (fun v : J => (β d).map (fun c : C₀ => inc (ageOf T s v) c))) =
      Measure.pi (fun _ : J => β d) := by
    refine congrArg (fun μ : J → Measure C₀ => Measure.pi μ) ?_
    funext v
    exact law_inc (ageOf T s v)
  have hfun : incArr (d := d) T s J = incMapJ (d := d) T s J ∘ res := by
    funext w v; rfl
  calc
    (paths d).map (incArr T s J) = (paths d).map (incMapJ (d := d) T s J ∘ res) := by
      rw [hfun]
    _ = ((paths d).map res).map (incMapJ (d := d) T s J) := by
      rw [Measure.map_map (measurable_incMapJ T s J) hres]
    _ = (Measure.pi (fun _ : J => β d)).map (incMapJ (d := d) T s J) := by
      rw [hres_law]
    _ = Measure.pi (fun v : J => (β d).map (fun c : C₀ => inc (ageOf T s v) c)) := hmap
    _ = Measure.pi (fun _ : J => β d) := hlaw

private lemma append_inj {T : Tree} {s : ℝ≥0} {J : Finset U}
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    Function.Injective (fun p : J × Suffix => p.1.val ++ p.2.val) := by
  rintro ⟨v, w⟩ ⟨v', w'⟩ h
  dsimp only at h
  have hv_mem : v.val ∈ aliveAt (treeLife T) (treeSplit T) s := by
    rw [hj]; exact v.property
  have hv'_mem : v'.val ∈ aliveAt (treeLife T) (treeSplit T) s := by
    rw [hj]; exact v'.property
  have hcommon : v.val <+: v'.val ++ w'.val := by
    rw [← h]; exact List.prefix_append v.val w.val
  have hpref := List.prefix_or_prefix_of_prefix hcommon (List.prefix_append v'.val w'.val)
  have hveq : v.val = v'.val := by
    rcases hpref with hpref | hpref
    · exact aliveAt_prefix_free (l := treeLife T) (d := treeSplit T) hp hv_mem hv'_mem hpref
    · exact (aliveAt_prefix_free (l := treeLife T) (d := treeSplit T) hp hv'_mem hv_mem hpref).symm
  have hw : w.val = w'.val := by
    have h' : v.val ++ w.val = v.val ++ w'.val := by
      rwa [← hveq] at h
    exact List.append_cancel_left h'
  exact Prod.ext (Subtype.ext hveq) (Subtype.ext hw)

private lemma descArr_law {T : Tree} {s : ℝ≥0} {J : Finset U}
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    (paths d).map (descArr (d := d) J) =
      Measure.infinitePi (fun _ : J × Suffix => β d) := by
  have hinj : Function.Injective (fun p : J × Suffix => p.1.val ++ p.2.val) :=
    append_inj (T := T) (s := s) (J := J) hp hj
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : U => β d)
    (f := fun p : J × Suffix => p.1.val ++ p.2.val) hinj
  have hfun : descArr (d := d) J = fun (ω : Wd) (i : J × Suffix) => ω (i.1.val ++ i.2.val) := by
    funext ω i; rfl
  rw [hfun]
  simpa [paths] using h

private lemma indep_resJ_descArr {T : Tree} {s : ℝ≥0} {J : Finset U}
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    IndepFun (resJ (d := d) J) (descArr (d := d) J) (paths d) := by
  let S : Set U := ↑J
  let Td : Set U := properDesc J
  have hdisj : Disjoint S Td :=
    disjoint_alive_properDesc (T := T) (s := s) (J := J) hp hj
  have hX : iIndepFun (fun (u : U) (w : Wd) => w u) (paths d) := by
    simpa [paths] using
      (iIndepFun_infinitePi (P := fun _ : U => β d)
        (X := fun _ (c : C₀) => c) (fun _ => measurable_id))
  have hIndSet :
      IndepFun (fun w (u : S) => w u.val) (fun w (u : Td) => w u.val) (paths d) :=
    hX.indepFun_set S Td hdisj (fun _ => measurable_pi_apply _)
  let iS : J → S := fun v => ⟨v.val, by simp [S]⟩
  let iT : J × Suffix → Td :=
    fun p => ⟨p.1.val ++ p.2.val, ⟨p.1, p.2.val, p.2.property, rfl⟩⟩
  let eS : (S → C₀) → (J → C₀) := fun f v => f (iS v)
  let eT : (Td → C₀) → (J × Suffix → C₀) := fun f p => f (iT p)
  have heS : Measurable eS := measurable_pi_iff.2 fun v => measurable_pi_apply (iS v)
  have heT : Measurable eT := measurable_pi_iff.2 fun p => measurable_pi_apply (iT p)
  have hInd := hIndSet.comp heS heT
  have hcompS : eS ∘ (fun w (u : S) => w u.val) = resJ (d := d) J := by
    funext w v; rfl
  have hcompT : eT ∘ (fun w (u : Td) => w u.val) = descArr (d := d) J := by
    funext w p; rfl
  rwa [hcompS, hcompT] at hInd

private lemma indep_incArr_descArr {T : Tree} {s : ℝ≥0} {J : Finset U}
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    IndepFun (incArr (d := d) T s J) (descArr (d := d) J) (paths d) := by
  have h := (indep_resJ_descArr (d := d) (T := T) (s := s) (J := J) hp hj).comp
    (φ := incMapJ (d := d) T s J) (ψ := id) (measurable_incMapJ (d := d) T s J) measurable_id
  have hfun : incMapJ (d := d) T s J ∘ resJ (d := d) J = incArr (d := d) T s J := by
    funext w v; rfl
  have hfun2 : id ∘ descArr (d := d) J = descArr (d := d) J := rfl
  rwa [hfun, hfun2] at h

private lemma pair_inc_desc_law {T : Tree} {s : ℝ≥0} {J : Finset U}
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    (paths d).map (fun w => (incArr T s J w, descArr J w)) =
      (Measure.pi (fun _ : J => β d)).prod
        (Measure.infinitePi (fun _ : J × Suffix => β d)) := by
  have hInd := indep_incArr_descArr (d := d) (T := T) (s := s) (J := J) hp hj
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_incArr (d := d) T s J).aemeasurable (measurable_descArr (d := d) J).aemeasurable).1 hInd
  rw [hprod, incArr_law (d := d) T s J, descArr_law (d := d) hp hj]

private lemma combineW_law (J : Finset U) :
    ((Measure.pi (fun _ : J => β d)).prod
      (Measure.infinitePi (fun _ : J × Suffix => β d))).map (combineW (d := d) J) =
      Measure.pi (fun _ : J => paths d) := by
  have hdecomp := decomposeW_law (d := d) J
  calc
    ((Measure.pi (fun _ : J => β d)).prod
        (Measure.infinitePi (fun _ : J × Suffix => β d))).map (combineW (d := d) J)
        = ((Measure.pi (fun _ : J => paths d)).map (decomposeW (d := d) J)).map
            (combineW (d := d) J) := by
          rw [hdecomp]
    _ = (Measure.pi (fun _ : J => paths d)).map
          (combineW (d := d) J ∘ decomposeW (d := d) J) := by
          rw [Measure.map_map (measurable_combineW (d := d) J) (measurable_decomposeW (d := d) J)]
    _ = Measure.pi (fun _ : J => paths d) := by
          have hcomp : combineW (d := d) J ∘ decomposeW (d := d) J = id := by
            funext wd
            exact combineW_decomposeW (d := d) J wd
          rw [hcomp, Measure.map_id]

/-- The positions at time `s` reconstructed from the ancestor paths and the stopped endpoint
paths of the living labels. -/
private noncomputable def pastCore (x : E) (s : ℝ≥0) (J : Finset U) (T : Tree)
    (p : (strictAnc J → C₀) × (J → C₀)) : J → E :=
  fun v =>
    x + ∑ i : Fin v.val.length,
      (p.1 ⟨v.val.take i.val, v, i.val, i.isLt, rfl⟩)
        (treeLife T (v.val.take i.val)).toNNReal
      + (p.2 v) (ageOf T s v)

private lemma past_eq_core (x : E) (s : ℝ≥0) (J : Finset U) (T : Tree) (w : Wd) :
    past x s J T w =
      pastCore x s J T
        (fun a : strictAnc J => w a.val, fun v : J => stop (ageOf T s v) (w v)) := by
  funext v
  simp only [past, pastCore, branchPosition]
  have hsum :
      (∑ i : Fin v.val.length,
        (fun a : strictAnc J => w a.val)
          ⟨v.val.take i.val, v, i.val, i.isLt, rfl⟩
          (treeLife T (v.val.take i.val)).toNNReal) =
      ∑ k ∈ Finset.range v.val.length,
        w (v.val.take k) (treeLife T (v.val.take k)).toNNReal := by
    simpa using (Fin.sum_univ_eq_sum_range
      (fun k => w (v.val.take k) (treeLife T (v.val.take k)).toNNReal) v.val.length)
  rw [hsum]
  have hstop : stop (ageOf T s v) (w v) (ageOf T s v) = w v (ageOf T s v) := by
    simp [stop]
  rw [hstop]
  rfl

private lemma measurable_pastCore (x : E) (s : ℝ≥0) (J : Finset U) (T : Tree) :
    Measurable (pastCore (d := d) x s J T) := by
  refine measurable_pi_iff.2 fun v => ?_
  unfold pastCore
  have hsum : Measurable fun p : (strictAnc J → C₀) × (J → C₀) =>
      ∑ i : Fin v.val.length,
        (p.1 ⟨v.val.take i.val, v, i.val, i.isLt, rfl⟩)
          (treeLife T (v.val.take i.val)).toNNReal := by
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    have hpath : Measurable fun p : (strictAnc J → C₀) × (J → C₀) =>
        p.1 ⟨v.val.take i.val, v, i.val, i.isLt, rfl⟩ :=
      (measurable_pi_apply _).comp measurable_fst
    exact (ContinuousMap.measurable_eval _).comp hpath
  have hst : Measurable fun p : (strictAnc J → C₀) × (J → C₀) =>
      p.2 v (ageOf T s v) :=
    (ContinuousMap.measurable_eval (ageOf T s v)).comp
      ((measurable_pi_apply v).comp measurable_snd)
  exact (measurable_const.add hsum).add hst

/-- The data of `past` as a map from the i.i.d. path family: strict ancestor paths and stopped
endpoint paths. -/
private noncomputable def pastMap (s : ℝ≥0) (J : Finset U) (T : Tree) (w : Wd) :
    (strictAnc J → C₀) × (J → C₀) :=
  (fun a => w a.val, fun v => stop (ageOf T s v) (w v))

private lemma measurable_pastMap (s : ℝ≥0) (J : Finset U) (T : Tree) :
    Measurable (pastMap (d := d) s J T) := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_iff.2 fun a => measurable_pi_apply a.val
  · refine measurable_pi_iff.2 fun v => ?_
    exact (measurable_stop (ageOf T s v)).comp
      (measurable_pi_apply (X := fun _ : U => C₀) v.val)

/-- The stopped paths at the living labels `J`. -/
private noncomputable def stopArr (T : Tree) (s : ℝ≥0) (J : Finset U) (f : J → C₀) : J → C₀ :=
  fun v => stop (ageOf T s v) (f v)

private lemma measurable_stopArr (T : Tree) (s : ℝ≥0) (J : Finset U) :
    Measurable (stopArr (d := d) T s J) := by
  refine measurable_pi_iff.2 fun v => ?_
  exact (measurable_stop (ageOf T s v)).comp (measurable_pi_apply v)

private lemma splitJ_law (T : Tree) (s : ℝ≥0) (J : Finset U) :
    (Measure.pi (fun _ : J => β d)).map
        (fun f : J → C₀ => (stopArr T s J f, incMapJ T s J f)) =
      (Measure.pi (fun v : J => (β d).map (stop (ageOf T s v)))).prod
        (Measure.pi (fun _ : J => β d)) := by
  let G : (J → C₀) → (J → (C₀ × C₀)) :=
    fun f v => (stop (ageOf T s v) (f v), inc (ageOf T s v) (f v))
  have hG_meas : Measurable G :=
    measurable_pi_iff.2 fun v =>
      ((measurable_stop (ageOf T s v)).prodMk
        (measurable_inc (ageOf T s v))).comp (measurable_pi_apply v)
  have hG_law :
      (Measure.pi (fun _ : J => β d)).map G =
        Measure.pi (fun v : J => ((β d).map (stop (ageOf T s v))).prod (β d)) := by
    have h := Measure.pi_map_pi (μ := fun _ : J => β d)
      (f := fun v : J => fun c : C₀ =>
        (stop (ageOf T s v) c, inc (ageOf T s v) c))
      (hμ := fun _ => inferInstance)
      (by intro v
          exact ((measurable_stop (ageOf T s v)).prodMk
            (measurable_inc (ageOf T s v))).aemeasurable)
    have hG_eq : G = fun (x : J → C₀) (v : J) =>
        (stop (ageOf T s v) (x v), inc (ageOf T s v) (x v)) := by
      funext x v; rfl
    rw [hG_eq]
    calc
      Measure.map (fun (x : J → C₀) (v : J) =>
          (stop (ageOf T s v) (x v), inc (ageOf T s v) (x v)))
          (Measure.pi (fun _ : J => β d))
          = Measure.pi (fun v : J => (β d).map (fun c : C₀ =>
              (stop (ageOf T s v) c, inc (ageOf T s v) c))) := h
      _ = Measure.pi (fun v : J => ((β d).map (stop (ageOf T s v))).prod (β d)) := by
            refine congrArg (fun μ : J → Measure (C₀ × C₀) => Measure.pi μ) ?_
            funext v
            exact BrownianCuts.split (d := d) (ageOf T s v)
  have hArrow := (measurePreserving_arrowProdEquivProdArrow C₀ C₀ J
    (fun v : J => (β d).map (stop (ageOf T s v))) (fun _ : J => β d)).map_eq
  let P : (J → C₀) → (J → C₀) × (J → C₀) :=
    fun f => (stopArr T s J f, incMapJ T s J f)
  have hP : P = (MeasurableEquiv.arrowProdEquivProdArrow C₀ C₀ J) ∘ G := by
    funext f
    ext v
    · rfl
    · rfl
  calc
    (Measure.pi (fun _ : J => β d)).map P
        = (Measure.pi (fun _ : J => β d)).map
            ((MeasurableEquiv.arrowProdEquivProdArrow C₀ C₀ J) ∘ G) := by
          rw [hP]
    _ = ((Measure.pi (fun _ : J => β d)).map G).map
          (MeasurableEquiv.arrowProdEquivProdArrow C₀ C₀ J) := by
          rw [Measure.map_map
            (MeasurableEquiv.arrowProdEquivProdArrow C₀ C₀ J).measurable hG_meas]
    _ = (Measure.pi (fun v : J => ((β d).map (stop (ageOf T s v))).prod (β d))).map
          (MeasurableEquiv.arrowProdEquivProdArrow C₀ C₀ J) := by
          rw [hG_law]
    _ = (Measure.pi (fun v : J => (β d).map (stop (ageOf T s v)))).prod
          (Measure.pi (fun _ : J => β d)) := hArrow

/-- The restriction of a path family to the strict ancestors of `J`. -/
private noncomputable def ancArr (J : Finset U) (w : Wd) : strictAnc J → C₀ :=
  fun a => w a.val

private lemma measurable_ancArr (J : Finset U) :
    Measurable (ancArr (d := d) J) := by
  refine measurable_pi_iff.2 fun a => ?_
  exact measurable_pi_apply a.val

private lemma anc_res_desc_law {T : Tree} {s : ℝ≥0} {J : Finset U}
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    (paths d).map
        (fun w => (ancArr (d := d) J w,
          (resJ (d := d) J w, descArr (d := d) J w))) =
      (Measure.infinitePi (fun _ : strictAnc J => β d)).prod
        ((Measure.pi (fun _ : J => β d)).prod
          (Measure.infinitePi (fun _ : J × Suffix => β d))) := by
  let S_J : Set U := ↑J
  let S_D : Set U := properDesc J
  let S_T : Set U := S_J ∪ S_D
  have hAJ : Disjoint (strictAnc J) S_J :=
    disjoint_strictAnc_alive (T := T) (s := s) (J := J) hp hj
  have hAD : Disjoint (strictAnc J) S_D :=
    disjoint_strictAnc_properDesc (T := T) (s := s) (J := J) hp hj
  have hAT : Disjoint (strictAnc J) S_T := by
    rw [Set.disjoint_left] at hAJ hAD ⊢
    intro u huA huT
    rcases huT with huJ | huD
    · exact hAJ huA huJ
    · exact hAD huA huD
  have hJD : Disjoint S_J S_D :=
    disjoint_alive_properDesc (T := T) (s := s) (J := J) hp hj
  have hX : iIndepFun (fun (u : U) (w : Wd) => w u) (paths d) := by
    simpa [paths] using
      (iIndepFun_infinitePi (P := fun _ : U => β d)
        (X := fun _ (c : C₀) => c) (fun _ => measurable_id))
  let rA : Wd → (strictAnc J → C₀) := fun w a => w a.val
  let rT : Wd → (S_T → C₀) := fun w u => w u.val
  have hrA : Measurable rA :=
    measurable_pi_iff.2 fun a => measurable_pi_apply a.val
  have hrT : Measurable rT :=
    measurable_pi_iff.2 fun u => measurable_pi_apply u.val
  have hIndAT : IndepFun rA rT (paths d) := by
    have h := hX.indepFun_set (strictAnc J) S_T hAT (fun _ => measurable_pi_apply _)
    simpa [rA, rT] using h
  let QA : Measure (strictAnc J → C₀) := Measure.infinitePi (fun _ : strictAnc J => β d)
  let QT : Measure (S_T → C₀) := Measure.infinitePi (fun _ : S_T => β d)
  have hprod1 : (paths d).map (fun w => (rA w, rT w)) = QA.prod QT := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hrA.aemeasurable hrT.aemeasurable).1 hIndAT
    have hA_law : (paths d).map rA = QA := by
      have hfun : rA = Set.domRestrict (strictAnc J) := by funext w a; rfl
      rw [hfun]
      simpa [QA, paths, Set.domRestrict] using
        (Measure.infinitePi_map_restrict' (μ := fun _ : U => β d) (I := strictAnc J))
    have hT_law : (paths d).map rT = QT := by
      have hfun : rT = Set.domRestrict S_T := by funext w u; rfl
      rw [hfun]
      simpa [QT, paths, Set.domRestrict] using
        (Measure.infinitePi_map_restrict' (μ := fun _ : U => β d) (I := S_T))
    rw [h, hA_law, hT_law]
  let TJ : Set S_T := {u : S_T | u.val ∈ S_J}
  let TD : Set S_T := {u : S_T | u.val ∈ S_D}
  have hTJ_TD : Disjoint TJ TD := by
    rw [Set.disjoint_left]
    intro u huJ huD
    exact (Set.disjoint_left.mp hJD) huJ huD
  have hXT : iIndepFun (fun (u : S_T) (f : S_T → C₀) => f u) QT := by
    simpa [QT] using
      (iIndepFun_infinitePi (P := fun _ : S_T => β d)
        (X := fun _ (c : C₀) => c) (fun _ => measurable_id))
  let rJ : (S_T → C₀) → (TJ → C₀) := fun f u => f u.val
  let rD : (S_T → C₀) → (TD → C₀) := fun f u => f u.val
  have hrJ : Measurable rJ := measurable_pi_iff.2 fun u => measurable_pi_apply u.val
  have hrD : Measurable rD := measurable_pi_iff.2 fun u => measurable_pi_apply u.val
  have hIndJJ' : IndepFun rJ rD QT := by
    have h := hXT.indepFun_set TJ TD hTJ_TD (fun _ => measurable_pi_apply _)
    simpa [rJ, rD] using h
  let QTJ : Measure (TJ → C₀) := Measure.infinitePi (fun _ : TJ => β d)
  let QTD : Measure (TD → C₀) := Measure.infinitePi (fun _ : TD => β d)
  have hprod2 : QT.map (fun f => (rJ f, rD f)) = QTJ.prod QTD := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map
      hrJ.aemeasurable hrD.aemeasurable).1 hIndJJ'
    have hJ_law : QT.map rJ = QTJ := by
      have hfun : rJ = Set.domRestrict TJ := by funext f u; rfl
      rw [hfun]
      simpa [QT, QTJ, Set.domRestrict] using
        (Measure.infinitePi_map_restrict' (μ := fun _ : S_T => β d) (I := TJ))
    have hD_law : QT.map rD = QTD := by
      have hfun : rD = Set.domRestrict TD := by funext f u; rfl
      rw [hfun]
      simpa [QT, QTD, Set.domRestrict] using
        (Measure.infinitePi_map_restrict' (μ := fun _ : S_T => β d) (I := TD))
    rw [h, hJ_law, hD_law]
  let q : (S_T → C₀) → (TJ → C₀) × (TD → C₀) := fun f => (rJ f, rD f)
  have hq : Measurable q := hrJ.prodMk hrD
  let g : (strictAnc J → C₀) × (S_T → C₀) →
      (strictAnc J → C₀) × ((TJ → C₀) × (TD → C₀)) :=
    Prod.map id q
  have hg : Measurable g := measurable_fst.prodMk (hq.comp measurable_snd)
  let rIn : Wd → (strictAnc J → C₀) × ((TJ → C₀) × (TD → C₀)) :=
    fun w => (rA w, (rJ (rT w), rD (rT w)))
  have hrIn : Measurable rIn := by
    refine Measurable.prodMk hrA ?_
    refine Measurable.prodMk ?_ ?_
    · exact hrJ.comp hrT
    · exact hrD.comp hrT
  have hcompose1 : (paths d).map rIn = QA.prod (QTJ.prod QTD) := by
    have hReq : rIn = g ∘ (fun w => (rA w, rT w)) := by
      funext w; rfl
    calc
      (paths d).map rIn = (paths d).map (g ∘ (fun w => (rA w, rT w))) := by rw [hReq]
      _ = ((paths d).map (fun w => (rA w, rT w))).map g := by
            rw [Measure.map_map hg (hrA.prodMk hrT)]
      _ = (QA.prod QT).map g := by rw [hprod1]
      _ = QA.prod (QT.map q) := by
            have hmap := (Measure.map_prod_map QA QT measurable_id hq).symm
            simpa [g] using hmap
      _ = QA.prod (QTJ.prod QTD) := by rw [hprod2]
  let iJ : J → TJ := fun v =>
    ⟨⟨v.val, Or.inl (by simp [S_J])⟩,
      by simp [TJ, S_J]⟩
  have hiJ_inj : Function.Injective iJ := by
    intro v v' h
    have hval : v.val = v'.val := congrArg (fun x : TJ => x.val.val) h
    exact Subtype.ext hval
  have hinjD : Function.Injective (fun p : J × Suffix => p.1.val ++ p.2.val) :=
    append_inj (T := T) (s := s) (J := J) hp hj
  let iD : J × Suffix → TD := fun p =>
    ⟨⟨p.1.val ++ p.2.val, Or.inr ⟨p.1, p.2.val, p.2.property, rfl⟩⟩,
      by
        show (⟨p.1.val ++ p.2.val, Or.inr ⟨p.1, p.2.val, p.2.property, rfl⟩⟩ : S_T).val ∈ S_D
        exact ⟨p.1, p.2.val, p.2.property, rfl⟩⟩
  have hiD_inj : Function.Injective iD := by
    intro p q' h
    have hval : p.1.val ++ p.2.val = q'.1.val ++ q'.2.val :=
      congrArg (fun x : TD => x.val.val) h
    exact hinjD hval
  let eJ : (TJ → C₀) → (J → C₀) := fun f v => f (iJ v)
  let eD : (TD → C₀) → (J × Suffix → C₀) := fun f p => f (iD p)
  have heJ : Measurable eJ := measurable_pi_iff.2 fun v => measurable_pi_apply (iJ v)
  have heD : Measurable eD := measurable_pi_iff.2 fun p => measurable_pi_apply (iD p)
  have heJ_law : QTJ.map eJ = Measure.pi (fun _ : J => β d) := by
    have h := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : TJ => β d) (f := iJ) hiJ_inj
    have hpi : (Measure.infinitePi fun _ : J => β d) = Measure.pi (fun _ : J => β d) :=
      Measure.infinitePi_eq_pi _
    rw [hpi] at h
    simpa [QTJ, eJ] using h
  have heD_law : QTD.map eD = Measure.infinitePi (fun _ : J × Suffix => β d) := by
    have h := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : TD => β d) (f := iD) hiD_inj
    simpa [QTD, eD] using h
  let H : (strictAnc J → C₀) × ((TJ → C₀) × (TD → C₀)) →
      (strictAnc J → C₀) × ((J → C₀) × (J × Suffix → C₀)) :=
    fun p => (p.1, (eJ p.2.1, eD p.2.2))
  have hH : Measurable H := by
    refine Measurable.prodMk measurable_fst ?_
    refine Measurable.prodMk ?_ ?_
    · exact heJ.comp (measurable_fst.comp measurable_snd)
    · exact heD.comp (measurable_snd.comp measurable_snd)
  have hH_law :
      (QA.prod (QTJ.prod QTD)).map H =
        QA.prod ((QTJ.map eJ).prod (QTD.map eD)) := by
    have hInner : (QTJ.prod QTD).map (Prod.map eJ eD) =
        (QTJ.map eJ).prod (QTD.map eD) :=
      (Measure.map_prod_map QTJ QTD heJ heD).symm
    have hProd_meas : Measurable (Prod.map eJ eD) :=
      (heJ.comp measurable_fst).prodMk (heD.comp measurable_snd)
    have hOuter : (QA.prod (QTJ.prod QTD)).map (Prod.map id (Prod.map eJ eD)) =
        (QA.map id).prod ((QTJ.prod QTD).map (Prod.map eJ eD)) :=
      (Measure.map_prod_map QA (QTJ.prod QTD) measurable_id hProd_meas).symm
    have hHeq : H = Prod.map id (Prod.map eJ eD) := by
      funext p; rfl
    rw [hHeq, hOuter, hInner]
    simp
  have hcomp_fun :
      (fun w : Wd => (ancArr (d := d) J w,
          (resJ (d := d) J w, descArr (d := d) J w))) = H ∘ rIn := by
    funext w
    refine Prod.ext ?_ ?_
    · rfl
    refine Prod.ext ?_ ?_
    · funext v; rfl
    · funext p; rfl
  calc
    (paths d).map (fun w => (ancArr (d := d) J w,
          (resJ (d := d) J w, descArr (d := d) J w)))
        = (paths d).map (H ∘ rIn) := by rw [hcomp_fun]
    _ = ((paths d).map rIn).map H := by rw [Measure.map_map hH hrIn]
    _ = (QA.prod (QTJ.prod QTD)).map H := by rw [hcompose1]
    _ = QA.prod ((QTJ.map eJ).prod (QTD.map eD)) := hH_law
    _ = (Measure.infinitePi (fun _ : strictAnc J => β d)).prod
          ((Measure.pi (fun _ : J => β d)).prod
            (Measure.infinitePi (fun _ : J × Suffix => β d))) := by
          rw [heJ_law, heD_law]

private lemma prod_reassoc_map {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μb] [IsProbabilityMeasure μc]
    [IsProbabilityMeasure μd] :
    (μa.prod ((μb.prod μc).prod μd)).map
        (fun p : α × ((β × γ) × δ) => ((p.1, p.2.1.1), (p.2.1.2, p.2.2))) =
      (μa.prod μb).prod (μc.prod μd) := by
  let e1 : α × ((β × γ) × δ) ≃ᵐ (α × (β × γ)) × δ :=
    (MeasurableEquiv.prodAssoc (α := α) (β := β × γ) (γ := δ)).symm
  let e2 : α × (β × γ) ≃ᵐ (α × β) × γ :=
    (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)).symm
  let e3 : ((α × β) × γ) × δ ≃ᵐ (α × β) × (γ × δ) :=
    MeasurableEquiv.prodAssoc (α := α × β) (β := γ) (γ := δ)
  let f12 : (α × (β × γ)) × δ ≃ᵐ ((α × β) × γ) × δ :=
    MeasurableEquiv.prodCongr e2 (MeasurableEquiv.refl δ)
  have hstep1 :
      (μa.prod ((μb.prod μc).prod μd)).map e1 =
        (μa.prod (μb.prod μc)).prod μd := by
    have h := (MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq
      (MeasurableEquiv.prodAssoc (α := α) (β := β × γ) (γ := δ))).1
      (Measure.prodAssoc_prod (μ := μa) (ν := μb.prod μc) (τ := μd))
    exact h.symm
  have hstep2 :
      ((μa.prod (μb.prod μc)).prod μd).map f12 =
        ((μa.prod μb).prod μc).prod μd := by
    have he2 : (μa.prod (μb.prod μc)).map e2 = (μa.prod μb).prod μc := by
      have h := (MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq
        (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ))).1
        (Measure.prodAssoc_prod (μ := μa) (ν := μb) (τ := μc))
      exact h.symm
    have hmap := (Measure.map_prod_map (μa.prod (μb.prod μc)) μd e2.measurable
      measurable_id).symm
    calc
      ((μa.prod (μb.prod μc)).prod μd).map f12
          = ((μa.prod (μb.prod μc)).map e2).prod (μd.map id) := hmap
      _ = ((μa.prod μb).prod μc).prod μd := by
            rw [he2]
            simp
  have hstep3 :
      (((μa.prod μb).prod μc).prod μd).map e3 =
        (μa.prod μb).prod (μc.prod μd) :=
    Measure.prodAssoc_prod (μ := μa.prod μb) (ν := μc) (τ := μd)
  have hR : (fun p : α × ((β × γ) × δ) => ((p.1, p.2.1.1), (p.2.1.2, p.2.2))) =
      e3 ∘ f12 ∘ e1 := by
    funext p
    rfl
  calc
    (μa.prod ((μb.prod μc).prod μd)).map
        (fun p : α × ((β × γ) × δ) => ((p.1, p.2.1.1), (p.2.1.2, p.2.2)))
        = (μa.prod ((μb.prod μc).prod μd)).map (e3 ∘ f12 ∘ e1) := by rw [hR]
    _ = ((μa.prod ((μb.prod μc).prod μd)).map e1).map (e3 ∘ f12) := by
          rw [Measure.map_map (e3.measurable.comp f12.measurable) e1.measurable, Function.comp_assoc]
    _ = (((μa.prod ((μb.prod μc).prod μd)).map e1).map f12).map e3 := by
          rw [Measure.map_map e3.measurable f12.measurable]
    _ = ((((μa.prod (μb.prod μc)).prod μd).map f12)).map e3 := by rw [hstep1]
    _ = ((((μa.prod μb).prod μc).prod μd)).map e3 := by rw [hstep2]
    _ = (μa.prod μb).prod (μc.prod μd) := hstep3

private lemma past_inc_desc_law {T : Tree} {s : ℝ≥0} {J : Finset U}
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    (paths d).map
        (fun w => (pastMap (d := d) s J T w, (incArr T s J w, descArr J w))) =
      (((Measure.infinitePi (fun _ : strictAnc J => β d)).prod
          (Measure.pi (fun v : J => (β d).map (stop (ageOf T s v))))).prod
        ((Measure.pi (fun _ : J => β d)).prod
          (Measure.infinitePi (fun _ : J × Suffix => β d)))) := by
  have hanc := anc_res_desc_law (d := d) (T := T) (s := s) (J := J) hp hj
  let QA : Measure (strictAnc J → C₀) := Measure.infinitePi (fun _ : strictAnc J => β d)
  let QJ : Measure (J → C₀) := Measure.pi (fun _ : J => β d)
  let QD : Measure (J × Suffix → C₀) := Measure.infinitePi (fun _ : J × Suffix => β d)
  let stopped : Measure (J → C₀) :=
    Measure.pi (fun v : J => (β d).map (stop (ageOf T s v)))
  let F : (J → C₀) → (J → C₀) × (J → C₀) :=
    fun j => (stopArr T s J j, incMapJ T s J j)
  have hF : Measurable F :=
    (measurable_stopArr (d := d) T s J).prodMk (measurable_incMapJ (d := d) T s J)
  let PF1 : (J → C₀) × (J × Suffix → C₀) →
      ((J → C₀) × (J → C₀)) × (J × Suffix → C₀) :=
    fun p => (F p.1, p.2)
  have hPF1_meas : Measurable PF1 :=
    (hF.comp measurable_fst).prodMk measurable_snd
  let PF : (strictAnc J → C₀) × ((J → C₀) × (J × Suffix → C₀)) →
      (strictAnc J → C₀) × (((J → C₀) × (J → C₀)) × (J × Suffix → C₀)) :=
    fun p => (p.1, PF1 p.2)
  have hPF_meas : Measurable PF :=
    measurable_fst.prodMk (hPF1_meas.comp measurable_snd)
  have hInner : (QJ.prod QD).map PF1 = (stopped.prod QJ).prod QD := by
    have hmap := (Measure.map_prod_map QJ QD hF measurable_id).symm
    have hPF1_eq : PF1 = Prod.map F id := by funext p; rfl
    rw [hPF1_eq, hmap]
    have hF_law : QJ.map F = stopped.prod QJ := by
      simpa [QJ, stopped, F] using (splitJ_law (d := d) T s J)
    rw [hF_law]
    simp
  have hOuter :
      (QA.prod (QJ.prod QD)).map PF = QA.prod ((stopped.prod QJ).prod QD) := by
    have hmm := (Measure.map_prod_map QA (QJ.prod QD) measurable_id hPF1_meas).symm
    have hPF_eq : PF = Prod.map id PF1 := by funext p; rfl
    rw [hPF_eq, hmm, hInner]
    simp
  let R : (strictAnc J → C₀) × (((J → C₀) × (J → C₀)) × (J × Suffix → C₀)) →
      ((strictAnc J → C₀) × (J → C₀)) × ((J → C₀) × (J × Suffix → C₀)) :=
    fun p => ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  have hR_meas : Measurable R := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_fst.prodMk
        (measurable_fst.comp (measurable_fst.comp measurable_snd))
    · exact (measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)
  let K : (strictAnc J → C₀) × ((J → C₀) × (J × Suffix → C₀)) →
      ((strictAnc J → C₀) × (J → C₀)) × ((J → C₀) × (J × Suffix → C₀)) :=
    fun p => ((p.1, stopArr T s J p.2.1), (incMapJ T s J p.2.1, p.2.2))
  have hK_meas : Measurable K := by
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.prodMk measurable_fst ?_
      exact (measurable_stopArr (d := d) T s J).comp (measurable_fst.comp measurable_snd)
    · refine Measurable.prodMk ?_ ?_
      · exact (measurable_incMapJ (d := d) T s J).comp (measurable_fst.comp measurable_snd)
      · exact measurable_snd.comp measurable_snd
  have hK_eq : K = R ∘ PF := by
    funext p
    rfl
  have hK_law :
      (QA.prod (QJ.prod QD)).map K = (QA.prod stopped).prod (QJ.prod QD) := by
    have hReassoc := prod_reassoc_map QA stopped QJ QD
    calc
      (QA.prod (QJ.prod QD)).map K
          = (QA.prod (QJ.prod QD)).map (R ∘ PF) := by
            rw [hK_eq]
      _ = ((QA.prod (QJ.prod QD)).map PF).map R := by
            rw [Measure.map_map hR_meas hPF_meas]
      _ = (QA.prod ((stopped.prod QJ).prod QD)).map R := by rw [hOuter]
      _ = (QA.prod stopped).prod (QJ.prod QD) := hReassoc
  have hanc' :
      (paths d).map
          (fun w => (ancArr (d := d) J w,
            (resJ (d := d) J w, descArr (d := d) J w))) =
        QA.prod (QJ.prod QD) := by
    simpa [QA, QJ, QD] using hanc
  have hcomp_fun :
      (fun w : Wd => (pastMap (d := d) s J T w, (incArr T s J w, descArr J w))) =
        K ∘ (fun w => (ancArr (d := d) J w,
          (resJ (d := d) J w, descArr (d := d) J w))) := by
    funext w
    refine Prod.ext ?_ ?_
    · refine Prod.ext ?_ ?_
      · rfl
      · funext v
        simp [K, pastMap, stopArr, resJ, Finset.restrict]
    · refine Prod.ext ?_ ?_
      · funext v
        simp [K, incArr, incMapJ, resJ, Finset.restrict]
      · rfl
  have hres_meas : Measurable (resJ (d := d) J) :=
    measurable_pi_iff.2 fun v => measurable_pi_apply v.val
  have hdom_meas : Measurable (fun w : Wd =>
      (ancArr (d := d) J w, (resJ (d := d) J w, descArr (d := d) J w))) :=
    (measurable_ancArr (d := d) J).prodMk
      (hres_meas.prodMk (measurable_descArr (d := d) J))
  calc
    (paths d).map
        (fun w => (pastMap (d := d) s J T w, (incArr T s J w, descArr J w)))
        = (paths d).map (K ∘ (fun w => (ancArr (d := d) J w,
            (resJ (d := d) J w, descArr (d := d) J w)))) := by
          rw [hcomp_fun]
    _ = ((paths d).map (fun w => (ancArr (d := d) J w,
            (resJ (d := d) J w, descArr (d := d) J w)))).map K := by
          rw [Measure.map_map hK_meas hdom_meas]
    _ = (QA.prod (QJ.prod QD)).map K := by rw [hanc']
    _ = (QA.prod stopped).prod (QJ.prod QD) := hK_law
    _ = (((Measure.infinitePi (fun _ : strictAnc J => β d)).prod
          (Measure.pi (fun v : J => (β d).map (stop (ageOf T s v))))).prod
        ((Measure.pi (fun _ : J => β d)).prod
          (Measure.infinitePi (fun _ : J × Suffix => β d)))) := by
          rfl

private lemma pastMap_law {T : Tree} {s : ℝ≥0} {J : Finset U}
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    (paths d).map (pastMap (d := d) s J T) =
      (Measure.infinitePi (fun _ : strictAnc J => β d)).prod
        (Measure.pi (fun v : J => (β d).map (stop (ageOf T s v)))) := by
  have hjoint := past_inc_desc_law (d := d) (T := T) (s := s) (J := J) hp hj
  have hpair_meas : Measurable (fun w : Wd =>
      (pastMap (d := d) s J T w, (incArr T s J w, descArr J w))) :=
    (measurable_pastMap (d := d) s J T).prodMk
      ((measurable_incArr (d := d) T s J).prodMk (measurable_descArr (d := d) J))
  have hrest_meas : Measurable (fun w : Wd =>
      (incArr T s J w, descArr J w)) :=
    (measurable_incArr (d := d) T s J).prodMk (measurable_descArr (d := d) J)
  have hfst := congrArg Measure.fst hjoint
  have hL : Measure.fst (Measure.map
      (fun w : Wd => (pastMap (d := d) s J T w, (incArr T s J w, descArr J w)))
      (paths d)) = (paths d).map (pastMap (d := d) s J T) :=
    Measure.fst_map_prodMk (measurable_pastMap (d := d) s J T) hrest_meas
  have hR : Measure.fst
      (((Measure.infinitePi (fun _ : strictAnc J => β d)).prod
        (Measure.pi (fun v : J => (β d).map (stop (ageOf T s v))))).prod
        ((Measure.pi (fun _ : J => β d)).prod
          (Measure.infinitePi (fun _ : J × Suffix => β d)))) =
      (Measure.infinitePi (fun _ : strictAnc J => β d)).prod
        (Measure.pi (fun v : J => (β d).map (stop (ageOf T s v)))) := by
    rw [Measure.fst]
    simp
  rw [hL, hR] at hfst
  exact hfst

private lemma past_core_law (x : E) (s : ℝ≥0) (J : Finset U) (T : Tree)
    (hp : ∀ u, 0 < treeLife T u) (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    (((Measure.infinitePi (fun _ : strictAnc J => β d)).prod
        (Measure.pi (fun v : J => (β d).map (stop (ageOf T s v))))).map
      (pastCore (d := d) x s J T)) =
      (paths d).map (past x s J T) := by
  have hpastMap := pastMap_law (d := d) (T := T) (s := s) (J := J) hp hj
  have hcore_meas := measurable_pastCore (d := d) x s J T
  have hmap_meas := measurable_pastMap (d := d) s J T
  calc
    ((Measure.infinitePi (fun _ : strictAnc J => β d)).prod
        (Measure.pi (fun v : J => (β d).map (stop (ageOf T s v))))).map
        (pastCore (d := d) x s J T)
        = ((paths d).map (pastMap (d := d) s J T)).map
            (pastCore (d := d) x s J T) := by rw [hpastMap]
    _ = (paths d).map ((pastCore (d := d) x s J T) ∘ (pastMap (d := d) s J T)) := by
          rw [Measure.map_map hcore_meas hmap_meas]
    _ = (paths d).map (past x s J T) := by
          congr 1
          funext w
          exact (past_eq_core x s J T w).symm

/-- The i.i.d. Brownian paths split at the fixed time `s` into the positions of the living labels
and independent fresh i.i.d. path families. -/
theorem cut (x : E) (s : ℝ≥0) (J : Finset U) (T : Tree)
    (hp : ∀ u, 0 < treeLife T u)
    (hj : aliveAt (treeLife T) (treeSplit T) s = ↑J) :
    (paths d).map (fun w => (past x s J T w, fresh s J T w)) =
      ((paths d).map (past x s J T)).prod (Measure.pi (fun _ : J => paths d)) := by
  let A : Measure (strictAnc J → C₀) := Measure.infinitePi (fun _ : strictAnc J => β d)
  let S : Measure (J → C₀) :=
    Measure.pi (fun v : J => (β d).map (stop (ageOf T s v)))
  let I : Measure (J → C₀) := Measure.pi (fun _ : J => β d)
  let D : Measure (J × Suffix → C₀) := Measure.infinitePi (fun _ : J × Suffix => β d)
  have hjoint := past_inc_desc_law (d := d) (T := T) (s := s) (J := J) hp hj
  have hpast := past_core_law (d := d) x s J T hp hj
  have hcomb := combineW_law (d := d) J
  let H : ((strictAnc J → C₀) × (J → C₀)) × ((J → C₀) × (J × Suffix → C₀)) →
      (J → E) × (J → Wd) :=
    Prod.map (pastCore (d := d) x s J T) (combineW (d := d) J)
  have hH_meas : Measurable H :=
    ((measurable_pastCore (d := d) x s J T).comp measurable_fst).prodMk
      ((measurable_combineW (d := d) J).comp measurable_snd)
  have hpair_meas : Measurable (fun w : Wd =>
      (pastMap (d := d) s J T w, (incArr T s J w, descArr J w))) :=
    (measurable_pastMap (d := d) s J T).prodMk
      ((measurable_incArr (d := d) T s J).prodMk (measurable_descArr (d := d) J))
  have hcomp_fun :
      (fun w : Wd => (past x s J T w, fresh s J T w)) =
        H ∘ (fun w : Wd =>
          (pastMap (d := d) s J T w, (incArr T s J w, descArr J w))) := by
    funext w
    refine Prod.ext ?_ ?_
    · exact past_eq_core x s J T w
    · exact fresh_eq_combineW s J T w
  have hjoint' : (paths d).map (fun w : Wd =>
      (pastMap (d := d) s J T w, (incArr T s J w, descArr J w))) =
      (A.prod S).prod (I.prod D) := by
    simpa [A, S, I, D] using hjoint
  have hmap_prod :
      (((A.prod S).prod (I.prod D)).map H) =
        ((A.prod S).map (pastCore (d := d) x s J T)).prod
          ((I.prod D).map (combineW (d := d) J)) := by
    have h := (Measure.map_prod_map (A.prod S) (I.prod D)
      (measurable_pastCore (d := d) x s J T) (measurable_combineW (d := d) J)).symm
    simpa [H, Prod.map] using h
  calc
    (paths d).map (fun w => (past x s J T w, fresh s J T w))
        = (paths d).map (H ∘ (fun w : Wd =>
            (pastMap (d := d) s J T w, (incArr T s J w, descArr J w)))) := by
          rw [hcomp_fun]
    _ = ((paths d).map (fun w : Wd =>
            (pastMap (d := d) s J T w, (incArr T s J w, descArr J w)))).map H := by
          rw [Measure.map_map hH_meas hpair_meas]
    _ = (((A.prod S).prod (I.prod D)).map H) := by rw [hjoint']
    _ = ((A.prod S).map (pastCore (d := d) x s J T)).prod
          ((I.prod D).map (combineW (d := d) J)) := hmap_prod
    _ = ((paths d).map (past x s J T)).prod (Measure.pi (fun _ : J => paths d)) := by
          have hpast' : ((A.prod S).map (pastCore (d := d) x s J T)) =
              (paths d).map (past x s J T) := by
            simpa [A, S] using hpast
          have hcomb' : ((I.prod D).map (combineW (d := d) J)) =
              Measure.pi (fun _ : J => paths d) := by
            simpa [I, D] using hcomb
          rw [hpast', hcomb']

end Target

end Kallenberg.Internal.ParticleSystems.MotionAtCut
