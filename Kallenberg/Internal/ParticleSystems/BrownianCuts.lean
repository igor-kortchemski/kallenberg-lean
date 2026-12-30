/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.MotionInputs
public import Kallenberg.Internal.JumpProcess.GenealogyLaw
import Kallenberg.Internal.Brownian.FutureIncrements
import Kallenberg.Internal.Brownian.StrongMarkov
-- `import all` for the private `comap_eval_comp`, `measure_eq_of_eval_eq`
import all Kallenberg.Internal.ParticleSystems.MotionInputs

/-! # Auxiliary results: Brownian increments and concatenation

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval
open Kallenberg.Internal.JumpProcess Kallenberg.Internal.ParticleSystems Kallenberg.Internal.ParticleSystems.MotionInputs

namespace Kallenberg.Internal.ParticleSystems.BrownianCuts

section Target

variable {d : ℕ}

local instance brownianCutsIsProbabilityMeasureBeta (n : ℕ) : IsProbabilityMeasure (β n) :=
  (brown n).1

/-- The joint law of the splitting tree and of the continuous Brownian path family. -/
noncomputable def H (d : ℕ) :
    Measure (Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) :=
  treeLaw.prod (Measure.infinitePi fun _ : List Bool => β d)

/-- The joint law `H d` is a probability measure. -/
theorem prob (d : ℕ) : IsProbabilityMeasure (H d) := by
  unfold H treeLaw pairLaw
  infer_instance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
  {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "U" => List Bool
local notation "C₀" => C(ℝ≥0, E)
local notation "Wd" => U → C₀
local notation "F" => Tree × Wd

/-- The coding of a Brownian branching tree by its discrete tree and its family of continuous paths.
-/
noncomputable def cfg (h : IsBrownianBranching L D W P) (ω : Ω) :
    Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
  (fun u => (L u ω, D u ω), pack h.isBrownianMotionFamily ω)

/-- The coding map `cfg h` is measurable and has law `H d`. -/
theorem law (h : IsBrownianBranching L D W P) :
    Measurable (cfg h) ∧ P.map (cfg h) = H d := by
  classical
  have hP : IsProbabilityMeasure P := h.isCriticalSplitting.iIndepFun_life.isProbabilityMeasure
  let T : Ω → Tree := fun ω u => (L u ω, D u ω)
  have hTmeas : Measurable T := by
    refine measurable_pi_iff.2 fun u => ?_
    exact (h.isCriticalSplitting.measurable_life u).prodMk
      (h.isCriticalSplitting.measurable_split u)
  have hpackmeas : Measurable (pack h.isBrownianMotionFamily) := by
    refine measurable_pi_iff.2 fun u => ?_
    exact ContinuousMap.measurable_iff_eval.2 fun r =>
      h.isBrownianMotionFamily.measurable u r
  have hcfgmeas : Measurable (cfg h) := by
    exact hTmeas.prodMk hpackmeas
  refine ⟨hcfgmeas, ?_⟩
  have hTlaw : HasLaw T treeLaw P := hasLaw_tree (h := h.isCriticalSplitting)
  have hWlaw : HasLaw (pack h.isBrownianMotionFamily)
      (Measure.infinitePi fun _ : U => β d) P :=
    MotionInputs.law h.isBrownianMotionFamily
  let eTree := MeasurableEquiv.arrowProdEquivProdArrow ℝ Bool (List Bool)
  have hindComp : (fun ω => eTree.symm ((fun u => L u ω), (fun u => D u ω))) ⟂ᵢ[P]
      (fun ω (u : List Bool) (t : ℝ≥0) => W u t ω) := by
    simpa only [Function.comp_def, id_eq] using
      h.indepFun.comp (φ := eTree.symm) (ψ := id) eTree.symm.measurable measurable_id
  have hTeq : (fun ω => eTree.symm ((fun u => L u ω), (fun u => D u ω))) = T := by
    funext ω u
    simp [T, eTree, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  have hindEval : IndepFun T (fun ω (u : List Bool) (t : ℝ≥0) => W u t ω) P := by
    rwa [hTeq] at hindComp
  have hind : IndepFun T (pack h.isBrownianMotionFamily) P := by
    refine (IndepFun_iff_Indep T (pack h.isBrownianMotionFamily) P).2 ?_
    rw [MotionInputs.field h.isBrownianMotionFamily]
    exact (IndepFun_iff_Indep T (fun ω (u : List Bool) (t : ℝ≥0) => W u t ω) P).1 hindEval
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map
    hTmeas.aemeasurable hpackmeas.aemeasurable).1 hind
  calc P.map (cfg h) = P.map (fun ω => (T ω, pack h.isBrownianMotionFamily ω)) := rfl
    _ = (P.map T).prod (P.map (pack h.isBrownianMotionFamily)) := hprod
    _ = treeLaw.prod (Measure.infinitePi fun _ : U => β d) := by
        rw [hTlaw.map_eq, hWlaw.map_eq]
    _ = H d := rfl

/-- The path stopped at the deterministic time `a`. -/
noncomputable def stop (a : ℝ≥0) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun r => w (min r a), by fun_prop⟩

/-- The increment path after the deterministic time `a`. -/
noncomputable def inc (a : ℝ≥0) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun r => w (a + r) - w a, by fun_prop⟩

/-- The increment path is jointly measurable in the time and the continuous path. -/
theorem measurable_inc_joint : Measurable (fun z : ℝ≥0 × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) =>
    inc z.1 z.2) := by
  refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
  have h1 : Measurable (fun z : ℝ≥0 × C₀ => z.2 (z.1 + r)) :=
    ContinuousEval.continuous_eval.measurable.comp
      (continuous_snd.prodMk (continuous_fst.add continuous_const)).measurable
  have h2 : Measurable (fun z : ℝ≥0 × C₀ => z.2 z.1) :=
    ContinuousEval.continuous_eval.measurable.comp
      (continuous_snd.prodMk continuous_fst).measurable
  change Measurable (fun z : ℝ≥0 × C₀ => z.2 (z.1 + r) - z.2 z.1)
  exact h1.sub h2

private theorem measurable_stop (a : ℝ≥0) : Measurable (stop (d := d) a) := by
  refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
  exact ContinuousMap.measurable_eval (min r a)

private theorem measurable_inc (a : ℝ≥0) : Measurable (inc (d := d) a) := by
  refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
  exact (ContinuousMap.measurable_eval (a + r)).sub (ContinuousMap.measurable_eval a)

private theorem law_inc (a : ℝ≥0) : (β d).map (inc a) = β d := by
  refine Kallenberg.Internal.ParticleSystems.measure_eq_of_eval_eq (d := d) ?_
  let B : ℝ≥0 → C₀ → E := fun t w => w t
  have hBm : ∀ t, Measurable (B t) := fun t => ContinuousMap.measurable_eval t
  have hB : IsBrownianVec B (β d) := (brown d).2
  have hB' : IsBrownianVec (fun t w => B (a + t) w - B a w) (β d) :=
    Kallenberg.Internal.Brownian.isBrownianVec_shift (P := β d) hB a
  have hB'm : ∀ t, Measurable (fun w : C₀ => B (a + t) w - B a w) :=
    fun t => (hBm (a + t)).sub (hBm a)
  have hpath := Kallenberg.Internal.Brownian.map_path_eq_of_isBrownianVec
    (P := β d) (B := B) hBm hB hB'm hB'
  let e : C₀ → (ℝ≥0 → E) := fun w r => w r
  have he : Measurable e :=
    measurable_pi_iff.2 fun r => ContinuousMap.measurable_eval r
  calc ((β d).map (inc a)).map e
      = (β d).map (e ∘ inc a) := by
        rw [Measure.map_map he (measurable_inc (d := d) a)]
    _ = (β d).map (fun w (t : ℝ≥0) => B (a + t) w - B a w) := rfl
    _ = (β d).map e := hpath

private theorem indep_stop_inc (a : ℝ≥0) :
    IndepFun (stop a) (inc a) (β d) := by
  let B : ℝ≥0 → C₀ → E := fun t w => w t
  have hBm : ∀ t, Measurable (B t) := fun t => ContinuousMap.measurable_eval t
  have hB : IsBrownianVec B (β d) := (brown d).2
  have hfuture := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced
    (P := β d) hBm hB
  have hinc_comap :
      MeasurableSpace.comap (inc a) inferInstance =
        MeasurableSpace.comap (fun w (t : ℝ≥0) => B (a + t) w - B a w) inferInstance := by
    rw [← Kallenberg.Internal.ParticleSystems.MotionInputs.comap_eval_comp (d := d) (f := inc a)]
    rfl
  have hind_inc : Indep (MeasurableSpace.comap (inc a) inferInstance)
      ((Filtration.induced B hBm) a) (β d) := by
    rw [hinc_comap]
    exact hfuture.indep a
  have hle_stop : MeasurableSpace.comap (stop a) inferInstance ≤
      (Filtration.induced B hBm) a := by
    rw [← Kallenberg.Internal.ParticleSystems.MotionInputs.comap_eval_comp (d := d) (f := stop a)]
    change MeasurableSpace.comap (fun w (r : ℝ≥0) => B (min r a) w) inferInstance ≤
      (Filtration.induced B hBm) a
    simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup_le fun r => ?_
    exact le_iSup₂ (f := fun s (_ : s ≤ a) =>
      MeasurableSpace.comap (B s) inferInstance) (min r a) (min_le_right r a)
  have hsymm : Indep ((Filtration.induced B hBm) a)
      (MeasurableSpace.comap (inc a) inferInstance) (β d) := hind_inc.symm
  have hrestrict : Indep (MeasurableSpace.comap (stop a) inferInstance)
      (MeasurableSpace.comap (inc a) inferInstance) (β d) :=
    indep_of_indep_of_le_left hsymm hle_stop
  exact (IndepFun_iff_Indep (stop a) (inc a) (β d)).2 hrestrict

/-- A Brownian path splits into its stopped path and its increment path, which are independent and
the latter has the Brownian law. -/
theorem split (a : ℝ≥0) :
    (β d).map (fun w => (stop a w, inc a w)) = ((β d).map (stop a)).prod (β d) := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_stop (d := d) a).aemeasurable
    (measurable_inc (d := d) a).aemeasurable).1 (indep_stop_inc a)
  calc (β d).map (fun w => (stop a w, inc a w))
      = ((β d).map (stop a)).prod ((β d).map (inc a)) := h
    _ = ((β d).map (stop a)).prod (β d) := by rw [law_inc a]

end Target

end Kallenberg.Internal.ParticleSystems.BrownianCuts
