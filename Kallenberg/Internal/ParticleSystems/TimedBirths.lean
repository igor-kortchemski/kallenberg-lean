/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.RootSegments
-- `import all` for the private `N_eq_map_trajN`, `measurable_add_Z`, `measurable_pre`, `measurable_trajN_fixed`, `trajN`
import all Kallenberg.Internal.ParticleSystems.RootSegments
public import Kallenberg.Internal.ParticleSystems.ClockChange
-- `import all` for the private `measurable_rateInverse_ancestralRate`, `rateInverse_eq_zero_of_nonpos`, `rateInverse_nonneg`, `rho_Iic_zero`
import all Kallenberg.Internal.ParticleSystems.ClockChange
public import Kallenberg.Internal.ParticleSystems.LabelPositions
import Kallenberg.Internal.JumpProcess.GenealogyGeneratingFunctions
-- `import all` for the private `aliveAt_cons_iff`
import all Kallenberg.Internal.JumpProcess.GenealogyGeneratingFunctions
public import Mathlib.Probability.Distributions.Exponential

/-! # Auxiliary results: First split decomposition after time change

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.JumpProcess
open Kallenberg.Internal.ParticleSystems.MotionInputs Kallenberg.Internal.ParticleSystems.LabelPositions
open Kallenberg.Internal.ParticleSystems.RootSegments

namespace Kallenberg.Internal.ParticleSystems.TimedBirths

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Measure E
local notation "Z" => ℝ → M
local notation "U" => List Bool
local notation "C₀" => C(ℝ≥0, E)
local notation "Wd" => U → C₀

/-- The Brownian law on the path space is a probability measure. -/
local instance timedBirthsIsProbabilityMeasureBeta(n : ℕ) : IsProbabilityMeasure (β n) :=
  (brown n).1

/-- The exponential law with rate `1` is a probability measure. -/
local instance timedBirthsIsProbabilityMeasureExp: IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- The law of the trajectory on `[b, t]` of a Brownian Yule tree born at time `b` at `x`, where the
splitting rate at time `s` is `(1 + t - s)⁻¹`. The trajectory vanishes outside `[b, t]`. -/
noncomputable def trajectoryLaw (t : ℝ≥0) (b : ℝ) (x : E) : Measure Z :=
  ((Measure.infinitePi (fun _ : U => expMeasure 1)).prod (Measure.infinitePi (fun _ : U => β d))).map
    fun z u =>
      if b ≤ u ∧ u ≤ t then
        X x (u - b).toNNReal
          ((fun v => (timeChangedLife (ancestralRate ((t : ℝ) - b).toNNReal) z.1 v, true)), z.2)
      else 0

/-! ### The branching tree before and after the first split -/

private lemma X_apply (x : E) (r : ℝ≥0) (T : Tree) (w : Wd) {B : Set E} (hB : MeasurableSet B) :
    X x r (T, w) B = ∑' v : U, (aliveAt (treeLife T) (treeSplit T) r).indicator
      (fun v => Measure.dirac (branchPosition x (treeLife T) (fun u r => w u r) v r) B) v := by
  rw [X, branchingTree, Measure.sum_apply _ hB]
  exact tsum_subtype (aliveAt (treeLife T) (treeSplit T) r)
    (fun v => Measure.dirac (branchPosition x (treeLife T) (fun u r => w u r) v r) B)

private lemma X_root (x : E) {r : ℝ≥0} {T : Tree} (w : Wd) (hpos : ∀ u, 0 < treeLife T u)
    (hr : (r : ℝ) < treeLife T []) : X x r (T, w) = Measure.dirac (x + w [] r) := by
  refine Measure.ext fun B hB => ?_
  rw [X_apply x r T w hB, tsum_eq_single []]
  · have hmem : ([] : U) ∈ aliveAt (treeLife T) (treeSplit T) r :=
      ⟨fun k hk => by simp at hk, by simp [birthTime_nil], by simpa [birthTime_nil] using hr⟩
    rw [Set.indicator_of_mem hmem]
    simp [branchPosition, birthTime_nil]
  · intro v hv
    refine Set.indicator_of_notMem (fun hmem => ?_) _
    cases v with
    | nil => exact hv rfl
    | cons j v =>
      have h := hmem.2.1
      rw [birthTime_cons] at h
      have hsum : 0 ≤ birthTime (fun u => treeLife T (j :: u)) v := by
        unfold birthTime
        exact Finset.sum_nonneg fun k _ => (hpos _).le
      linarith

private lemma branchPosition_cons (x : E) (l : U → ℝ) (w : Wd) (j : Bool) (v : U) (r ρ : ℝ≥0)
    (hρ : (ρ : ℝ) = l []) (hr : ρ ≤ r) :
    branchPosition x l (fun u r => w u r) (j :: v) r =
      branchPosition (x + w [] ρ) (fun u => l (j :: u)) (fun u r => w (j :: u) r) v (r - ρ) := by
  have hl : (l []).toNNReal = ρ := by rw [← hρ, Real.toNNReal_coe]
  unfold branchPosition
  rw [List.length_cons, Finset.sum_range_succ', birthTime_cons, NNReal.coe_sub hr, hρ]
  simp only [List.take_succ_cons, List.take_zero, hl]
  rw [show (r : ℝ) - (l [] + birthTime (fun u => l (j :: u)) v) =
    (r : ℝ) - l [] - birthTime (fun u => l (j :: u)) v by ring]
  abel

private lemma X_split (x : E) {r ρ : ℝ≥0} {T : Tree} (w : Wd)
    (hρ : (ρ : ℝ) = treeLife T []) (hr : ρ ≤ r) (hd : treeSplit T [] = true) :
    X x r (T, w) =
      X (x + w [] ρ) (r - ρ) (subtree [false] T, fun u => w (false :: u)) +
        X (x + w [] ρ) (r - ρ) (subtree [true] T, fun u => w (true :: u)) := by
  classical
  refine Measure.ext fun B hB => ?_
  rw [Measure.add_apply, X_apply _ _ _ _ hB, X_apply _ _ _ _ hB, X_apply _ _ _ _ hB]
  set f : U → ℝ≥0∞ := (aliveAt (treeLife T) (treeSplit T) r).indicator
      (fun v => Measure.dirac (branchPosition x (treeLife T) (fun u r => w u r) v r) B) with hf
  have hnil : f [] = 0 := by
    refine Set.indicator_of_notMem (fun hmem => ?_) _
    have h := hmem.2.2
    rw [birthTime_nil, zero_add, ← hρ] at h
    exact absurd (NNReal.coe_lt_coe.1 h) (not_lt.2 hr)
  have hcons : ∀ (j : Bool) (v : U), f (j :: v) =
      (aliveAt (treeLife (subtree [j] T)) (treeSplit (subtree [j] T)) (r - ρ)).indicator
        (fun v => Measure.dirac (branchPosition (x + w [] ρ) (treeLife (subtree [j] T))
          (fun u r => w (j :: u) r) v (r - ρ)) B) v := by
    intro j v
    have hiff := aliveAt_cons_iff T j v r ρ hρ hr hd
    by_cases hv : (j :: v) ∈ aliveAt (treeLife T) (treeSplit T) r
    · rw [hf, Set.indicator_of_mem hv, Set.indicator_of_mem (hiff.1 hv),
        branchPosition_cons x (treeLife T) w j v r ρ hρ hr]
      rfl
    · rw [hf, Set.indicator_of_notMem hv, Set.indicator_of_notMem (fun h => hv (hiff.2 h))]
  let g : Bool × U → U := fun p => p.1 :: p.2
  have hg : Function.Injective g := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    simpa [g] using h
  have hsupp : Function.support f ⊆ Set.range g := by
    intro v hv
    cases v with
    | nil => exact absurd hnil hv
    | cons j v => exact ⟨(j, v), rfl⟩
  rw [← hg.tsum_eq hsupp, ENNReal.tsum_prod', tsum_bool]
  simp only [g, hcons]

/-! ### Trajectories -/

/-- The trajectory on `[b, t]` as a function of the clocks and of the paths. -/
private noncomputable def traj (t : ℝ≥0) (b : ℝ) (x : E) (z : (U → ℝ) × Wd) : Z := fun u =>
  if b ≤ u ∧ u ≤ t then
    X x (u - b).toNNReal
      ((fun v => (timeChangedLife (ancestralRate ((t : ℝ) - b).toNNReal) z.1 v, true)), z.2)
  else 0

private lemma measurable_traj_joint (t : ℝ≥0) :
    Measurable (fun p : (ℝ × E) × ((U → ℝ) × Wd) => traj t p.1.1 p.1.2 p.2) := by
  refine measurable_pi_iff.2 fun u => ?_
  have hb : Measurable fun p : (ℝ × E) × ((U → ℝ) × Wd) => p.1.1 :=
    measurable_fst.comp measurable_fst
  have hc : MeasurableSet {p : (ℝ × E) × ((U → ℝ) × Wd) | p.1.1 ≤ u ∧ u ≤ (t : ℝ)} :=
    (measurableSet_le hb measurable_const).inter (MeasurableSet.const _)
  refine Measurable.ite hc ?_ measurable_const
  have hτ : Measurable fun p : (ℝ × E) × ((U → ℝ) × Wd) => ((t : ℝ) - p.1.1).toNNReal :=
    measurable_real_toNNReal.comp (by fun_prop)
  have hu : Measurable fun p : (ℝ × E) × ((U → ℝ) × Wd) => (u - p.1.1).toNNReal :=
    measurable_real_toNNReal.comp (by fun_prop)
  have hT : Measurable fun p : (ℝ × E) × ((U → ℝ) × Wd) =>
      (fun v => (timeChangedLife (ancestralRate ((t : ℝ) - p.1.1).toNNReal) p.2.1 v, true) :
        Tree) := by
    refine measurable_pi_iff.2 fun v => ?_
    exact ((ClockChange.joint v).comp
      (hτ.prodMk (measurable_fst.comp measurable_snd))).prodMk measurable_const
  exact measurable_branchingTree.comp ((measurable_snd.comp measurable_fst).prodMk
    (hu.prodMk (hT.prodMk (measurable_snd.comp measurable_snd))))

private lemma measurable_traj (t : ℝ≥0) (b : ℝ) (x : E) : Measurable (traj t b x) :=
  (measurable_traj_joint t).comp (measurable_const (a := (b, x)) |>.prodMk measurable_id)

/-- The image of a fixed measure under a jointly measurable map is measurable in the parameter. -/
private lemma measurable_map_param {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : Measure β) [SFinite ν] {F : α × β → γ} (hF : Measurable F) :
    Measurable fun a => ν.map fun b => F (a, b) := by
  have h := (Measure.measurable_map _ hF).comp (Measurable.map_prodMk_left (α := α) (ν := ν))
  convert h using 1
  funext a
  rw [Function.comp_apply, Measure.map_map hF measurable_prodMk_left]
  rfl

/-- The law `trajectoryLaw t b x` is measurable in the birth time and the starting point. -/
theorem measurable_trajectoryLaw (t : ℝ≥0) : Measurable (Function.uncurry (trajectoryLaw (d := d) t)) :=
  measurable_map_param _ (measurable_traj_joint t)

/-- The law `trajectoryLaw t b x` is a probability measure, for every birth time `b`. -/
theorem isProbabilityMeasure_trajectoryLaw (t : ℝ≥0) (b : ℝ) (x : E) : IsProbabilityMeasure (trajectoryLaw t b x) := by
  refine ⟨?_⟩
  change (Measure.map (traj t b x) _) Set.univ = 1
  rw [Measure.map_apply (measurable_traj t b x) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

/-- The first life in the tree with time change is the image of the root clock. -/
private lemma timeChangedLife_nil (r : ℝ → ℝ) (e : U → ℝ) :
    timeChangedLife r e [] = rateInverse r (e []) := by
  simp [timeChangedLife, birthTime_nil, rateInverse_eq_zero_of_nonpos r le_rfl]

private lemma traj_root {t : ℝ≥0} {b : ℝ} (x : E) {e : U → ℝ} (w : Wd) (he : ∀ u, 0 < e u)
    (h : (t : ℝ) - b < rateInverse (ancestralRate ((t : ℝ) - b).toNNReal) (e [])) :
    traj t b x (e, w) = trajN b t x (w []) := by
  funext u
  by_cases hu : b ≤ u ∧ u ≤ (t : ℝ)
  · simp only [traj, trajN, ite_eq_left hu]
    obtain ⟨h1, h2, h3, -⟩ := ancestralRate_spec ((t : ℝ) - b).toNNReal
    refine X_root x w (fun v => (birthTime_timeChangedLife h1 h2 h3 he v).2.2.1) ?_
    change (((u - b).toNNReal : ℝ≥0) : ℝ) < timeChangedLife _ e []
    rw [timeChangedLife_nil, Real.coe_toNNReal _ (sub_nonneg.2 hu.1)]
    linarith [hu.2]
  · simp only [traj, trajN, ite_eq_right hu]

private lemma traj_split {t : ℝ≥0} {b σ : ℝ} (x : E) {e : U → ℝ} (w : Wd)
    (he : ∀ u, 0 < e u) (hσ : σ = rateInverse (ancestralRate ((t : ℝ) - b).toNNReal) (e []))
    (h : σ ≤ (t : ℝ) - b) :
    traj t b x (e, w) = pre b (b + σ) x (w []) +
      (traj t (b + σ) (x + w [] σ.toNNReal) (fun u => e (false :: u), fun u => w (false :: u)) +
        traj t (b + σ) (x + w [] σ.toNNReal) (fun u => e (true :: u), fun u => w (true :: u))) := by
  have hσ0 : 0 ≤ σ := hσ ▸ rateInverse_nonneg _ _
  obtain ⟨h1, h2, h3, -⟩ := ancestralRate_spec ((t : ℝ) - b).toNNReal
  have hτ : ((((t : ℝ) - b).toNNReal : ℝ≥0) : ℝ) = (t : ℝ) - b :=
    Real.coe_toNNReal _ (hσ0.trans h)
  have hlife : timeChangedLife (ancestralRate ((t : ℝ) - b).toNNReal) e [] = σ := by
    rw [timeChangedLife_nil, hσ]
  funext u
  simp only [Pi.add_apply]
  by_cases hbu : b ≤ u
  swap
  · have h4 : ¬ (b + σ ≤ u ∧ u ≤ (t : ℝ)) := fun hh => hbu (by linarith [hh.1])
    simp only [traj, pre, ite_eq_right h4, ite_eq_right (fun hh : b ≤ u ∧ _ => hbu hh.1), add_zero]
  by_cases hsu : u < b + σ
  · have h4 : ¬ (b + σ ≤ u ∧ u ≤ (t : ℝ)) := fun hh => absurd hsu (not_lt.2 hh.1)
    have h5 : b ≤ u ∧ u ≤ (t : ℝ) := ⟨hbu, by linarith⟩
    simp only [traj, pre, ite_eq_right h4, ite_eq_left h5, ite_eq_left (And.intro hbu hsu), add_zero]
    refine X_root x w (fun v => (birthTime_timeChangedLife h1 h2 h3 he v).2.2.1) ?_
    change (((u - b).toNNReal : ℝ≥0) : ℝ) < timeChangedLife _ e []
    rw [hlife, Real.coe_toNNReal _ (sub_nonneg.2 hbu)]
    linarith
  have hsu' : b + σ ≤ u := not_lt.1 hsu
  have h6 : ¬ (b ≤ u ∧ u < b + σ) := fun hh => hsu hh.2
  by_cases hut : u ≤ (t : ℝ)
  swap
  · simp only [traj, pre, ite_eq_right h6, ite_eq_right (fun hh : b ≤ u ∧ u ≤ (t : ℝ) => hut hh.2),
      ite_eq_right (fun hh : b + σ ≤ u ∧ u ≤ (t : ℝ) => hut hh.2), add_zero]
  simp only [traj, pre, ite_eq_right h6, ite_eq_left (And.intro hbu hut), ite_eq_left (And.intro hsu' hut),
    zero_add]
  have hσu : σ.toNNReal ≤ (u - b).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
  have hsub : (u - b).toNNReal - σ.toNNReal = (u - (b + σ)).toNNReal := by
    refine tsub_eq_of_eq_add ?_
    rw [← Real.toNNReal_add (sub_nonneg.2 hsu') hσ0]
    congr 1
    ring
  have hchild : ∀ j : Bool, subtree [j]
      (fun v => (timeChangedLife (ancestralRate ((t : ℝ) - b).toNNReal) e v, true)) =
      fun v => (timeChangedLife (ancestralRate ((t : ℝ) - (b + σ)).toNNReal)
        (fun u => e (j :: u)) v, true) := by
    intro j
    funext v
    have hr := ClockChange.restart ((t : ℝ) - b).toNNReal he hσ (by rw [hτ]; exact h) j v
    rw [hτ, show (t : ℝ) - b - σ = (t : ℝ) - (b + σ) by ring] at hr
    exact Prod.ext hr rfl
  rw [X_split x (ρ := σ.toNNReal) w
    (by rw [Real.coe_toNNReal _ hσ0]; exact hlife.symm) hσu rfl, hsub, hchild, hchild]

/-! ### Reordering of the independent variables -/

private lemma ae_clock_pos :
    ∀ᵐ e ∂Measure.infinitePi (fun _ : U => expMeasure 1), ∀ u, 0 < e u := by
  have h0 : expMeasure 1 (Set.Iic 0) = 0 := by
    rw [← ofReal_cdf, cdf_expMeasure_eq one_pos]
    simp
  rw [ae_all_iff]
  intro u
  have hu : ∀ᵐ a ∂expMeasure 1, 0 < a := by
    rw [ae_iff]
    simp only [not_lt]
    exact h0
  exact (measurePreserving_eval_infinitePi (fun _ : U => expMeasure 1) u).quasiMeasurePreserving.ae hu

private lemma lintegral_rearrange {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (Q : Measure A) (R : Measure B) (ν : Measure C) [SFinite Q] [SFinite R]
    [SFinite ν] {g : C × (A × B) × (A × B) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, ∫⁻ q, g (q.1, (p.1, q.2.1), (p.2, q.2.2)) ∂(ν.prod (R.prod R)) ∂(Q.prod Q) =
      ∫⁻ q, g q ∂(ν.prod ((Q.prod R).prod (Q.prod R))) := by
  have h1 : ∀ p : A × A, ∫⁻ q, g (q.1, (p.1, q.2.1), (p.2, q.2.2)) ∂(ν.prod (R.prod R)) =
      ∫⁻ c, ∫⁻ q, g (c, (p.1, q.1), (p.2, q.2)) ∂(R.prod R) ∂ν := fun p =>
    lintegral_prod _ (Measurable.aemeasurable (by fun_prop))
  simp_rw [h1]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable
    (Measurable.lintegral_prod_right' (f := fun r : ((A × A) × C) × (B × B) =>
      g (r.1.2, (r.1.1.1, r.2.1), (r.1.1.2, r.2.2))) (by fun_prop))),
    lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun c => ?_
  have h2 : ∀ p : A × A, ∫⁻ q, g (c, (p.1, q.1), (p.2, q.2)) ∂(R.prod R) =
      ∫⁻ b, ∫⁻ b', g (c, (p.1, b), (p.2, b')) ∂R ∂R := fun p =>
    lintegral_prod _ (Measurable.aemeasurable (by fun_prop))
  simp_rw [h2]
  have h3 : Measurable fun r : (A × A) × B => ∫⁻ b', g (c, (r.1.1, r.2), (r.1.2, b')) ∂R :=
    Measurable.lintegral_prod_right' (f := fun s : ((A × A) × B) × B =>
      g (c, (s.1.1.1, s.1.2), (s.1.1.2, s.2))) (by fun_prop)
  rw [lintegral_prod _ (Measurable.lintegral_prod_right' h3).aemeasurable,
    lintegral_prod _ (Measurable.aemeasurable (by fun_prop)),
    lintegral_prod _ (Measurable.aemeasurable (Measurable.lintegral_prod_right'
      (f := fun s : (A × B) × (A × B) => g (c, s.1, s.2)) (by fun_prop)))]
  refine lintegral_congr fun a => ?_
  dsimp only
  have h4 : Measurable fun r : A × B => ∫⁻ b', g (c, (a, r.2), (r.1, b')) ∂R :=
    h3.comp (by fun_prop : Measurable fun r : A × B => ((a, r.1), r.2))
  rw [lintegral_lintegral_swap (f := fun a' b => ∫⁻ b', g (c, (a, b), (a', b')) ∂R)
    h4.aemeasurable]
  refine lintegral_congr fun b => ?_
  exact (lintegral_prod (fun z : A × B => g (c, (a, b), z))
    (Measurable.aemeasurable (by fun_prop))).symm

/-! ### The first split -/

/-- The law of the clocks and paths of a tree. -/
private noncomputable def Λ (d : ℕ) : Measure ((U → ℝ) × (U → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) :=
  (Measure.infinitePi (fun _ : U => expMeasure 1)).prod (Measure.infinitePi (fun _ : U => β d))

private instance timedBirthsIsProbabilityMeasureInput (d : ℕ) : IsProbabilityMeasure (Λ d) := by
  unfold Λ
  infer_instance

/-- The trajectory when the first split occurs at age `σ`, as a function of the path of the root and
of the variables of the two subtrees. -/
private noncomputable def glue (t : ℝ≥0) (b : ℝ) (x : E) (σ : ℝ)
    (q : C₀ × ((U → ℝ) × Wd) × ((U → ℝ) × Wd)) : Z :=
  pre b (b + σ) x q.1 + (traj t (b + σ) (x + q.1 σ.toNNReal) q.2.1 +
    traj t (b + σ) (x + q.1 σ.toNNReal) q.2.2)

private lemma measurable_glue (t : ℝ≥0) (b : ℝ) (x : E) :
    Measurable fun p : ℝ × C₀ × ((U → ℝ) × Wd) × ((U → ℝ) × Wd) => glue t b x p.1 p.2 := by
  have h1 : Measurable fun p : ℝ × C₀ × ((U → ℝ) × Wd) × ((U → ℝ) × Wd) =>
      pre b (b + p.1) x p.2.1 :=
    measurable_pre.comp (measurable_const.prodMk ((measurable_const.add measurable_fst).prodMk
      (measurable_const.prodMk (measurable_fst.comp measurable_snd))))
  have h2 : Measurable fun p : ℝ × C₀ × ((U → ℝ) × Wd) × ((U → ℝ) × Wd) =>
      (b + p.1, x + p.2.1 p.1.toNNReal) :=
    (measurable_const.add measurable_fst).prodMk (measurable_const.add
      (ContinuousEval.continuous_eval.measurable.comp
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_real_toNNReal.comp measurable_fst))))
  have h3 := (measurable_traj_joint t).comp
    (h2.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have h4 := (measurable_traj_joint t).comp
    (h2.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact measurable_add_Z.comp (h1.prodMk (measurable_add_Z.comp (h3.prodMk h4)))

private lemma J_conv_eq (t : ℝ≥0) (b : ℝ) {σ : ℝ} (x : E) {B : Set Z} (hB : MeasurableSet B) :
    J b (b + σ) (fun y => trajectoryLaw t (b + σ) y ∗ trajectoryLaw t (b + σ) y) x B =
      ∫⁻ q, B.indicator 1 (glue t b x σ q) ∂((β d).prod ((Λ d).prod (Λ d))) := by
  have hglue : Measurable (glue t b x σ) :=
    (measurable_glue t b x).comp measurable_prodMk_left
  have hinner : ∀ w : C₀,
      (trajectoryLaw t (b + σ) (x + w (b + σ - b).toNNReal) ∗ trajectoryLaw t (b + σ) (x + w (b + σ - b).toNNReal)).map
        (pre b (b + σ) x w + ·) = ((Λ d).prod (Λ d)).map fun y => glue t b x σ (w, y) := by
    intro w
    rw [add_sub_cancel_left]
    have hY : trajectoryLaw t (b + σ) (x + w σ.toNNReal) = (Λ d).map (traj t (b + σ) (x + w σ.toNNReal)) := rfl
    have hm := measurable_traj t (b + σ) (x + w σ.toNNReal)
    have hadd : Measurable fun z : Z => pre b (b + σ) x w + z :=
      measurable_add_Z.comp (measurable_const.prodMk measurable_id)
    rw [hY, Measure.conv, Measure.map_prod_map _ _ hm hm,
      Measure.map_map measurable_add_Z (hm.prodMap hm),
      Measure.map_map hadd (measurable_add_Z.comp (hm.prodMap hm))]
    rfl
  have hind : Measurable fun q => B.indicator (1 : Z → ℝ≥0∞) (glue t b x σ q) :=
    (measurable_one.indicator hB).comp hglue
  rw [J]
  simp_rw [hinner]
  rw [Measure.bind_apply hB (measurable_map_param _ hglue).aemeasurable,
    lintegral_prod _ hind.aemeasurable]
  refine lintegral_congr fun w => ?_
  have hw : Measurable fun y => glue t b x σ (w, y) := hglue.comp measurable_prodMk_left
  rw [← lintegral_indicator_one hB, lintegral_map (measurable_one.indicator hB) hw]

/-- Decomposition of the law of the tree at its first split: with probability `(1 + t - b)⁻¹` the
root does not split before `t`, and otherwise the first split has density `(1 + t - b)⁻¹` on
`(b, t]` and is followed by two independent trees that start at the position of the root. -/
theorem trajectoryLaw_univ_and_first_split (t : ℝ≥0) (b : ℝ) (ht : b ≤ t) (x : E) {B : Set Z}
    (hm : MeasurableSet B) :
    IsProbabilityMeasure (trajectoryLaw t b x) ∧
      trajectoryLaw t b x B = p t b * (N b t x B +
        ∫⁻ s in Set.Ioc b (t : ℝ), J b s (fun y => trajectoryLaw t s y ∗ trajectoryLaw t s y) x B) := by
  classical
  refine ⟨isProbabilityMeasure_trajectoryLaw t b x, ?_⟩
  set τ : ℝ≥0 := ((t : ℝ) - b).toNNReal with hτdef
  have hτ : (τ : ℝ) = (t : ℝ) - b := Real.coe_toNNReal _ (sub_nonneg.2 ht)
  set S : ℝ → ℝ := rateInverse (ancestralRate τ) with hS
  have hSm : Measurable S := measurable_rateInverse_ancestralRate τ
  let Q : Measure (U → ℝ) := Measure.infinitePi fun _ => expMeasure 1
  let R : Measure Wd := Measure.infinitePi fun _ => β d
  have hind : Measurable (B.indicator (1 : Z → ℝ≥0∞)) := measurable_one.indicator hm
  -- the trajectory as a function of the age of the root at its split
  let F : ℝ × C₀ × ((U → ℝ) × Wd) × ((U → ℝ) × Wd) → Z := fun p =>
    if (τ : ℝ) < p.1 then trajN b t x p.2.1 else glue t b x p.1 p.2
  have hF : Measurable F := Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((measurable_trajN_fixed b t x).comp (measurable_fst.comp measurable_snd))
    (measurable_glue t b x)
  let g : ℝ × C₀ × ((U → ℝ) × Wd) × ((U → ℝ) × Wd) → ℝ≥0∞ := fun p => B.indicator 1 (F p)
  have hg : Measurable g := hind.comp hF
  let h : ℝ → ℝ≥0∞ := fun σ => ∫⁻ q, g (σ, q) ∂((β d).prod ((Λ d).prod (Λ d)))
  have hh : Measurable h := hg.lintegral_prod_right'
  -- reduction to the law of the age of the root at its split
  have hred : trajectoryLaw t b x B = ∫⁻ σ, h σ ∂((expMeasure 1).map S) := by
    have hcQ := cones (expMeasure 1)
    have hcR := cones (β d)
    dsimp only at hcQ hcR
    have hmc : ∀ {A : Type} [MeasurableSpace A], Measurable fun z : U → A =>
        (z [], (fun u => z (false :: u)), (fun u => z (true :: u))) := by
      intro A _
      fun_prop
    let G : (ℝ × (U → ℝ) × (U → ℝ)) × (C₀ × Wd × Wd) → ℝ≥0∞ := fun r =>
      g (S r.1.1, r.2.1, (r.1.2.1, r.2.2.1), (r.1.2.2, r.2.2.2))
    have hG : Measurable G := hg.comp (by fun_prop)
    calc trajectoryLaw t b x B = ∫⁻ z, B.indicator 1 (traj t b x z) ∂(Q.prod R) := by
          change (Q.prod R).map (traj t b x) B = _
          rw [← lintegral_indicator_one hm, lintegral_map hind (measurable_traj t b x)]
      _ = ∫⁻ e, ∫⁻ w, B.indicator 1 (traj t b x (e, w)) ∂R ∂Q :=
          lintegral_prod _ (hind.comp (measurable_traj t b x)).aemeasurable
      _ = ∫⁻ e, ∫⁻ w, G ((e [], (fun u => e (false :: u)), (fun u => e (true :: u))),
            (w [], (fun u => w (false :: u)), (fun u => w (true :: u)))) ∂R ∂Q := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_clock_pos] with e he
          refine lintegral_congr fun w => ?_
          simp only [G, g, F]
          by_cases hs : (τ : ℝ) < S (e [])
          · rw [ite_eq_left hs, traj_root x w he (hτ.symm.trans_lt hs)]
          · rw [ite_eq_right hs, traj_split x w he rfl ((not_lt.1 hs).trans_eq hτ)]
            rfl
      _ = ∫⁻ e, ∫⁻ q, G ((e [], (fun u => e (false :: u)), (fun u => e (true :: u))), q)
            ∂((β d).prod (R.prod R)) ∂Q := by
          refine lintegral_congr fun e => ?_
          have hGe : Measurable fun q =>
              G ((e [], (fun u => e (false :: u)), (fun u => e (true :: u))), q) :=
            hG.comp measurable_prodMk_left
          rw [← hcR, lintegral_map hGe hmc]
      _ = ∫⁻ a, ∫⁻ q, G (a, q) ∂((β d).prod (R.prod R)) ∂((expMeasure 1).prod (Q.prod Q)) := by
          rw [← hcQ, lintegral_map hG.lintegral_prod_right' hmc]
      _ = ∫⁻ a, ∫⁻ p, ∫⁻ q, g (S a, q.1, (p.1, q.2.1), (p.2, q.2.2))
            ∂((β d).prod (R.prod R)) ∂(Q.prod Q) ∂(expMeasure 1) :=
          lintegral_prod _ hG.lintegral_prod_right'.aemeasurable
      _ = ∫⁻ a, h (S a) ∂(expMeasure 1) := by
          refine lintegral_congr fun a => ?_
          exact lintegral_rearrange Q R (β d) (g := fun q => g (S a, q))
            (hg.comp measurable_prodMk_left)
      _ = _ := (lintegral_map hh hSm).symm
  -- the two cases
  have hlate : ∀ σ ∈ Set.Ioi (τ : ℝ), h σ = N b t x B := by
    intro σ hσ
    have hm1 : Measurable fun q : C₀ × ((U → ℝ) × Wd) × ((U → ℝ) × Wd) =>
        B.indicator (1 : Z → ℝ≥0∞) (trajN b t x q.1) :=
      hind.comp ((measurable_trajN_fixed b t x).comp measurable_fst)
    simp only [h, g, F, ite_eq_left (Set.mem_Ioi.1 hσ)]
    rw [lintegral_prod _ hm1.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [N_eq_map_trajN, ← lintegral_indicator_one hm,
      lintegral_map hind (measurable_trajN_fixed b t x)]
  have hearly : ∀ σ ∈ Set.Ioc (0 : ℝ) τ,
      h σ = J b (b + σ) (fun y => trajectoryLaw t (b + σ) y ∗ trajectoryLaw t (b + σ) y) x B := by
    intro σ hσ
    rw [J_conv_eq t b x hm]
    simp only [h, g, F, ite_eq_right (not_lt.2 hσ.2)]
  obtain ⟨hd1, hd2⟩ := ClockChange.death τ
  have hzero : ((expMeasure 1).map S) (Set.Iic 0) = 0 := rho_Iic_zero τ
  have hp : ENNReal.ofReal (1 + (τ : ℝ))⁻¹ = p t b := by
    rw [p, hτ, add_sub_assoc]
  have hshift : ∫⁻ σ in Set.Ioc (0 : ℝ) τ,
      J b (b + σ) (fun y => trajectoryLaw t (b + σ) y ∗ trajectoryLaw t (b + σ) y) x B =
      ∫⁻ s in Set.Ioc b (t : ℝ), J b s (fun y => trajectoryLaw t s y ∗ trajectoryLaw t s y) x B := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_left_eq_self ((Set.Ioc b (t : ℝ)).indicator _) b]
    refine lintegral_congr fun σ => ?_
    have hiff : σ ∈ Set.Ioc (0 : ℝ) τ ↔ b + σ ∈ Set.Ioc b (t : ℝ) := by
      rw [Set.mem_Ioc, Set.mem_Ioc, hτ]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hσ : σ ∈ Set.Ioc (0 : ℝ) τ
    · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem (hiff.1 hσ)]
    · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem fun hh => hσ (hiff.2 hh)]
  rw [hred, ← lintegral_add_compl h (measurableSet_Iic (a := (0 : ℝ))),
    setLIntegral_measure_zero _ _ hzero, zero_add, Set.compl_Iic,
    ← Set.Ioc_union_Ioi_eq_Ioi τ.coe_nonneg,
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl),
    setLIntegral_congr_fun measurableSet_Ioi hlate, setLIntegral_const, hd2, hd1,
    lintegral_smul_measure, setLIntegral_congr_fun measurableSet_Ioc hearly, hshift, hp,
    smul_eq_mul, mul_add, mul_comm (N b t x B), add_comm]

end Kallenberg.Internal.ParticleSystems.TimedBirths
