/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.AtlasKernel
public import Kallenberg.Internal.StochasticGeometry.SpliceMartingale
-- `import all` for the private `comap_past_le`, `mem_iff_of_eqOn`
import all Kallenberg.Internal.StochasticGeometry.SpliceMartingale
import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! # Auxiliary results: Consistent stopped paths

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`: a
consistent sequence of stopped solutions of the martingale problem. The successive exit times are
functions `exit n` of the path, which only depend on the path up to these times. A sequence of paths
is built with the theorem of Ionescu-Tulcea: each path is continued after its last exit time by a
path of the kernel of `AtlasKernel.atlas`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal Topology Manifold BoundedContinuousFunction

universe u

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.PrefixChain

open SpliceMartingale StochasticEquations

/-! ### The successive exit times of a path -/

section Exit

variable {Z : Type*} [TopologicalSpace Z] {U : ℕ → Set Z} {i : Z → ℕ}

/-- The path `p` after the time `r`. -/
private def shift (r : ℝ≥0) (p : C(ℝ≥0, Z)) : C(ℝ≥0, Z) := ⟨fun t ↦ p (r + t), by fun_prop⟩

/-- The exit time, or `1` if it is smaller, from the set chosen for the initial point of the path.
-/
private noncomputable def first (U : ℕ → Set Z) (i : Z → ℕ) (q : C(ℝ≥0, Z)) : ℝ≥0 := cut (U (i (q 0))) 1 q

/-- The successive exit times: after the time `exit U i n p`, the next one is the exit time from the
set chosen for the position at that time. -/
private noncomputable def exit (U : ℕ → Set Z) (i : Z → ℕ) : ℕ → C(ℝ≥0, Z) → ℝ≥0
  | 0, _ => 0
  | n + 1, p => exit U i n p + first U i (shift (exit U i n p) p)

/-- The path stopped at the time `exit U i n p`. -/
private noncomputable def halt (U : ℕ → Set Z) (i : Z → ℕ) (n : ℕ) (p : C(ℝ≥0, Z)) : C(ℝ≥0, Z) := stoppedPath (exit U i n p) p

private lemma exit_succ (n : ℕ) (p : C(ℝ≥0, Z)) : exit U i (n + 1) p = exit U i n p + first U i (shift (exit U i n p) p) := rfl

private lemma halt_apply (n : ℕ) (p : C(ℝ≥0, Z)) (t : ℝ≥0) : halt U i n p t = p (min t (exit U i n p)) := rfl

private lemma exit_mono (p : C(ℝ≥0, Z)) : Monotone fun n ↦ exit U i n p := monotone_nat_of_le_succ fun _ ↦ le_self_add

private lemma first_congr (hU : ∀ n, IsOpen (U n)) {p q : C(ℝ≥0, Z)} (h : ∀ s ≤ first U i p, q s = p s) : first U i q = first U i p := by
  rw [first, first, h 0 zero_le]
  exact StoppedUniqueness.cut_congr (hU _) 1 h

/-- The exit times only depend on the path up to these times. -/
private lemma exit_congr (hU : ∀ n, IsOpen (U n)) (n : ℕ) {p q : C(ℝ≥0, Z)} (h : ∀ s ≤ exit U i n p, q s = p s) :
    exit U i n q = exit U i n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exit_succ] at h
    rw [exit_succ, exit_succ, ih fun s hs ↦ h s (hs.trans le_self_add)]
    congr 1
    exact first_congr hU fun _ hs ↦ h _ (add_le_add_right hs _)

private lemma exit_halt (hU : ∀ n, IsOpen (U n)) {m n : ℕ} (hmn : m ≤ n) (p : C(ℝ≥0, Z)) : exit U i m (halt U i n p) = exit U i m p :=
  exit_congr hU m fun _ hs ↦ congrArg p (min_eq_left (hs.trans (exit_mono p hmn)))

private lemma halt_halt (hU : ∀ n, IsOpen (U n)) {m n : ℕ} (hmn : m ≤ n) (p : C(ℝ≥0, Z)) : halt U i m (halt U i n p) = halt U i m p := by
  ext1 t
  rw [halt_apply, halt_apply, halt_apply, exit_halt hU hmn, min_assoc, min_eq_left (exit_mono p hmn)]

/-- The exit times of a joined path. -/
private lemma exit_join (hU : ∀ n, IsOpen (U n)) (n : ℕ) (p q : C(ℝ≥0, Z)) : exit U i n (join (exit U i n p) p q) = exit U i n p :=
  exit_congr hU n fun _ hs ↦ join_apply_of_le p q hs

private lemma exit_succ_join (hU : ∀ n, IsOpen (U n)) (n : ℕ) (p q : C(ℝ≥0, Z)) (h : q 0 = p (exit U i n p)) :
    exit U i (n + 1) (join (exit U i n p) p q) = exit U i n p + first U i q := by
  rw [exit_succ, exit_join hU]
  congr 2
  ext1 t
  exact join_apply_add _ t p q h

private lemma halt_join (hU : ∀ n, IsOpen (U n)) (n : ℕ) (p q : C(ℝ≥0, Z)) (hp : halt U i n p = p) :
    halt U i n (join (exit U i n p) p q) = p := by
  ext1 t
  rw [halt_apply, exit_join hU, join_apply_of_le p q (min_le_right _ _)]
  exact DFunLike.congr_fun hp t

/-- A path continued by a stopped path is stopped at the next exit time. -/
private lemma halt_succ_join (hU : ∀ n, IsOpen (U n)) (n : ℕ) (p q : C(ℝ≥0, Z)) (h : q 0 = p (exit U i n p))
    (hq : stop (U (i (q 0))) 1 q = q) : halt U i (n + 1) (join (exit U i n p) p q) = join (exit U i n p) p q := by
  ext1 t
  rw [halt_apply, exit_succ_join hU n p q h]
  rcases le_total t (exit U i n p) with ht | ht
  · rw [min_eq_left (ht.trans le_self_add)]
  · obtain ⟨v, rfl⟩ := exists_add_of_le ht
    rw [← add_min, join_apply_add _ _ p q h, join_apply_add _ _ p q h]
    exact DFunLike.congr_fun hq v

/-- At an exit time that comes before one unit of time has passed, the path is outside the chosen
set. -/
private lemma notMem_of_first_lt (hU : ∀ n, IsOpen (U n)) (n : ℕ) (p : C(ℝ≥0, Z)) (h : exit U i (n + 1) p < exit U i n p + 1) :
    p (exit U i (n + 1) p) ∉ U (i (p (exit U i n p))) := by
  rw [exit_succ] at h ⊢
  have h1 : first U i (shift (exit U i n p) p) < 1 := lt_of_add_lt_add_left h
  rcases (cut_le_iff (hU _) 1 _ (shift (exit U i n p) p)).1 le_rfl with h2 | ⟨s, hs, h2⟩
  · exact absurd h1 (not_lt.2 h2)
  · have h3 : shift (exit U i n p) p 0 = p (exit U i n p) := congrArg p (add_zero _)
    have h4 : first U i (shift (exit U i n p) p) = s := ((cut_le_iff (hU _) 1 _ _).2 (.inr ⟨s, le_rfl, h2⟩)).antisymm hs
    rw [h3] at h2
    rwa [h4]

/-- The exit time is positive if the path starts in the chosen set. -/
private lemma exit_lt_succ (hU : ∀ n, IsOpen (U n)) (n : ℕ) (p : C(ℝ≥0, Z)) (h : p (exit U i n p) ∈ U (i (p (exit U i n p)))) :
    exit U i n p < exit U i (n + 1) p := by
  rw [exit_succ]
  refine lt_add_of_pos_right _ (pos_iff_ne_zero.2 fun h0 ↦ ?_)
  have h3 : shift (exit U i n p) p 0 = p (exit U i n p) := congrArg p (add_zero _)
  rcases (cut_le_iff (hU _) 1 0 (shift (exit U i n p) p)).1 h0.le with h2 | ⟨s, hs, h2⟩
  · exact absurd h2 (by simp)
  · rw [nonpos_iff_eq_zero.1 hs, h3] at h2
    exact h2 h

/-- If the times increase to a finite limit, the positions at these times do not converge to a point
with a neighbourhood that is contained in the sets chosen for all its points. -/
private lemma not_tendsto (hU : ∀ n, IsOpen (U n)) {y : Z} {W : Set Z} (hW : W ∈ 𝓝 y) (hWU : ∀ z ∈ W, W ⊆ U (i z)) (Y : ℕ → C(ℝ≥0, Z))
    (hY : ∀ m n, m ≤ n → Y m = halt U i m (Y n)) {l : ℝ≥0} (hl : Tendsto (fun n ↦ exit U i n (Y n)) atTop (𝓝 l)) :
    ¬ Tendsto (fun n ↦ Y n (exit U i n (Y n))) atTop (𝓝 y) := by
  intro hy
  have h1 : ∀ᶠ n in atTop, Y n (exit U i n (Y n)) ∈ W := hy hW
  have h2 : ∀ᶠ n in atTop, exit U i (n + 1) (Y (n + 1)) < exit U i n (Y n) + 1 :=
    ((tendsto_add_atTop_iff_nat (f := fun n ↦ exit U i n (Y n)) 1).2 hl).eventually_lt (hl.add_const 1) (lt_add_of_pos_right l one_pos)
  obtain ⟨n, h3, h4, h5⟩ := (h1.and (((tendsto_add_atTop_nat 1).eventually h1).and h2)).exists
  have h6 : exit U i n (Y n) = exit U i n (Y (n + 1)) := by rw [hY n (n + 1) n.le_succ, exit_halt hU le_rfl]
  have h7 : Y n (exit U i n (Y n)) = Y (n + 1) (exit U i n (Y (n + 1))) := by
    rw [h6]
    conv_lhs => rw [hY n (n + 1) n.le_succ]
    rw [halt_apply, min_self]
  rw [h6] at h5
  rw [h7] at h3
  exact notMem_of_first_lt hU n _ h5 (hWU _ h3 h4)

end Exit

/-! ### Measurability -/

section Measurability

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [PolishSpace Z] {U : ℕ → Set Z} {i : Z → ℕ}

private lemma measurable_first (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) : Measurable (first U i) := by
  have h1 (m : ℕ) : Measurable (cut (U m) 1) := measurable_of_Iic fun t ↦ by
    have h3 := (evalFiltration Z).le t _ ((cut_stop (U m) (hU m) 1).1 t)
    simp only [WithTop.coe_le_coe] at h3
    exact h3
  exact (measurable_from_prod_countable_right (f := fun x : ℕ × C(ℝ≥0, Z) ↦ cut (U x.1) 1 x.2) h1).comp
    ((hi.comp (measurable_eval 0)).prodMk measurable_id)

private lemma measurable_exit (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (n : ℕ) : Measurable (exit U i n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h1 : Measurable fun x : ℝ≥0 × C(ℝ≥0, Z) ↦ shift x.1 x.2 := measurable_iff_eval.2 fun t ↦ by
      refine Continuous.measurable ?_
      change Continuous fun x : ℝ≥0 × C(ℝ≥0, Z) ↦ x.2 (x.1 + t)
      fun_prop
    exact ih.add ((measurable_first hU hi).comp (h1.comp (ih.prodMk measurable_id)))

private lemma measurable_halt (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (n : ℕ) : Measurable (halt U i n) :=
  continuous_stoppedPath.measurable.comp ((measurable_exit hU hi n).prodMk measurable_id)

/-- The position at an exit time. -/
private lemma measurable_exit_position (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (n : ℕ) : Measurable fun p : C(ℝ≥0, Z) ↦ p (exit U i n p) := by
  have h1 : Measurable fun x : ℝ≥0 × C(ℝ≥0, Z) ↦ x.2 x.1 := by
    refine Continuous.measurable ?_
    fun_prop
  exact h1.comp ((measurable_exit hU hi n).prodMk measurable_id)

/-- The exit times are stopping times of the raw filtration of the evaluations. -/
private lemma isStoppingTime_exit (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (n : ℕ) :
    IsStoppingTime (evalFiltration Z) fun p ↦ (exit U i n p : WithTop ℝ≥0) := by
  intro t
  have h1 : {p : C(ℝ≥0, Z) | (exit U i n p : WithTop ℝ≥0) ≤ t} = stoppedPath t ⁻¹' {p | exit U i n p ≤ t} := by
    ext p
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, Set.mem_preimage]
    constructor
    · intro h
      rwa [exit_congr hU n (p := p) (q := stoppedPath t p) fun s hs ↦ by rw [stoppedPath_apply, min_eq_left (hs.trans h)]]
    · intro h
      rwa [exit_congr hU n (p := stoppedPath t p) (q := p) fun s hs ↦ by rw [stoppedPath_apply, min_eq_left (hs.trans h)]]
  rw [h1]
  exact measurable_stoppedPath t (measurableSet_le (measurable_exit hU hi n) measurable_const)

omit [MeasurableSpace Z] [BorelSpace Z] [PolishSpace Z] in
/-- The stopped process at a finite time. -/
private lemma stoppedProcess_coe {β : Type*} (M : ℝ≥0 → C(ℝ≥0, Z) → β) (r : C(ℝ≥0, Z) → ℝ≥0) :
    stoppedProcess M (fun p ↦ (r p : WithTop ℝ≥0)) = fun t p ↦ M (min t (r p)) p := by
  funext t p
  simp only [stoppedProcess, ← WithTop.coe_min, StochasticCalculus.WithTop.untopA_coe_nnreal]

/-- The past of a stopped path only depends on the past of the path. -/
private lemma measurable_halt_past (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (n : ℕ) (t : ℝ≥0) :
    Measurable[evalFiltration Z t, evalFiltration Z t] (halt U i n) := by
  refine measurable_iff_comap_le.2 (comap_past_le fun s hs ↦ ?_)
  have h1 : StronglyAdapted (evalFiltration Z) fun s (p : C(ℝ≥0, Z)) ↦ p s := fun s ↦
    (measurable_iff_comap_le.2 (comap_eval_le s)).stronglyMeasurable
  have h2 := h1.stoppedProcess (fun p ↦ p.continuous) (isStoppingTime_exit hU hi n) s
  rw [stoppedProcess_coe] at h2
  exact h2.measurable.mono ((evalFiltration Z).mono hs) le_rfl

private lemma stronglyAdapted_J_exit (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (f g : Z →ᵇ ℝ) (n : ℕ) :
    StronglyAdapted (evalFiltration Z) fun t p ↦ J f g (min t (exit U i n p)) p := by
  rw [← stoppedProcess_coe]
  exact (stronglyAdapted_J f g).stoppedProcess (continuous_J f g) (isStoppingTime_exit hU hi n)

omit [MeasurableSpace Z] [BorelSpace Z] [PolishSpace Z] in
/-- The first exit time is the first of the successive exit times. -/
private lemma exit_one (p : C(ℝ≥0, Z)) : exit U i 1 p = first U i p := by
  rw [exit_succ]
  have h1 : shift (exit U i 0 p) p = p := by
    ext1 t
    exact congrArg p (zero_add t)
  rw [h1]
  exact zero_add _

omit [MeasurableSpace Z] [BorelSpace Z] [PolishSpace Z] in
/-- The paths that stay in an open set form a measurable set. -/
private lemma measurableSet_forall_mem {V : Set Z} (hV : IsOpen V) : MeasurableSet {p : C(ℝ≥0, Z) | ∀ t, p t ∈ V} := by
  have h1 : {p : C(ℝ≥0, Z) | ∀ t, p t ∈ V} = ⋂ n : ℕ, {p : C(ℝ≥0, Z) | Set.MapsTo p (Set.Icc 0 (n : ℝ≥0)) V} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h n t _ ↦ h t, fun h t ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact h n ⟨zero_le, hn⟩
  rw [h1]
  exact .iInter fun n ↦ (isOpen_setOfPred_mapsTo isCompact_Icc hV).measurableSet

end Measurability

/-! ### The chain of stopped paths -/

section Chain

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [PolishSpace Z] {U : ℕ → Set Z} {i : Z → ℕ}

/-- The law of the next segment, given the path up to the exit time `exit U i n`. -/
private noncomputable def segment (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (k : Kernel Z C(ℝ≥0, Z)) (n : ℕ) : Kernel C(ℝ≥0, Z) C(ℝ≥0, Z) :=
  k.comap _ (measurable_exit_position hU hi n)

/-- The law of the continued path, given the path up to the exit time `exit U i n`. -/
private noncomputable def step (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (k : Kernel Z C(ℝ≥0, Z)) (n : ℕ) : Kernel C(ℝ≥0, Z) C(ℝ≥0, Z) :=
  (Kernel.id ×ₖ segment hU hi k n).map fun x ↦ join (exit U i n x.1) x.1 x.2

/-- The transition kernels of the chain. -/
private noncomputable def link (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (k : Kernel Z C(ℝ≥0, Z)) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, C(ℝ≥0, Z)) C(ℝ≥0, Z) :=
  (step hU hi k n).comap (fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

private lemma measurable_continue (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (n : ℕ) :
    Measurable fun x : C(ℝ≥0, Z) × C(ℝ≥0, Z) ↦ join (exit U i n x.1) x.1 x.2 :=
  measurable_join.comp (((measurable_exit hU hi n).comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd))

private instance isMarkovKernel_segment (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (k : Kernel Z C(ℝ≥0, Z)) [IsMarkovKernel k] (n : ℕ) :
    IsMarkovKernel (segment hU hi k n) := by
  rw [segment]
  infer_instance

private instance isMarkovKernel_step (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (k : Kernel Z C(ℝ≥0, Z)) [IsMarkovKernel k] (n : ℕ) :
    IsMarkovKernel (step hU hi k n) :=
  Kernel.IsMarkovKernel.map _ (measurable_continue hU hi n)

private instance isMarkovKernel_link (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (k : Kernel Z C(ℝ≥0, Z)) [IsMarkovKernel k] (n : ℕ) :
    IsMarkovKernel (link hU hi k n) := by
  rw [link]
  infer_instance

/-- The law of the chain that starts from the constant path `z`. -/
private noncomputable def chain (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (k : Kernel Z C(ℝ≥0, Z)) [IsMarkovKernel k] (z : Z) :
    Measure (ℕ → C(ℝ≥0, Z)) :=
  Kernel.trajMeasure (X := fun _ ↦ C(ℝ≥0, Z)) (Measure.dirac (ContinuousMap.const _ z)) (link hU hi k)

private instance isProbabilityMeasure_chain (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (k : Kernel Z C(ℝ≥0, Z)) [IsMarkovKernel k] (z : Z) :
    IsProbabilityMeasure (chain hU hi k z) := by
  rw [chain]
  infer_instance

variable (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) (k : Kernel Z C(ℝ≥0, Z)) [IsMarkovKernel k] (z : Z)

/-- An almost sure property of the continued path. -/
private lemma ae_step {n : ℕ} {p : C(ℝ≥0, Z)} {Q : C(ℝ≥0, Z) → Prop} (hQ : MeasurableSet {q | Q q})
    (h : ∀ᵐ q ∂k (p (exit U i n p)), Q (join (exit U i n p) p q)) : ∀ᵐ q ∂step hU hi k n p, Q q := by
  have h1 : step hU hi k n p = (k (p (exit U i n p))).map fun q ↦ join (exit U i n p) p q := by
    rw [step, Kernel.map_apply _ (measurable_continue hU hi n), Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map (measurable_continue hU hi n) measurable_prodMk_left]
    rfl
  rw [h1]
  exact (ae_map_iff ((measurable_continue hU hi n).comp measurable_prodMk_left).aemeasurable hQ).2 h

/-- The joint law of a path and of the past of the chain. -/
private lemma map_past (n : ℕ) : (chain hU hi k z).map (Preorder.frestrictLe n) ⊗ₘ link hU hi k n =
    (chain hU hi k z).map fun x ↦ (Preorder.frestrictLe n x, x (n + 1)) :=
  Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

/-- The chain starts from the constant path. -/
private lemma map_zero : (chain hU hi k z).map (fun x ↦ x 0) = Measure.dirac (ContinuousMap.const _ z) := by
  have h1 : (chain hU hi k z).map (Preorder.frestrictLe 0) =
      (Measure.dirac (ContinuousMap.const ℝ≥0 z)).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ C(ℝ≥0, Z))).symm := by
    rw [chain, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have h2 := congrArg (Measure.map fun x : Finset.Iic 0 → C(ℝ≥0, Z) ↦ x ⟨0, Finset.mem_Iic.2 le_rfl⟩) h1
  rw [Measure.map_map (measurable_pi_apply _) (by fun_prop), Measure.map_map (measurable_pi_apply _) (MeasurableEquiv.measurable _)] at h2
  exact h2.trans Measure.map_id

/-- The law of the continued path. -/
private lemma map_succ (n : ℕ) : (chain hU hi k z).map (fun x ↦ x (n + 1)) =
    ((chain hU hi k z).map (fun x ↦ x n) ⊗ₘ segment hU hi k n).map fun x ↦ join (exit U i n x.1) x.1 x.2 := by
  have h1 := congrArg Measure.snd (map_past hU hi k z n)
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd (by fun_prop)] at h1
  rw [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ (measurable_continue hU hi n)]
  have h2 : (chain hU hi k z).map (fun x ↦ x n) = ((chain hU hi k z).map (Preorder.frestrictLe n)).map
      fun x : Finset.Iic n → C(ℝ≥0, Z) ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩ := by
    rw [Measure.map_map (measurable_pi_apply _) (by fun_prop)]
    rfl
  rw [h2, Measure.bind_map (measurable_pi_apply _).aemeasurable (Kernel.aemeasurable _)]
  exact h1.symm

variable {V : Set Z} {hU hi k z}

/-- Almost surely, the `n`-th path of the chain is stopped at its `n`-th exit time and stays in `V`.
-/
private lemma ae_good (hV : IsOpen V) (hz : z ∈ V)
    (hk : ∀ x ∈ V, ∀ᵐ p ∂k x, p 0 = x ∧ stop (U (i x)) 1 p = p ∧ ∀ t, p t ∈ V) (n : ℕ) :
    ∀ᵐ p ∂(chain hU hi k z).map (fun x ↦ x n), halt U i n p = p ∧ ∀ t, p t ∈ V := by
  have hm (n : ℕ) : MeasurableSet {p : C(ℝ≥0, Z) | halt U i n p = p ∧ ∀ t, p t ∈ V} :=
    (measurableSet_eq_fun (measurable_halt hU hi n) measurable_id).inter (measurableSet_forall_mem hV)
  induction n with
  | zero =>
    rw [map_zero]
    exact (ae_dirac_iff (hm 0)).2 ⟨rfl, fun _ ↦ hz⟩
  | succ n ih =>
    rw [map_succ]
    refine (ae_map_iff (measurable_continue hU hi n).aemeasurable (hm (n + 1))).2
      ((Measure.ae_compProd_iff (measurable_continue hU hi n (hm (n + 1)))).2 ?_)
    filter_upwards [ih] with p hp
    filter_upwards [hk _ (hp.2 (exit U i n p))] with q hq
    refine ⟨halt_succ_join hU n p q hq.1 (by rw [hq.1]; exact hq.2.1), fun t ↦ ?_⟩
    rw [join_apply _ _ _ _ hq.1]
    split_ifs
    exacts [hp.2 _, hq.2.2 _]

/-- Almost surely, every path of the chain is the next one, stopped. -/
private lemma ae_halt_succ (hV : IsOpen V) (hz : z ∈ V)
    (hk : ∀ x ∈ V, ∀ᵐ p ∂k x, p 0 = x ∧ stop (U (i x)) 1 p = p ∧ ∀ t, p t ∈ V) (n : ℕ) :
    ∀ᵐ x ∂chain hU hi k z, x n = halt U i n (x (n + 1)) := by
  let e : (Finset.Iic n → C(ℝ≥0, Z)) → C(ℝ≥0, Z) := fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩
  have he : Measurable e := measurable_pi_apply _
  have hr : Measurable (Preorder.frestrictLe (π := fun _ ↦ C(ℝ≥0, Z)) n) := by fun_prop
  have h1 : MeasurableSet {y : (Finset.Iic n → C(ℝ≥0, Z)) × C(ℝ≥0, Z) | e y.1 = halt U i n y.2} :=
    measurableSet_eq_fun (he.comp measurable_fst) ((measurable_halt hU hi n).comp measurable_snd)
  have h2 : ∀ᵐ y ∂(chain hU hi k z).map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))), e y.1 = halt U i n y.2 := by
    rw [← map_past]
    refine (Measure.ae_compProd_iff h1).2 ?_
    have h3 : ∀ᵐ x ∂chain hU hi k z, halt U i n (x n) = x n :=
      (ae_of_ae_map (measurable_pi_apply n).aemeasurable (ae_good hV hz hk n)).mono fun _ h ↦ h.1
    have h4 : ∀ᵐ y ∂(chain hU hi k z).map (Preorder.frestrictLe n), halt U i n (e y) = e y :=
      (ae_map_iff hr.aemeasurable (measurableSet_eq_fun ((measurable_halt hU hi n).comp he) he)).2 h3
    filter_upwards [h4] with y hy
    exact ae_step hU hi k (measurableSet_eq_fun measurable_const (measurable_halt hU hi n))
      (.of_forall fun q ↦ (halt_join hU n (e y) q hy).symm)
  exact ae_of_ae_map (by fun_prop) h2

/-- Almost surely, the paths of the chain are consistent. -/
private lemma ae_consistent (hV : IsOpen V) (hz : z ∈ V)
    (hk : ∀ x ∈ V, ∀ᵐ p ∂k x, p 0 = x ∧ stop (U (i x)) 1 p = p ∧ ∀ t, p t ∈ V) :
    ∀ᵐ x ∂chain hU hi k z, (∀ m n, m ≤ n → x m = halt U i m (x n)) ∧ (∀ n t, x n t ∈ V) ∧ ∀ n, x n 0 = z := by
  have h0 : ∀ᵐ x ∂chain hU hi k z, x 0 = ContinuousMap.const _ z := by
    refine ae_of_ae_map (f := fun x : ℕ → C(ℝ≥0, Z) ↦ x 0) (p := fun p ↦ p = ContinuousMap.const _ z) (measurable_pi_apply 0).aemeasurable ?_
    rw [map_zero]
    exact (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).2 rfl
  have h1 : ∀ᵐ x ∂chain hU hi k z, ∀ n, halt U i n (x n) = x n ∧ ∀ t, x n t ∈ V :=
    ae_all_iff.2 fun n ↦ ae_of_ae_map (measurable_pi_apply n).aemeasurable (ae_good hV hz hk n)
  filter_upwards [h0, h1, ae_all_iff.2 (ae_halt_succ hV hz hk)] with x h0 h1 h2
  have h3 (m n : ℕ) (hmn : m ≤ n) : x m = halt U i m (x n) := by
    induction n, hmn using Nat.le_induction with
    | base => exact (h1 m).1.symm
    | succ n hmn ih => rw [ih, h2 n, halt_halt hU hmn]
  refine ⟨h3, fun n ↦ (h1 n).2, fun n ↦ ?_⟩
  have h4 := DFunLike.congr_fun (h3 0 n (Nat.zero_le n)) 0
  rw [h0, halt_apply, min_eq_left zero_le] at h4
  exact h4.symm

/-- The martingale property of the law of the `n`-th path. -/
private lemma martingale_marginal (hV : IsOpen V) (hz : z ∈ V)
    (hk : ∀ x ∈ V, ∀ᵐ p ∂k x, p 0 = x ∧ stop (U (i x)) 1 p = p ∧ ∀ t, p t ∈ V) (f g : Z →ᵇ ℝ)
    (hM : ∀ x ∈ V, Martingale (fun t p ↦ J f g (min t (cut (U (i x)) 1 p)) p) (evalFiltration Z) (k x)) (n : ℕ) :
    Martingale (fun t p ↦ J f g (min t (exit U i n p)) p) (evalFiltration Z) ((chain hU hi k z).map fun x ↦ x n) := by
  induction n with
  | zero =>
    have h1 : (fun t p ↦ J f g (min t (exit U i 0 p)) p) = (0 : ℝ≥0 → C(ℝ≥0, Z) → ℝ) := by
      funext t p
      rw [show exit U i 0 p = 0 from rfl, min_eq_right zero_le, J_zero]
      rfl
    rw [h1]
    exact martingale_zero _ _ _
  | succ n ih =>
    have hP : IsProbabilityMeasure ((chain hU hi k z).map fun x ↦ x n) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply n).aemeasurable).2 inferInstance
    rw [map_succ, ← stoppedProcess_coe]
    refine splice f g _ (exit U i n) (isStoppingTime_exit hU hi n) (segment hU hi k n) (fun q ↦ (first U i q : WithTop ℝ≥0)) _
      (isStoppingTime_exit hU hi (n + 1)) ih ?_
    filter_upwards [ae_good hV hz hk n] with p hp
    have hx := hp.2 (exit U i n p)
    refine ⟨?_, ?_⟩
    · rw [stoppedProcess_coe]
      have h1 := stronglyAdapted_J_exit hU hi f g 1
      simp only [exit_one] at h1
      refine (hM _ hx).congr h1 fun t ↦ ?_
      filter_upwards [hk _ hx] with q hq
      rw [first, hq.1]
    · filter_upwards [hk _ hx] with q hq
      exact ⟨hq.1, by rw [exit_succ_join hU n p q hq.1, WithTop.coe_add]⟩

end Chain

/-! ### The common past of the paths -/

section Past

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [PolishSpace Z] {U : ℕ → Set Z} {i : Z → ℕ}

omit [PolishSpace Z] in
variable (Z) in
/-- The filtration generated by all paths of a sequence. -/
private def past : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(ℝ≥0, Z))) where
  seq t := ⨆ n, (evalFiltration Z t).comap fun x : ℕ → C(ℝ≥0, Z) ↦ x n
  mono' _ _ hst := iSup_mono fun _ ↦ MeasurableSpace.comap_mono ((evalFiltration Z).mono hst)
  le' t := iSup_le fun n ↦ (MeasurableSpace.comap_mono ((evalFiltration Z).le t)).trans (measurable_pi_apply n).comap_le

omit [PolishSpace Z] in
private lemma measurable_past (n : ℕ) (t : ℝ≥0) : Measurable[past Z t, evalFiltration Z t] fun x : ℕ → C(ℝ≥0, Z) ↦ x n :=
  measurable_iff_comap_le.2 (le_iSup (fun n ↦ (evalFiltration Z t).comap fun x : ℕ → C(ℝ≥0, Z) ↦ x n) n)

/-- Before the `n`-th exit time, an event of the common past is an event of the past of the `n`-th
path. -/
private lemma exists_past (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) {P : Measure (ℕ → C(ℝ≥0, Z))}
    (hP : ∀ᵐ x ∂P, ∀ m n, m ≤ n → x m = halt U i m (x n)) (n : ℕ) (s : ℝ≥0) {A : Set (ℕ → C(ℝ≥0, Z))} (hA : MeasurableSet[past Z s] A) :
    ∃ B, MeasurableSet[evalFiltration Z s] B ∧ ∀ᵐ x ∂P, s < exit U i n (x n) → (x ∈ A ↔ x n ∈ B) := by
  let G : MeasurableSpace (ℕ → C(ℝ≥0, Z)) :=
    { MeasurableSet' := fun A ↦ ∃ B, MeasurableSet[evalFiltration Z s] B ∧ ∀ᵐ x ∂P, s < exit U i n (x n) → (x ∈ A ↔ x n ∈ B)
      measurableSet_empty := ⟨∅, @MeasurableSet.empty _ (evalFiltration Z s), .of_forall fun _ _ ↦ Iff.rfl⟩
      measurableSet_compl := fun A ⟨B, hB, h⟩ ↦ ⟨Bᶜ, hB.compl, h.mono fun _ hx hs ↦ not_congr (hx hs)⟩
      measurableSet_iUnion := fun A h ↦ by
        choose B hB h using h
        refine ⟨⋃ j, B j, .iUnion hB, (ae_all_iff.2 h).mono fun x hx hs ↦ ?_⟩
        simp only [Set.mem_iUnion]
        exact exists_congr fun j ↦ hx j hs }
  have h1 : past Z s ≤ G := by
    refine iSup_le fun j ↦ ?_
    rintro _ ⟨B, hB, rfl⟩
    rcases le_total j n with hj | hj
    · refine ⟨halt U i j ⁻¹' B, measurable_halt_past hU hi j s hB, hP.mono fun x hx _ ↦ ?_⟩
      rw [Set.mem_preimage, Set.mem_preimage, ← hx j n hj]
    · refine ⟨B, hB, hP.mono fun x hx hs ↦ mem_iff_of_eqOn hB fun u hu ↦ ?_⟩
      have h2 : exit U i n (x n) = exit U i n (x j) := by rw [hx n j hj, exit_halt hU le_rfl]
      rw [hx n j hj, halt_apply, min_eq_left]
      rw [h2] at hs
      exact hu.trans hs.le
  exact h1 _ hA

/-- If the paths are consistent and the martingale property holds for the law of the `n`-th path, it
holds for the common past of all paths. -/
private lemma martingale_past (hU : ∀ n, IsOpen (U n)) (hi : Measurable i) {P : Measure (ℕ → C(ℝ≥0, Z))} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, ∀ m n, m ≤ n → x m = halt U i m (x n)) (f g : Z →ᵇ ℝ) (n : ℕ)
    (hM : Martingale (fun t p ↦ J f g (min t (exit U i n p)) p) (evalFiltration Z) (P.map fun x ↦ x n)) :
    Martingale (fun t x ↦ J f g (min t (exit U i n (x n))) (x n)) (past Z) P := by
  have hn : Measurable fun x : ℕ → C(ℝ≥0, Z) ↦ x n := measurable_pi_apply n
  have hint (t : ℝ≥0) : Integrable (fun x : ℕ → C(ℝ≥0, Z) ↦ J f g (min t (exit U i n (x n))) (x n)) P :=
    (hM.integrable t).comp_measurable hn
  refine (Internal.BrownianCalculus.martingale_iff_setIntegral_eq
    (fun t ↦ (stronglyAdapted_J_exit hU hi f g n t).comp_measurable (measurable_past n t)) hint).2 fun s t hst A hA ↦ ?_
  obtain ⟨B, hB, hAB⟩ := exists_past hU hi hP n s hA
  have hA' : MeasurableSet A := (past Z).le s _ hA
  have hE : MeasurableSet[evalFiltration Z s] (B ∩ {p | s < exit U i n p}) := by
    refine hB.inter ?_
    have h1 := (isStoppingTime_exit hU hi n s).compl
    have h2 : {p | s < exit U i n p} = {p | (exit U i n p : WithTop ℝ≥0) ≤ s}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, WithTop.coe_le_coe, not_le]
    rwa [h2]
  have hE' := (evalFiltration Z).le s _ hE
  let D : C(ℝ≥0, Z) → ℝ := fun p ↦ J f g (min t (exit U i n p)) p - J f g (min s (exit U i n p)) p
  have hD : Integrable D (P.map fun x ↦ x n) := (hM.integrable t).sub (hM.integrable s)
  have h1 : A.indicator (fun x ↦ D (x n)) =ᵐ[P] ((fun x : ℕ → C(ℝ≥0, Z) ↦ x n) ⁻¹' (B ∩ {p | s < exit U i n p})).indicator fun x ↦ D (x n) := by
    classical
    filter_upwards [hAB] with x hx
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rcases lt_or_ge s (exit U i n (x n)) with hs | hs
    · simp only [hx hs, hs, and_true]
    · have h2 : D (x n) = 0 := by
        change J f g (min t (exit U i n (x n))) (x n) - J f g (min s (exit U i n (x n))) (x n) = 0
        rw [min_eq_right hs, min_eq_right (hs.trans hst), sub_self]
      simp only [h2, ite_self]
  have h2 : ∫ x in A, D (x n) ∂P = 0 := by
    rw [← integral_indicator hA', integral_congr_ae h1, integral_indicator (hn hE'),
      ← setIntegral_map hE' hD.aestronglyMeasurable hn.aemeasurable, integral_sub (hM.integrable t).integrableOn (hM.integrable s).integrableOn,
      hM.setIntegral_eq hst hE, sub_self]
  have h3 : ∫ x in A, D (x n) ∂P =
      ∫ x in A, J f g (min t (exit U i n (x n))) (x n) ∂P - ∫ x in A, J f g (min s (exit U i n (x n))) (x n) ∂P :=
    integral_sub (hint t).integrableOn (hint s).integrableOn
  exact (sub_eq_zero.1 (h3.symm.trans h2)).symm

end Past

/-! ### The consistent stopped solutions -/

section Build

open CompactOperator DenseJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [MeasurableSpace S] [BorelSpace S] in
/-- For every point `x` there are, on one filtered probability space, continuous paths `Y n` in `S`
that start from `x`, and strictly increasing stopping times `r n`, such that `Y n` solves the
martingale problem of the operator `f ↦ ½ c(∇f) + df(a)` up to the time `r n`, and `Y m` is the path
`Y n` stopped at the time `r m` for `m ≤ n`. If the times `r n` have a finite limit, the points
`Y n (r n)` do not converge in `S`. -/
theorem build (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) (x : S) :
    ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (Y : ℕ → Ω → C(ℝ≥0, OnePoint S)) (r : ℕ → Ω → ℝ≥0),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧
      (∀ n, Adapted 𝓕 (fun t ω ↦ Y n ω t) ∧ IsStoppingTime 𝓕 (fun ω ↦ (r n ω : WithTop ℝ≥0)) ∧
        ∀ f : C^∞⟮I, S; ℝ⟯, HasCompactSupport f → Martingale (fun t ω ↦ inc f (op D a c f) (min t (r n ω)) (Y n ω)) 𝓕 P) ∧
      ∀ᵐ ω ∂P, StrictMono (fun n ↦ r n ω) ∧ (∀ n, Y n ω 0 = ↑x ∧ ∀ t, Y n ω t ≠ OnePoint.infty) ∧
        (∀ i j, i ≤ j → ∀ t, Y i ω t = Y j ω (min t (r i ω))) ∧
        (∀ l : ℝ≥0, Tendsto (fun n ↦ r n ω) atTop (𝓝 l) → ∀ y : S, ¬ Tendsto (fun n ↦ Y n ω (r n ω)) atTop (𝓝 ↑y)) := by
  have hne : Nonempty S := ⟨x⟩
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  obtain ⟨U, i, k, hi, hk, hU', hW, hx⟩ := AtlasKernel.atlas D a c hc hn
  have hU (n : ℕ) : IsOpen (U n) := (hU' n).1
  let V : Set (OnePoint S) := {OnePoint.infty}ᶜ
  have hV : IsOpen V := isClosed_singleton.isOpen_compl
  have hxV : (x : OnePoint S) ∈ V := OnePoint.coe_ne_infty x
  have hV' {y : OnePoint S} (hy : y ∈ V) : ∃ z : S, ↑z = y := OnePoint.ne_infty_iff_exists.1 hy
  have hkV : ∀ y ∈ V, ∀ᵐ p ∂k y, p 0 = y ∧ stop (U (i y)) 1 p = p ∧ ∀ t, p t ∈ V := by
    intro y hy
    obtain ⟨z, rfl⟩ := hV' hy
    exact (hx z).2.mono fun p hp ↦ ⟨hp.1, hp.2.1, fun t h ↦ (hU' (i z)).2 (h ▸ hp.2.2 t)⟩
  let P := chain hU hi k (x : OnePoint S)
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_chain hU hi k _
  have hcons : ∀ᵐ ω ∂P, (∀ m n, m ≤ n → ω m = halt U i m (ω n)) ∧ (∀ n t, ω n t ∈ V) ∧ ∀ n, ω n 0 = ↑x := ae_consistent hV hxV hkV
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Kallenberg.augmentation_isLeast (past (OnePoint S)) P
  refine ⟨NullMeasurableSpace (ℕ → C(ℝ≥0, OnePoint S)) P, inferInstance, P.completion, (past (OnePoint S)).augmentation P, fun n ω ↦ ω n,
    fun n ω ↦ exit U i n (ω n), Internal.BrownianCalculus.isProbabilityMeasure_completion P, h1, h2, fun n ↦ ⟨fun t ↦ ?_, fun t ↦ ?_, fun f hf ↦ ?_⟩, ?_⟩
  · have h4 : Measurable[past (OnePoint S) t] fun ω : ℕ → C(ℝ≥0, OnePoint S) ↦ ω n t :=
      (measurable_iff_comap_le.2 (comap_eval_le t)).comp (measurable_past n t)
    exact fun B hB ↦ h3 t _ (h4 hB)
  · exact h3 t _ (measurable_past n t (isStoppingTime_exit hU hi n t))
  · let F : OnePoint S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, continuous_elim f.contMDiff.continuous hf⟩
    let G : OnePoint S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, continuous_elim_op D a c hc f hf⟩
    have h4 := martingale_marginal (hU := hU) (hi := hi) hV hxV hkV F G (fun y hy ↦ by
      obtain ⟨z, rfl⟩ := hV' hy
      exact (hx z).1 f hf) n
    have h5 := martingale_past hU hi (hcons.mono fun _ h ↦ h.1) F G n h4
    exact martingale_augmentation_of_continuous (m := MeasurableSpace.pi) (P := P) (𝓕 := past (OnePoint S)) h5
      (.of_forall fun ω ↦ (continuous_J F G (ω n)).comp (by fun_prop))
  · change ∀ᵐ ω ∂P, _
    filter_upwards [hcons] with ω hω
    obtain ⟨h4, h5, h6⟩ := hω
    have h7 (m n : ℕ) (hmn : m ≤ n) : exit U i m (ω m) = exit U i m (ω n) := by rw [h4 m n hmn, exit_halt hU le_rfl]
    refine ⟨strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ⟨h6 n, h5 n⟩, fun m n hmn t ↦ ?_, fun l hl y ↦ ?_⟩
    · rw [h7 n (n + 1) n.le_succ]
      refine exit_lt_succ hU n _ ?_
      obtain ⟨z, hz⟩ := hV' (h5 (n + 1) (exit U i n (ω (n + 1))))
      obtain ⟨W, hW1, hW2⟩ := hW z
      rw [← hz]
      exact hW2 _ (mem_of_mem_nhds hW1) (mem_of_mem_nhds hW1)
    · rw [h7 m n hmn]
      exact DFunLike.congr_fun (h4 m n hmn) t
    · obtain ⟨W, hW1, hW2⟩ := hW y
      exact not_tendsto hU hW1 hW2 ω h4 hl

end Build

end Kallenberg.Internal.StochasticGeometry.PrefixChain
