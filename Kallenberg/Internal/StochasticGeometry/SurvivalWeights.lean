/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.ChartTransfer
-- `import all` for the private `exists_J_manifold`
import all Kallenberg.Internal.StochasticGeometry.ChartTransfer

/-! # Auxiliary results: Continuous localized transition operators

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory ContinuousMap Set
open scoped NNReal Topology Manifold BoundedContinuousFunction
open Kallenberg.Internal.StochasticGeometry.CompactOperator Kallenberg.Internal.StochasticGeometry.DenseJets
  Kallenberg.Internal.StochasticGeometry.ChartTransfer Kallenberg.Internal.StochasticGeometry.SpliceMartingale

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.SurvivalWeights

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [BoundarylessManifold I S] [MeasurableSpace S] [BorelSpace S] in
/-- A law solving the full martingale problem also solves the stopped martingale problem at the exit
time from an open set, capped at a fixed time. -/
theorem piece_of_full {D : HessianConnection I S} {a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} (hc : IsSmoothTensorField I c)
    {P : Measure C(ℝ≥0, OnePoint S)} [IsProbabilityMeasure P]
    (hP : Full D a c (evalFiltration (OnePoint S)) P id) {U : Set (OnePoint S)} (hU : IsOpen U) (h : ℝ≥0) :
    IsPiece D a c (cut U h) P := by
  have _ : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have _ : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  intro f hf
  obtain ⟨F, G, hF, hG, hFG⟩ := ChartTransfer.exists_J_manifold D a c hc f hf
  have hM : Martingale (J F G) (evalFiltration (OnePoint S)) P := by
    have h1 : Martingale (fun t p ↦ inc f (op D a c f) t p) (evalFiltration (OnePoint S)) P := hP.2.2 f hf
    refine h1.congr (hFG ▸ stronglyAdapted_J F G) fun t ↦ ?_
    filter_upwards with p
    show inc f (op D a c f) t p = J F G t p
    rw [← hFG]
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Kallenberg.augmentation_isLeast (evalFiltration (OnePoint S)) P
  have hPc : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  have h4 := Internal.StochasticEquations.martingale_augmentation_of_continuous hM (.of_forall fun p ↦ continuous_J F G p)
  have h5 := Kallenberg.Internal.StochasticCalculus.martingale_stoppedProcess_of_rc (P := P.completion) h2 h4
    (.of_forall fun p t ↦ (continuous_J F G p).continuousWithinAt) (τ := fun p ↦ (cut U h p : WithTop ℝ≥0))
      fun t ↦ h3 t _ ((cut_stop U hU h).1 t)
  have hstopped : ∀ t p, stoppedProcess (J F G) (fun p ↦ (cut U h p : WithTop ℝ≥0)) t p
      = inc f (op D a c f) (min t (cut U h p)) p := by
    intro t p
    have hmn : min (t : WithTop ℝ≥0) ((cut U h p : ℝ≥0) : WithTop ℝ≥0)
        = ((min t (cut U h p) : ℝ≥0) : WithTop ℝ≥0) := by
      rw [WithTop.coe_min]
    simp only [stoppedProcess, hmn, Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal, ← hFG]
  have hg : StronglyAdapted (evalFiltration (OnePoint S))
      (fun t p ↦ inc f (op D a c f) (min t (cut U h p)) p) := by
    have hs := (stronglyAdapted_J F G).stoppedProcess (continuous_J F G) (cut_stop U hU h).1
    intro t
    change StronglyMeasurable[evalFiltration (OnePoint S) t]
      (fun p => inc f (op D a c f) (min t (cut U h p)) p)
    rw [show (fun p => inc f (op D a c f) (min t (cut U h p)) p)
        = stoppedProcess (J F G) (fun p ↦ (cut U h p : WithTop ℝ≥0)) t from funext fun p => (hstopped t p).symm]
    exact hs t
  have hN : Martingale (fun t p ↦ inc f (op D a c f) (min t (cut U h p)) p)
      ((evalFiltration (OnePoint S)).augmentation P) P.completion :=
    h5.congr (fun t => (hg t).mono (h3 t)) fun t => .of_forall fun p => hstopped t p
  exact Internal.StochasticEquations.martingale_of_martingale_augmentation hN h3 hg

end General

section MinFunctional

variable {Y : Type*} [TopologicalSpace Y]

/-- The minimum of a continuous function along a path segment. -/
noncomputable def segMin (b : Y → ℝ) (h : ℝ≥0) (p : C(ℝ≥0, Y)) : ℝ :=
  sInf (b '' (p '' Set.Icc 0 h))

/-- The minimum of a continuous function along a path segment depends continuously on the path for
the compact-open topology. -/
theorem continuous_segMin {b : Y → ℝ} (hb : Continuous b) (h : ℝ≥0) :
    Continuous (segMin b h) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hcomp : IsCompact (p₀ '' Set.Icc (0:ℝ≥0) h) := isCompact_Icc.image p₀.continuous
  have hne : (p₀ '' Set.Icc (0:ℝ≥0) h).Nonempty := ⟨p₀ 0, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hcomp.exists_isMinOn hne hb.continuousOn
  obtain ⟨s₀, hs₀, rfl⟩ := hy₀
  have hleast : IsLeast (b '' (p₀ '' Set.Icc (0:ℝ≥0) h)) (b (p₀ s₀)) :=
    ⟨⟨p₀ s₀, ⟨s₀, hs₀, rfl⟩, rfl⟩, fun y ⟨_, ⟨u, hu, rfl⟩, hxy⟩ => by rw [← hxy]; exact hmin ⟨u, hu, rfl⟩⟩
  have hval : segMin b h p₀ = b (p₀ s₀) := hleast.csInf_eq
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let U₁ : Set C(ℝ≥0, Y) := {p | b (p s₀) < segMin b h p₀ + ε}
  have hU₁ : IsOpen U₁ := isOpen_lt (hb.comp (continuous_eval_const s₀)) continuous_const
  have hp₀U₁ : p₀ ∈ U₁ := by
    simp only [U₁, Set.mem_ofPred_eq, hval]
    linarith
  let W : Set Y := {y | segMin b h p₀ - ε < b y}
  have hW : IsOpen W := isOpen_lt continuous_const hb
  have hball : ∀ t : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ (t ∈ Set.Icc (0:ℝ≥0) h →
      Metric.ball t (2 * δ) ⊆ {u : ℝ≥0 | p₀ u ∈ W}) := by
    intro t
    by_cases ht : t ∈ Set.Icc (0:ℝ≥0) h
    · have hmem : p₀ t ∈ W := by
        simp only [W, Set.mem_ofPred_eq]
        have : b (p₀ s₀) ≤ b (p₀ t) := hmin ⟨t, ht, rfl⟩
        rw [hval]; linarith
      have hopen : IsOpen {u : ℝ≥0 | p₀ u ∈ W} := hW.preimage p₀.continuous
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hopen t hmem
      refine ⟨r / 2, by linarith, fun _ => ?_⟩
      rw [show 2 * (r / 2) = r by ring]
      exact hsub
    · exact ⟨1, zero_lt_one, fun h => absurd h ht⟩
  choose δ hδpos hδsub using hball
  let K : ℝ≥0 → Set ℝ≥0 := fun t => Set.Icc (0:ℝ≥0) h ∩ Metric.closedBall t (δ t)
  have hKcomp : ∀ t, IsCompact (K t) := fun t => isCompact_Icc.inter_right Metric.isClosed_closedBall
  have hKimg : ∀ t, t ∈ Set.Icc (0:ℝ≥0) h → p₀ '' K t ⊆ W := by
    intro t ht
    rintro _ ⟨u, ⟨-, hu⟩, rfl⟩
    refine hδsub t ht ?_
    simp only [Metric.mem_ball, Metric.mem_closedBall] at hu ⊢
    calc dist u t ≤ δ t := hu
      _ < 2 * δ t := by linarith [hδpos t]
  have hcover : Set.Icc (0:ℝ≥0) h ⊆ ⋃ t : ℝ≥0, (if t ∈ Set.Icc (0:ℝ≥0) h then Metric.ball t (δ t) else ∅) := by
    intro u hu
    refine Set.mem_iUnion.2 ⟨u, ?_⟩
    rw [ite_eq_left hu]
    simp only [Metric.mem_ball, dist_self]
    exact hδpos u
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : ℝ≥0 => (if t ∈ Set.Icc (0:ℝ≥0) h then Metric.ball t (δ t) else ∅))
    (fun t => by by_cases ht : t ∈ Set.Icc (0:ℝ≥0) h <;> simp [ht]) hcover
  let F' : Finset ℝ≥0 := F.filter (fun t => t ∈ Set.Icc (0:ℝ≥0) h)
  let V₂ : Set C(ℝ≥0, Y) := ⋂ t ∈ F', {p : C(ℝ≥0, Y) | MapsTo p (K t) W}
  have hV₂ : IsOpen V₂ := by
    refine isOpen_biInter_finset fun t ht => ?_
    exact ContinuousMap.isOpen_setOfPred_mapsTo (hKcomp t) hW
  have hp₀V₂ : p₀ ∈ V₂ := by
    refine Set.mem_iInter₂.2 fun t ht => ?_
    have ht' : t ∈ Set.Icc (0:ℝ≥0) h := (Finset.mem_filter.1 ht).2
    intro x hx
    exact hKimg t ht' (Set.mem_image_of_mem _ hx)
  filter_upwards [hU₁.mem_nhds hp₀U₁, hV₂.mem_nhds hp₀V₂] with p hp₁ hp₂
  rw [Real.dist_eq]
  have hnonempty : (b '' (p '' Set.Icc (0:ℝ≥0) h)).Nonempty :=
    ⟨b (p 0), ⟨p 0, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩, rfl⟩⟩
  have hcomp1 : IsCompact (b '' (p '' Set.Icc (0:ℝ≥0) h)) :=
    (isCompact_Icc.image p.continuous).image hb
  have hlow : segMin b h p₀ - ε < segMin b h p := by
    have hmeminf : sInf (b '' (p '' Set.Icc (0:ℝ≥0) h)) ∈ b '' (p '' Set.Icc (0:ℝ≥0) h) :=
      hcomp1.sInf_mem hnonempty
    rw [Set.mem_image] at hmeminf
    obtain ⟨y, hy, hys⟩ := hmeminf
    rw [Set.mem_image] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    show segMin b h p₀ - ε < sInf (b '' (p '' Set.Icc (0:ℝ≥0) h))
    rw [← hys]
    have huF := hF hu
    obtain ⟨t, ht, huball⟩ := Set.mem_iUnion₂.1 huF
    have hti : t ∈ Set.Icc (0:ℝ≥0) h := by
      by_contra hcon
      simp only [hcon, ite_false, Set.mem_empty_iff_false] at huball
    rw [ite_eq_left hti] at huball
    have htF' : t ∈ F' := Finset.mem_filter.2 ⟨ht, hti⟩
    have huK : u ∈ K t := by
      refine ⟨hu, ?_⟩
      simp only [Metric.mem_ball] at huball
      simp only [Metric.mem_closedBall]
      exact huball.le
    have hmem : p u ∈ W := Set.mem_iInter₂.1 hp₂ t htF' huK
    exact hmem
  have hbdd : BddBelow (b '' (p '' Set.Icc (0:ℝ≥0) h)) :=
    ((isCompact_Icc.image p.continuous).image hb).bddBelow
  have hup : segMin b h p < segMin b h p₀ + ε := by
    refine lt_of_le_of_lt (csInf_le hbdd ⟨p s₀, ⟨s₀, hs₀, rfl⟩, rfl⟩) hp₁
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- When the exit time from an open set is strictly smaller than the cap, the path is outside the
open set at that time. -/
theorem notMem_cut_of_lt {U : Set Y} (hU : IsOpen U) {h : ℝ≥0}
    {p : C(ℝ≥0, Y)} (hlt : cut U h p < h) : p (cut U h p) ∉ U := by
  rcases (cut_le_iff hU h (cut U h p) p).1 le_rfl with h1 | ⟨s, hs, hsu⟩
  · exact absurd h1 (not_le.2 hlt)
  · have h2 : cut U h p ≤ s := csInf_le (OrderBot.bddBelow _) (Set.mem_insert_of_mem _ hsu)
    rw [le_antisymm h2 hs]
    exact hsu

/-- The minimum along a path segment is attained. -/
private lemma exists_segMin_eq {b : Y → ℝ} (hb : Continuous b) (h : ℝ≥0) (p : C(ℝ≥0, Y)) : ∃ s ≤ h, segMin b h p = b (p s) := by
  obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := ((isCompact_Icc.image p.continuous).image hb).sInf_mem
    (s := b '' (p '' Set.Icc 0 h)) ⟨b (p 0), p 0, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, rfl⟩
  exact ⟨s, hs.2, h1.symm⟩

/-- The minimum along a path segment is a lower bound. -/
private lemma segMin_le {b : Y → ℝ} (hb : Continuous b) {h s : ℝ≥0} (hs : s ≤ h) (p : C(ℝ≥0, Y)) : segMin b h p ≤ b (p s) :=
  csInf_le ((isCompact_Icc.image p.continuous).image hb).bddBelow ⟨p s, ⟨s, ⟨zero_le, hs⟩, rfl⟩, rfl⟩

/-- The minimum along a path segment only depends on this segment. -/
private lemma segMin_congr (b : Y → ℝ) {h : ℝ≥0} {p q : C(ℝ≥0, Y)} (hpq : ∀ s ≤ h, p s = q s) : segMin b h p = segMin b h q := by
  rw [segMin, segMin, Set.image_congr fun s hs ↦ hpq s hs.2]

/-- A functional that only depends on the path up to `h`, and vanishes for the paths that leave `U`
before `h`, does not see the stopping at the exit from `U`. -/
private lemma apply_stop {U : Set Y} (hU : IsOpen U) {h : ℝ≥0} {F : C(ℝ≥0, Y) → ℝ} (h0 : ∀ p, (∃ s ≤ h, p s ∉ U) → F p = 0)
    (h1 : ∀ p q, (∀ s ≤ h, p s = q s) → F p = F q) (p : C(ℝ≥0, Y)) : F (stop U h p) = F p := by
  rcases (cut_le U h p).lt_or_eq with hlt | heq
  · rw [h0 p ⟨_, hlt.le, notMem_cut_of_lt hU hlt⟩]
    refine h0 _ ⟨cut U h p, hlt.le, ?_⟩
    change p (min (cut U h p) (cut U h p)) ∉ U
    rw [min_self]
    exact notMem_cut_of_lt hU hlt
  · refine h1 _ _ fun s hs ↦ ?_
    change p (min s (cut U h p)) = p s
    rw [heq, min_eq_left hs]

end MinFunctional

section Plateaus

variable {Y : Type*} [TopologicalSpace Y]

/-- Two plateaus around a point of an open set, the second one equal to `1` near the support of the
first one. -/
private lemma exists_plateaus [NormalSpace Y] [T1Space Y] {U : Set Y} (hU : IsOpen U) {x : Y} (hx : x ∈ U) :
    ∃ (q b : C(Y, ℝ)) (O T V : Set Y), IsOpen O ∧ x ∈ O ∧ IsClosed T ∧ IsOpen V ∧ T ⊆ V ∧ V ⊆ U ∧ (∀ y, q y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y ∈ O, q y = 1) ∧ (∀ y ∉ T, q y = 0) ∧ (∀ y, b y ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ y ∉ U, b y = 0) ∧ ∀ y ∈ V, b y = 1 := by
  obtain ⟨O₁, h1, h2, h3⟩ := normal_exists_closure_subset (isClosed_singleton (x := x)) hU (Set.singleton_subset_iff.2 hx)
  obtain ⟨V, h4, h5, h6⟩ := normal_exists_closure_subset isClosed_closure hU h3
  obtain ⟨O, h7, h8, h9⟩ := normal_exists_closure_subset (isClosed_singleton (x := x)) h1 h2
  obtain ⟨q, hq0, hq1, hq⟩ := exists_continuous_zero_one_of_isClosed h1.isClosed_compl (isClosed_closure (s := O))
    (Set.disjoint_left.2 fun y hy hy' ↦ hy (h9 hy'))
  obtain ⟨b, hb0, hb1, hb⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl (isClosed_closure (s := V))
    (Set.disjoint_left.2 fun y hy hy' ↦ hy (h6 hy'))
  exact ⟨q, b, O, closure O₁, V, h7, h8 rfl, isClosed_closure, h4, h5, subset_closure.trans h6, hq, fun y hy ↦ hq1 (subset_closure hy),
    fun y hy ↦ hq0 fun hy' ↦ hy (subset_closure hy'), hb, fun y hy ↦ hb0 hy, fun y hy ↦ hb1 (subset_closure hy)⟩

/-- The partition function `qᵢ ∏_{j<i} (1 - qⱼ)`. -/
private noncomputable def part (q : ℕ → C(Y, ℝ)) (i : ℕ) (y : Y) : ℝ := q i y * ∏ j ∈ Finset.range i, (1 - q j y)

private lemma continuous_part (q : ℕ → C(Y, ℝ)) (i : ℕ) : Continuous (part q i) := by
  unfold part
  fun_prop

/-- The sum of the first partition functions. -/
private lemma sum_part (q : ℕ → C(Y, ℝ)) (n : ℕ) (y : Y) : ∑ i ∈ Finset.range n, part q i y = 1 - ∏ j ∈ Finset.range n, (1 - q j y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ, part]
    ring

private lemma part_mem {q : ℕ → C(Y, ℝ)} (hq : ∀ i y, q i y ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) (y : Y) : part q i y ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ ∏ j ∈ Finset.range i, (1 - q j y) := Finset.prod_nonneg fun j _ ↦ sub_nonneg.2 (hq j y).2
  have h2 : ∏ j ∈ Finset.range i, (1 - q j y) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.2 (hq j y).2) fun j _ ↦ sub_le_self _ (hq j y).1
  exact ⟨mul_nonneg (hq i y).1 h1, (mul_le_of_le_one_left h1 (hq i y).2).trans h2⟩

/-- For a short time, a path that starts in the closed set `T` stays in the open set `V ⊇ T`,
uniformly in the starting time. -/
private lemma eventually_segment {T V : Set Y} (hT : IsClosed T) (hV : IsOpen V) (hTV : T ⊆ V) (p : C(ℝ≥0, Y)) (t : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ t, p s ∈ T → ∀ u ≤ t / n, p (u + s) ∈ V := by
  have h1 : IsCompact (Set.Icc 0 t ∩ p ⁻¹' T) := isCompact_Icc.inter_right (hT.preimage p.continuous)
  obtain ⟨δ, hδ, h2⟩ := h1.exists_thickening_subset_open (hV.preimage p.continuous) fun s hs ↦ hTV hs.2
  have h3 := tendsto_const_div_atTop_nhds_zero_nat t
  filter_upwards [h3.eventually_lt_const (show (0 : ℝ≥0) < ⟨δ, hδ.le⟩ from hδ)] with n hn s hs hsT u hu
  refine h2 (Metric.mem_thickening_iff.2 ⟨s, ⟨⟨zero_le, hs⟩, hsT⟩, ?_⟩)
  rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_right, NNReal.abs_eq]
  exact NNReal.coe_lt_coe.2 (hu.trans_lt hn)

end Plateaus

section Localization

/-- A martingale remains a martingale under the law conditioned on an event of the σ-field at time
`0`. -/
private lemma martingale_cond {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {𝓕 : Filtration ℝ≥0 m}
    {f : ℝ≥0 → Ω → ℝ} (hf : Martingale f 𝓕 μ) {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) (hA0 : μ A ≠ 0) :
    Martingale f 𝓕 ((μ A)⁻¹ • μ.restrict A) := by
  have hc : (μ A)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hA0
  have h1 : IsFiniteMeasure ((μ A)⁻¹ • μ.restrict A) := Measure.smul_finite _ hc
  have h2 (t : ℝ≥0) : Integrable (f t) ((μ A)⁻¹ • μ.restrict A) := (hf.integrable t).restrict.smul_measure hc
  refine ⟨hf.stronglyAdapted, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (h2 t)
    (fun B _ _ ↦ (h2 s).integrableOn) (fun B hB _ ↦ ?_) (hf.stronglyMeasurable s).aestronglyMeasurable).symm⟩
  rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure, Measure.restrict_restrict (𝓕.le s B hB),
    hf.setIntegral_eq hst (hB.inter (𝓕.mono zero_le A hA))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [T2Space S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- The localized integral identity: on a set `U` where the stopped problem is well posed, the
integral of a functional that vanishes for the paths that leave `U` before `h`, or start outside a
closed subset of `U`, is the integral of a continuous function of the initial point. -/
private lemma exists_initial {D : HessianConnection I S} {a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯}
    {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ} (hc : IsSmoothTensorField I c)
    {U : Set (OnePoint S)} (hU : IsOpen U) {h : ℝ≥0} (k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S)) [IsMarkovKernel k]
    (hk : ∀ z ∈ U, ∀ᵐ p ∂k z, p 0 = z)
    (hu : ∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P → (∀ᵐ p ∂P, p 0 ∈ U) → IsPiece D a c (cut U h) P →
      P.map (stop U h) = (P.map (fun p ↦ p 0)).bind k)
    (G : C(ℝ≥0, OnePoint S) →ᵇ ℝ) (hG : ContinuousOn (fun z ↦ ∫ p, G p ∂k z) U) (h0 : ∀ p, (∃ s ≤ h, p s ∉ U) → G p = 0)
    (h1 : ∀ p q, (∀ s ≤ h, p s = q s) → G p = G q) {T : Set (OnePoint S)} (hT : IsClosed T) (hTU : T ⊆ U) (hGT : ∀ p, p 0 ∉ T → G p = 0) :
    ∃ g : OnePoint S →ᵇ ℝ, ∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P → Full D a c (evalFiltration (OnePoint S)) P id →
      ∫ p, G p ∂P = ∫ p, g (p 0) ∂P := by
  classical
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  let g : OnePoint S → ℝ := fun z ↦ if z ∈ U then ∫ p, G p ∂k z else 0
  have hgU {z : OnePoint S} (hz : z ∈ U) : g z = ∫ p, G p ∂k z := ite_eq_left hz
  have hgT {z : OnePoint S} (hz : z ∉ T) : g z = 0 := by
    by_cases hzU : z ∈ U
    · rw [hgU hzU]
      exact integral_eq_zero_of_ae ((hk z hzU).mono fun p hp ↦ hGT p (by rwa [hp]))
    · exact ite_eq_right hzU
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases hz : z ∈ U
    · refine (hG.continuousAt (hU.mem_nhds hz)).congr ?_
      filter_upwards [hU.mem_nhds hz] with w hw
      exact (hgU hw).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hT.isOpen_compl.mem_nhds fun h2 ↦ hz (hTU h2)] with w hw
      exact (hgT hw).symm
  refine ⟨BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩, fun P hP hPf ↦ ?_⟩
  change _ = ∫ p, g (p 0) ∂P
  let A : Set C(ℝ≥0, OnePoint S) := {p | p 0 ∈ U}
  have hA0 : MeasurableSet[evalFiltration (OnePoint S) 0] A :=
    measurable_iff_comap_le.2 (Internal.StochasticEquations.comap_eval_le 0) hU.measurableSet
  have hA : MeasurableSet A := (evalFiltration (OnePoint S)).le 0 A hA0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun p hp ↦ hGT p fun h2 ↦ hp (hTU h2),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun p hp ↦ hgT fun h2 ↦ hp (hTU h2)]
  by_cases hPA : P A = 0
  · rw [Measure.restrict_eq_zero.2 hPA, integral_zero_measure, integral_zero_measure]
  let P' : Measure C(ℝ≥0, OnePoint S) := (P A)⁻¹ • P.restrict A
  have hP' : IsProbabilityMeasure P' := ⟨by simp [P', ENNReal.inv_mul_cancel hPA (measure_ne_top P A)]⟩
  have hs : ∀ᵐ p ∂P', p 0 ∈ U := Measure.ae_smul_measure (ae_restrict_mem hA) _
  have h2 := hu P' hP' hs fun f hf ↦ martingale_cond (piece_of_full hc hPf hU h f hf) hA0 hPA
  have h3 : ∫ p, G p ∂P' = ∫ p, g (p 0) ∂P' := by
    have hst := (cut_stop U hU h).2
    calc ∫ p, G p ∂P' = ∫ p, G (stop U h p) ∂P' := by simp only [apply_stop hU h0 h1]
      _ = ∫ p, G p ∂P'.map (stop U h) := (integral_map hst.aemeasurable G.continuous.aestronglyMeasurable).symm
      _ = ∫ z, ∫ p, G p ∂k z ∂P'.map (fun p ↦ p 0) := by
        have hprob : IsProbabilityMeasure (P'.map fun p ↦ p 0) :=
          (Measure.isProbabilityMeasure_map_iff (measurable_eval 0).aemeasurable).2 hP'
        rw [h2]
        have h3 := Kernel.integral_comp (η := k) (κ := Kernel.const Unit (P'.map fun p ↦ p 0)) (a := ()) (G.integrable _)
        rwa [Kernel.comp_apply, Kernel.const_apply] at h3
      _ = ∫ p, ∫ q, G q ∂k (p 0) ∂P' :=
        integral_map (measurable_eval 0).aemeasurable
          (G.continuous.stronglyMeasurable.integral_kernel).aestronglyMeasurable
      _ = ∫ p, g (p 0) ∂P' := integral_congr_ae (hs.mono fun p hp ↦ (hgU hp).symm)
  rw [integral_smul_measure, integral_smul_measure] at h3
  exact smul_right_injective ℝ (ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 (measure_ne_top P A), ENNReal.inv_ne_top.2 hPA⟩) h3

end Localization

section Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
  [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [MeasurableSpace S] [BorelSpace S] in
/-- Continuous localized weights for the martingale problem on a manifold. The weight `W h n` has
values in `[0, 1]`, only depends on the path up to the time `h`, and vanishes for the paths that are
at `∞` at this time. For every solution of the problem, the integral of `W h n p * f (p h)` is the
integral of a continuous function of the initial point, the same one for all solutions. Along a path
that does not reach `∞` before `t`, all the weights of the `n` segments of length `t / n` are `1`
for large `n`. -/
theorem step (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) :
    ∃ W : ℝ≥0 → ℕ → C(ℝ≥0, OnePoint S) → ℝ,
      (∀ h n, Continuous (W h n) ∧ (∀ p, W h n p ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ p q, (∀ s ≤ h, p s = q s) → W h n p = W h n q) ∧
        (∀ p, p h = OnePoint.infty → W h n p = 0)) ∧
      (∀ h n (f : OnePoint S →ᵇ ℝ), ∃ g : OnePoint S →ᵇ ℝ, ∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P →
        Full D a c (evalFiltration (OnePoint S)) P id → ∫ p, W h n p * f (p h) ∂P = ∫ p, g (p 0) ∂P) ∧
      ∀ (p : C(ℝ≥0, OnePoint S)) (t : ℝ≥0), (∀ s ≤ t, p s ≠ OnePoint.infty) → ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, i < n →
        W (t / n) n ⟨fun s ↦ p (s + (i : ℝ≥0) * (t / n)), by fun_prop⟩ = 1 := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨fun _ _ _ ↦ 0, fun h n ↦ ⟨continuous_const, fun p ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      fun h n f ↦ ⟨0, fun P _ _ ↦ by simp⟩, fun p t hp ↦ ?_⟩
    obtain ⟨x, -⟩ := OnePoint.ne_infty_iff_exists.1 (hp 0 zero_le)
    exact isEmptyElim x
  -- the countable families
  choose U hUo hxU hUinf hUk using patch D a c hc hn
  choose q b O T V hO hxO hT hV hTV hVU hq hqO hqT hb hbU hbV using fun x : S ↦ exists_plateaus (hUo x) (hxU x)
  obtain ⟨x, hx⟩ : ∃ x : ℕ → S, ∀ y : S, ∃ i, (y : OnePoint S) ∈ O (x i) := by
    obtain ⟨s, hs, h1⟩ := TopologicalSpace.countable_cover_nhds (f := fun x : S ↦ ((↑) : S → OnePoint S) ⁻¹' O x)
      fun x ↦ ((hO x).preimage OnePoint.continuous_coe).mem_nhds (hxO x)
    have h2 (y : S) : ∃ x ∈ s, (y : OnePoint S) ∈ O x := by
      have h3 := h1.symm ▸ Set.mem_univ y
      simpa using h3
    obtain ⟨x, rfl⟩ := hs.exists_eq_range ((h2 hS.some).imp fun _ h3 ↦ h3.1)
    exact ⟨x, fun y ↦ by simpa using h2 y⟩
  let A : ℕ → OnePoint S → ℝ := part fun i ↦ q (x i)
  have hA : ∀ i y, A i y ∈ Set.Icc (0 : ℝ) 1 := part_mem fun i ↦ hq (x i)
  have hAc : ∀ i, Continuous (A i) := continuous_part _
  have hAT (i : ℕ) (y : OnePoint S) (hy : y ∉ T (x i)) : A i y = 0 := by
    change q (x i) y * _ = 0
    rw [hqT _ _ hy, zero_mul]
  let m : ℕ → ℝ≥0 → C(ℝ≥0, OnePoint S) → ℝ := fun i ↦ segMin (b (x i))
  have hmc (i : ℕ) (h : ℝ≥0) : Continuous (m i h) := continuous_segMin (b (x i)).continuous h
  have hm (i : ℕ) (h : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) : m i h p ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨s, -, h1⟩ := exists_segMin_eq (b (x i)).continuous h p
    change segMin _ _ _ ∈ _
    rw [h1]
    exact hb _ _
  have hm0 (i : ℕ) (h : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) (hp : ∃ s ≤ h, p s ∉ U (x i)) : m i h p = 0 := by
    obtain ⟨s, hs, h1⟩ := hp
    exact le_antisymm ((segMin_le (b (x i)).continuous hs p).trans_eq (hbU _ _ h1)) (hm i h p).1
  have hterm (i : ℕ) (h : ℝ≥0) (p : C(ℝ≥0, OnePoint S)) : A i (p 0) * m i h p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hA i _).1 (hm i h p).1, (mul_le_of_le_one_left (hm i h p).1 (hA i _).2).trans (hm i h p).2⟩
  refine ⟨fun h n p ↦ ∑ i ∈ Finset.range n, A i (p 0) * m i h p, fun h n ↦ ⟨?_, fun p ↦ ⟨?_, ?_⟩, fun p r hpr ↦ ?_, fun p hp ↦ ?_⟩,
    fun h n f ↦ ?_, fun p t hp ↦ ?_⟩
  · exact continuous_finsetSum _ fun i _ ↦ ((hAc i).comp (continuous_eval_const 0)).mul (hmc i h)
  · exact Finset.sum_nonneg fun i _ ↦ (hterm i h p).1
  · calc ∑ i ∈ Finset.range n, A i (p 0) * m i h p ≤ ∑ i ∈ Finset.range n, A i (p 0) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hA i _).1 (hm i h p).2
      _ = 1 - ∏ j ∈ Finset.range n, (1 - q (x j) (p 0)) := sum_part _ n _
      _ ≤ 1 := sub_le_self _ (Finset.prod_nonneg fun j _ ↦ sub_nonneg.2 (hq _ _).2)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hpr 0 zero_le, show m i h p = m i h r from segMin_congr _ hpr]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hm0 i h p ⟨h, le_rfl, fun h1 ↦ hUinf (x i) (subset_closure (hp ▸ h1))⟩, mul_zero]
  · -- the integral identity
    have hGc (i : ℕ) : Continuous fun p : C(ℝ≥0, OnePoint S) ↦ A i (p 0) * m i h p * f (p h) :=
      (((hAc i).comp (continuous_eval_const 0)).mul (hmc i h)).mul (f.continuous.comp (continuous_eval_const h))
    let G (i : ℕ) : C(ℝ≥0, OnePoint S) →ᵇ ℝ := .ofNormedAddCommGroup _ (hGc i) ‖f‖ fun p ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hterm i h p).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hterm i h p).2).trans (f.norm_coe_le_norm _)
    have hG (i : ℕ) (p : C(ℝ≥0, OnePoint S)) : G i p = A i (p 0) * m i h p * f (p h) := rfl
    have h1 (i : ℕ) : ∃ g : OnePoint S →ᵇ ℝ, ∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P →
        Full D a c (evalFiltration (OnePoint S)) P id → ∫ p, G i p ∂P = ∫ p, g (p 0) ∂P := by
      obtain ⟨k, hkm, hk, hku, hkc⟩ := hUk (x i) h
      have h2 : ∀ p, (∃ s ≤ h, p s ∉ U (x i)) → G i p = 0 := fun p hp ↦ by rw [hG, hm0 i h p hp, mul_zero, zero_mul]
      have h3 : ∀ p r, (∀ s ≤ h, p s = r s) → G i p = G i r := fun p r hpr ↦ by
        rw [hG, hG, hpr 0 zero_le, hpr h le_rfl, show m i h p = m i h r from segMin_congr _ hpr]
      exact exists_initial hc (hUo (x i)) k (fun z hz ↦ (hk z hz).2.mono fun p hp ↦ hp.1) hku (G i) (hkc (G i) h2 h3) h2 h3 (hT (x i))
        ((hTV (x i)).trans (hVU (x i))) fun p hp ↦ by rw [hG, hAT i _ hp, zero_mul, zero_mul]
    choose g hg using h1
    refine ⟨∑ i ∈ Finset.range n, g i, fun P hP hPf ↦ ?_⟩
    have h2 (i : ℕ) : Integrable (fun p : C(ℝ≥0, OnePoint S) ↦ g i (p 0)) P :=
      ((g i).compContinuous ⟨_, continuous_eval_const 0⟩).integrable P
    calc ∫ p, (∑ i ∈ Finset.range n, A i (p 0) * m i h p) * f (p h) ∂P = ∫ p, ∑ i ∈ Finset.range n, G i p ∂P := by
          simp only [Finset.sum_mul, hG]
      _ = ∑ i ∈ Finset.range n, ∫ p, g i (p 0) ∂P := by
          rw [integral_finsetSum _ fun i _ ↦ (G i).integrable P]
          exact Finset.sum_congr rfl fun i _ ↦ hg i P hP hPf
      _ = ∫ p, (∑ i ∈ Finset.range n, g i) (p 0) ∂P := by
          rw [← integral_finsetSum _ fun i _ ↦ h2 i]
          simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  · -- the mesh property
    have h1 : p '' Set.Icc 0 t ⊆ ⋃ i, O (x i) := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 (hp s hs.2)
      rw [← hy]
      exact Set.mem_iUnion.2 (hx y)
    obtain ⟨F, hF⟩ := (isCompact_Icc.image p.continuous).elim_finite_subcover (fun i ↦ O (x i)) (fun i ↦ hO (x i)) h1
    obtain ⟨N, hN⟩ := F.exists_nat_subset_range
    have hprod {n : ℕ} (hNn : N ≤ n) {s : ℝ≥0} (hs : s ≤ t) : ∏ j ∈ Finset.range n, (1 - q (x j) (p s)) = 0 := by
      obtain ⟨j, hj, h2⟩ := Set.mem_iUnion₂.1 (hF ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      exact Finset.prod_eq_zero (Finset.range_mono hNn (hN hj)) (by rw [hqO _ _ h2, sub_self])
    have h2 : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range N, ∀ s ≤ t, p s ∈ T (x j) → ∀ u ≤ t / n, p (u + s) ∈ V (x j) :=
      (Filter.eventually_all_finset _).2 fun j _ ↦ eventually_segment (hT _) (hV _) (hTV _) p t
    filter_upwards [h2, eventually_ge_atTop N] with n h2 hNn i hi
    have hs : (i : ℝ≥0) * (t / n) ≤ t := by
      have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hi)
      calc (i : ℝ≥0) * (t / n) ≤ n * (t / n) := by gcongr
        _ = t := mul_div_cancel₀ t hn0
    generalize hr : (⟨fun s ↦ p (s + (i : ℝ≥0) * (t / n)), by fun_prop⟩ : C(ℝ≥0, OnePoint S)) = r
    have hr' (u : ℝ≥0) : r u = p (u + (i : ℝ≥0) * (t / n)) := by rw [← hr]; rfl
    have hr0 : r 0 = p ((i : ℝ≥0) * (t / n)) := by rw [hr', zero_add]
    calc ∑ j ∈ Finset.range n, A j (r 0) * m j (t / n) r = ∑ j ∈ Finset.range n, A j (r 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h3 : A j (r 0) = 0
          · rw [h3, zero_mul]
          have hjN : j < N := by
            by_contra h4
            refine h3 ?_
            change q (x j) (r 0) * _ = 0
            rw [hr0, hprod (not_lt.1 h4) hs, mul_zero]
          have hjT : r 0 ∈ T (x j) := by
            by_contra h4
            exact h3 (hAT j _ h4)
          obtain ⟨u, hu, h4⟩ := exists_segMin_eq (b (x j)).continuous (t / n) r
          rw [show m j (t / n) r = b (x j) (r u) from h4, hr' u, hbV _ _ (h2 j (Finset.mem_range.2 hjN) _ hs (hr0 ▸ hjT) u hu), mul_one]
      _ = 1 := by
          rw [show ∑ j ∈ Finset.range n, A j (r 0) = _ from sum_part _ n _, hr0, hprod hNn hs, sub_zero]

end Step

end Kallenberg.Internal.StochasticGeometry.SurvivalWeights

