/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.DirichletExitRepresentation
public import Kallenberg.Internal.PotentialTheory.DynkinFormula
public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Auxiliary results: Uniqueness of the bounded solution when Brownian motion leaves the domain

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DirichletProblem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- An increasing open exhaustion transported from the standard compact exhaustion of coordinate
space. -/
private noncomputable def openExhaustion (D : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm ''
    interior (Kallenberg.Internal.StochasticCalculus.compactExhaustion ((EuclideanSpace.equiv (Fin d) ℝ) '' D) n)

/-- The open sets `openExhaustion D n` have compact closures in `D`, increase, and cover `D`. -/
private lemma openExhaustion_spec (hD : IsOpen D) :
    (∀ n, IsOpen (openExhaustion D n)) ∧
      (∀ n, IsCompact (closure (openExhaustion D n))) ∧
      (∀ n, closure (openExhaustion D n) ⊆ D) ∧
      (∀ n, openExhaustion D n ⊆ openExhaustion D (n + 1)) ∧
      (⋃ n, openExhaustion D n) = D := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have heD : IsOpen (e '' D) := e.toHomeomorph.isOpenMap D hD
  have hopen (n : ℕ) : IsOpen (openExhaustion D n) := by
    exact e.symm.toHomeomorph.isOpenMap _ isOpen_interior
  have hcompact (n : ℕ) : IsCompact (closure (openExhaustion D n)) := by
    rw [openExhaustion]
    change IsCompact (closure (e.symm.toHomeomorph ''
      interior (Kallenberg.Internal.StochasticCalculus.compactExhaustion (e '' D) n)))
    rw [← e.symm.toHomeomorph.image_closure]
    apply e.symm.toHomeomorph.isCompact_image.2
    exact IsCompact.of_isClosed_subset
      (Kallenberg.Internal.StochasticCalculus.compactExhaustion_compact (e '' D) n)
      isClosed_closure
      (closure_minimal interior_subset
        (Kallenberg.Internal.StochasticCalculus.compactExhaustion_compact (e '' D) n).isClosed)
  have hclosure (n : ℕ) : closure (openExhaustion D n) ⊆ D := by
    rw [openExhaustion]
    change closure (e.symm.toHomeomorph ''
      interior (Kallenberg.Internal.StochasticCalculus.compactExhaustion (e '' D) n)) ⊆ D
    rw [← e.symm.toHomeomorph.image_closure]
    rintro y ⟨z, hz, rfl⟩
    have hzK : z ∈ Kallenberg.Internal.StochasticCalculus.compactExhaustion (e '' D) n :=
      closure_minimal interior_subset
        (Kallenberg.Internal.StochasticCalculus.compactExhaustion_compact (e '' D) n).isClosed hz
    obtain ⟨x, hx, hzx⟩ := Kallenberg.Internal.StochasticCalculus.compactExhaustion_subset n hzK
    rw [← hzx]
    change e.symm (e x) ∈ D
    rw [e.symm_apply_apply]
    exact hx
  have hmono (n : ℕ) : openExhaustion D n ⊆ openExhaustion D (n + 1) := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨z, interior_mono (Kallenberg.Internal.StochasticCalculus.compactExhaustion_mono (e '' D) n) hz, rfl⟩
  refine ⟨hopen, hcompact, hclosure, hmono, ?_⟩
  apply Set.Subset.antisymm
  · rw [Set.iUnion_subset_iff]
    exact fun n x hx ↦ hclosure n (subset_closure hx)
  · intro x hx
    have hex : e x ∈ e '' D := ⟨x, hx, rfl⟩
    obtain ⟨N, hN⟩ := Kallenberg.Internal.StochasticCalculus.compact_subset_compactExhaustion heD
      isCompact_singleton (Set.singleton_subset_iff.mpr hex)
    have hm : e x ∈ interior (Kallenberg.Internal.StochasticCalculus.compactExhaustion (e '' D) N) :=
      hN (Set.mem_singleton _)
    exact Set.mem_iUnion.2 ⟨N, ⟨e x, hm, e.symm_apply_apply x⟩⟩

/-- Up to a capped exit time, a path started in an open set stays in its closure. -/
private lemma ae_mem_closure_min_domainExitTime (hQ : IsBrownianFamily Q)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsOpen A)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ A) (n : ℕ) :
    ∀ᵐ ω ∂Q x, ∀ s : ℝ≥0,
      (s : WithTop ℝ≥0) ≤ min (domainExitTime A ω) (((n : ℝ≥0) : WithTop ℝ≥0)) →
        ω.1 s ∈ closure A := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  filter_upwards [hT.ae_eval_zero x] with ω hω0
  intro s hs
  have hstart : ω.1 0 ∈ A := hω0 ▸ hx
  have hsτ : (s : WithTop ℝ≥0) ≤ domainExitTime A ω := hs.trans (min_le_left _ _)
  by_cases hs0 : s = 0
  · subst s
    exact subset_closure hstart
  by_cases hslt : (s : WithTop ℝ≥0) < domainExitTime A ω
  · exact subset_closure (domainExitTime_mem_of_lt ω (pos_iff_ne_zero.2 hs0) hslt)
  · have heq : domainExitTime A ω = (s : WithTop ℝ≥0) := le_antisymm (le_of_not_gt hslt) hsτ
    have hfin : domainExitTime A ω < ⊤ := by
      rw [heq]
      exact WithTop.coe_lt_top _
    have hfr := domainExitTime_mem_frontier_of_mem hA hstart hfin
    have hutop : (domainExitTime A ω).untopD 0 = s := WithTop.untopD_eq_iff.2 (Or.inl heq)
    rw [← hutop]
    exact frontier_subset_closure hfr

/-- Dynkin's formula at a capped exit time simplifies for a harmonic function. -/
private lemma integral_eval_min_domainExitTime_eq_of_harmonic (hQ : IsBrownianFamily Q)
    {A D : Set (EuclideanSpace ℝ (Fin d))} (hA : IsOpen A) (hD : IsOpen D)
    (hK : IsCompact (closure A)) (hAD : closure A ⊆ D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ A)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u D) (n : ℕ) :
    ∫ ω, u (ω.1 ((min (domainExitTime A ω) (((n : ℝ≥0) : WithTop ℝ≥0))).untopD 0)) ∂Q x = u x := by
  let σ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := fun ω ↦
    min (domainExitTime A ω) (((n : ℝ≥0) : WithTop ℝ≥0))
  have hσstop : IsStoppingTime (Filtration.pathRightCont Continuous) σ :=
    (isStoppingTime_domainExitTime hA).min_const (n : ℝ≥0)
  have hbdd : IsAEBoundedTime (Q x) σ :=
    ⟨(n : ℝ≥0), ae_of_all _ fun ω ↦ min_le_right _ _⟩
  have hpath : ∀ᵐ ω ∂Q x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ ω → ω.1 s ∈ closure A :=
    ae_mem_closure_min_domainExitTime hQ hA hx n
  have hDyn := integral_eval_stoppingTime_eq_of_contDiffOn hQ x hσstop hbdd
    hK hD hAD hu.contDiffOn hpath
  have hΔzero := laplacian_eq_zero_of_harmonicOnNhd hu
  have hzero : ∫ ω, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ ω},
      Laplacian.laplacian u (ω.1 s) ∂lebesgueNNReal ∂Q x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hpath] with ω hω
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    exact hΔzero _ (hAD (hω s hs.le))
  change ∫ ω, u (ω.1 ((σ ω).untopD 0)) ∂Q x = u x
  rw [hDyn, hzero]
  ring

/-- Capping an increasing sequence of extended nonnegative times by its index preserves its limit.
-/
private lemma tendsto_min_nat_of_monotone_iSup {a : ℕ → WithTop ℝ≥0}
    (hmono : Monotone a) :
    Tendsto (fun n : ℕ ↦ min (a n) (n : WithTop ℝ≥0)) atTop (𝓝 (⨆ n, a n)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have hex : ∃ n0, b < a n0 := by
      by_contra h
      push Not at h
      exact not_lt_of_ge (iSup_le h) hb
    obtain ⟨n0, hn0⟩ := hex
    have hb_top : b < ⊤ := lt_of_lt_of_le hn0 le_top
    obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hb_top)
    obtain ⟨n1, hn1⟩ := exists_nat_gt r
    refine (eventually_ge_atTop (max n0 n1)).mono fun n hn ↦ ?_
    have hn0' : n0 ≤ n := le_trans (le_max_left _ _) hn
    have hn1' : n1 ≤ n := le_trans (le_max_right _ _) hn
    have ha : (r : WithTop ℝ≥0) < a n := lt_of_lt_of_le hn0 (hmono hn0')
    have hrn : r < (n : ℝ≥0) := lt_of_lt_of_le hn1 (by exact_mod_cast hn1')
    have hnb : (r : WithTop ℝ≥0) < (n : WithTop ℝ≥0) := by exact_mod_cast hrn
    exact lt_min ha hnb
  · intro b hb
    by_cases htop : b = ⊤
    · subst htop
      refine Eventually.of_forall fun n ↦ ?_
      exact lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top (n : ℝ≥0))
    · refine Eventually.of_forall fun n ↦ ?_
      have han : a n ≤ ⨆ n, a n := le_iSup a n
      exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt han hb)

/-- A bounded Dirichlet solution agrees with the exit expectation at an interior point where
Brownian motion almost surely exits. -/
private lemma eq_exitExpectation_of_mem_of_bounded (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsDirichletSolution D f u)
    (hub : ∃ C, ∀ x ∈ closure D, |u x| ≤ C) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (hfinx : ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤) :
    u x = exitExpectation Q D f x := by
  classical
  obtain ⟨C, hC⟩ := hub
  obtain ⟨hAopen, hAcompact, hAclosure, hAstep, hAunion⟩ := openExhaustion_spec hD
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := openExhaustion D
  have hAmono : Monotone A := monotone_nat_of_le_succ hAstep
  have hxUnion : x ∈ ⋃ n, A n := by rwa [hAunion]
  obtain ⟨n0, hxn0⟩ := Set.mem_iUnion.1 hxUnion
  have hxA {n : ℕ} (hn : n0 ≤ n) : x ∈ A n := hAmono hn hxn0
  have hAsubclosure (n : ℕ) : closure (A n) ⊆ closure D :=
    (hAclosure n).trans subset_closure
  let σ : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := fun n ω ↦
    min (domainExitTime (A (n0 + n)) ω) (((n : ℝ≥0) : WithTop ℝ≥0))
  have hσstop (n : ℕ) : IsStoppingTime (Filtration.pathRightCont Continuous) (σ n) :=
    (isStoppingTime_domainExitTime (hAopen (n0 + n))).min_const (n : ℝ≥0)
  have hpath (n : ℕ) : ∀ᵐ ω ∂Q x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ σ n ω →
      ω.1 s ∈ closure (A (n0 + n)) :=
    ae_mem_closure_min_domainExitTime hQ (hAopen (n0 + n)) (hxA (Nat.le_add_right n0 n)) n
  have hpath_all : ∀ᵐ ω ∂Q x, ∀ (n : ℕ) (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ σ n ω →
      ω.1 s ∈ closure (A (n0 + n)) := ae_all_iff.2 hpath
  have hDyn (n : ℕ) : ∫ ω, u (ω.1 ((σ n ω).untopD 0)) ∂Q x = u x :=
    integral_eval_min_domainExitTime_eq_of_harmonic hQ (hAopen (n0 + n)) hD
      (hAcompact (n0 + n)) (hAclosure (n0 + n)) (hxA (Nat.le_add_right n0 n)) hu.harmonicOnNhd n
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let instQxProb : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
  have hstart : ∀ᵐ ω ∂Q x, ω.1 0 = x := hT.ae_eval_zero x
  have hsup (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (hω0 : ω.1 0 = x) :
      (⨆ n, domainExitTime (A n) ω) = domainExitTime D ω :=
    domainExitTime_eq_iSup_of_increasing hD hAopen hAstep hAunion (hω0 ▸ hx)
  have hlimFull (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (hω0 : ω.1 0 = x) :
      Tendsto (fun n ↦ domainExitTime (A n) ω) atTop (𝓝 (domainExitTime D ω)) := by
    rw [← hsup ω hω0]
    exact tendsto_atTop_iSup fun a b hab ↦ domainExitTime_le_of_subset (hAmono hab) ω
  have hσlim (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (hω0 : ω.1 0 = x) :
      Tendsto (fun n ↦ σ n ω) atTop (𝓝 (domainExitTime D ω)) := by
    have hmono : Monotone fun n ↦ domainExitTime (A (n0 + n)) ω := by
      intro a b hab
      exact domainExitTime_le_of_subset (hAmono (Nat.add_le_add_left hab n0)) ω
    have hnat : Tendsto (fun n : ℕ ↦ n0 + n) atTop atTop := by
      simpa only [Nat.add_comm] using tendsto_add_atTop_nat n0
    have hshift : Tendsto (fun n ↦ domainExitTime (A (n0 + n)) ω) atTop
        (𝓝 (domainExitTime D ω)) := (hlimFull ω hω0).comp hnat
    have hsupshift : (⨆ n, domainExitTime (A (n0 + n)) ω) = domainExitTime D ω :=
      tendsto_nhds_unique (tendsto_atTop_iSup hmono) hshift
    rw [← hsupshift]
    exact (tendsto_min_nat_of_monotone_iSup hmono).congr fun n ↦ by
      change min (domainExitTime (A (n0 + n)) ω) (n : WithTop ℝ≥0) =
        min (domainExitTime (A (n0 + n)) ω) (((n : ℝ≥0) : WithTop ℝ≥0))
      norm_cast
  have hulim (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (hω0 : ω.1 0 = x)
      (hfin : domainExitTime D ω < ⊤)
      (hpaths : ∀ (n : ℕ) (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ σ n ω → ω.1 s ∈ closure (A (n0 + n))) :
      Tendsto (fun n ↦ u (ω.1 ((σ n ω).untopD 0))) atTop
        (𝓝 (f (ω.1 ((domainExitTime D ω).untopD 0)))) := by
    have ht : Tendsto (fun n ↦ (σ n ω).untopD 0) atTop
        (𝓝 ((domainExitTime D ω).untopD 0)) :=
      (WithTop.tendsto_untopD 0 (ne_of_lt hfin)).comp (hσlim ω hω0)
    have hp : Tendsto (fun n ↦ ω.1 ((σ n ω).untopD 0)) atTop
        (𝓝 (ω.1 ((domainExitTime D ω).untopD 0))) := ω.2.continuousAt.tendsto.comp ht
    have hpwithin : Tendsto (fun n ↦ ω.1 ((σ n ω).untopD 0)) atTop
        (𝓝[closure D] ω.1 ((domainExitTime D ω).untopD 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hp, .of_forall fun n ↦ ?_⟩
      exact hAsubclosure _ (hpaths n _ (WithTop.coe_untopD_le _ _))
    have hfr : ω.1 ((domainExitTime D ω).untopD 0) ∈ frontier D :=
      domainExitTime_mem_frontier_of_mem hD (hω0 ▸ hx) hfin
    have htend := (hu.continuousOn _ (frontier_subset_closure hfr)).tendsto.comp hpwithin
    rwa [hu.eq_of_mem_frontier _ hfr] at htend
  let v : EuclideanSpace ℝ (Fin d) → ℝ := (closure D).indicator u
  have hv : Measurable v := by
    have h := hu.continuousOn.measurable_piecewise (continuousOn_const (c := (0 : ℝ))
      (s := (closure D)ᶜ)) isClosed_closure.measurableSet
    have he : (closure D).piecewise u (fun _ ↦ 0) = v := Set.piecewise_eq_indicator
    rwa [he] at h
  have heval (n : ℕ) : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 ((σ n ω).untopD 0) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_eval_time ((hσstop n).measurable'.untopD 0)
  have hIntLim : Tendsto (fun n ↦ ∫ ω, u (ω.1 ((σ n ω).untopD 0)) ∂Q x) atTop
      (𝓝 (∫ ω, f (ω.1 ((domainExitTime D ω).untopD 0)) ∂Q x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ ?_)
      (integrable_const C) (fun n ↦ ?_) ?_
    · refine ((hv.comp (heval n)).aestronglyMeasurable).congr ?_
      filter_upwards [hpath n] with ω hω
      have hm : ω.1 ((σ n ω).untopD 0) ∈ closure D :=
        hAsubclosure _ (hω _ (WithTop.coe_untopD_le _ _))
      exact Set.indicator_of_mem hm u
    · filter_upwards [hpath n] with ω hω
      exact hC _ (hAsubclosure _ (hω _ (WithTop.coe_untopD_le _ _)))
    · filter_upwards [hstart, hfinx, hpath_all] with ω hω0 hfin hpaths
      exact hulim ω hω0 hfin hpaths
  have hconst : Tendsto (fun n ↦ ∫ ω, u (ω.1 ((σ n ω).untopD 0)) ∂Q x) atTop (𝓝 (u x)) := by
    simp only [hDyn]
    exact tendsto_const_nhds
  have hux : u x = ∫ ω, f (ω.1 ((domainExitTime D ω).untopD 0)) ∂Q x :=
    tendsto_nhds_unique hconst hIntLim
  calc
    u x = ∫ ω, f (ω.1 ((domainExitTime D ω).untopD 0)) ∂Q x := hux
    _ = exitExpectation Q D f x := by
      unfold exitExpectation
      exact congrArg (fun μ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦
        ∫ ω, f (ω.1 ((domainExitTime D ω).untopD 0)) ∂μ)
        (Measure.restrict_eq_self_of_ae_mem hfinx).symm

/-- [kallenberg2021], Theorem 34.5 (ii): under almost-sure exit, the exit expectation is bounded
and is the unique bounded solution of the Dirichlet problem. -/
theorem eq_exitExpectation_of_isDirichletSolution_of_bounded (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hreg : HasRegularBoundary Q D) (hζ : ∀ x ∈ D, ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (frontier D))
    (hfb : ∃ C, ∀ x ∈ frontier D, |f x| ≤ C) :
    (∃ C, ∀ x ∈ closure D, |exitExpectation Q D f x| ≤ C) ∧
      ∀ u, IsDirichletSolution D f u → (∃ C, ∀ x ∈ closure D, |u x| ≤ C) →
        ∀ x ∈ closure D, u x = exitExpectation Q D f x := by
  obtain ⟨C, hC⟩ := hfb
  let g : EuclideanSpace ℝ (Fin d) → ℝ := (frontier D).indicator f
  have hgC : ∀ y, |g y| ≤ max C 0 := by
    intro y
    by_cases hy : y ∈ frontier D
    · simpa only [g, Set.indicator_of_mem hy] using (hC y hy).trans (le_max_left _ _)
    · simp [g, Set.indicator_of_notMem hy]
  refine ⟨⟨max C 0, ?_⟩, ?_⟩
  · intro x hx
    rw [exitExpectation_eq_indicator hQ hD hx]
    exact abs_exitExpectation_le hQ hgC x
  · intro u hu hub x hx
    by_cases hxD : x ∈ D
    · exact eq_exitExpectation_of_mem_of_bounded hQ hD hu hub hxD (hζ x hxD)
    · have hxfr : x ∈ frontier D := by
        rw [hD.frontier_eq]
        exact ⟨hx, hxD⟩
      have hsol := (isDirichletSolution_exitExpectation hQ hD hreg hf ⟨C, hC⟩).1
      exact (hu.eq_of_mem_frontier x hxfr).trans (hsol.eq_of_mem_frontier x hxfr).symm

end Kallenberg.Internal.PotentialTheory
