/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.CompactOperator
public import Kallenberg.Internal.StochasticGeometry.SpliceMartingale
-- opened for the private lemma `comap_past_le`
import all Kallenberg.Internal.StochasticGeometry.SpliceMartingale
import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Kallenberg.Internal.StochasticGeometry.StopPatching

/-! # Auxiliary results: Announcing the first hit of infinity and decoding rates

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`: a
random path in `S ∪ {∞}` that solves the martingale problem of the smooth functions with compact
support gives a maximal solution of the local martingale problem in `S`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.CompactRecovery

open CompactOperator DenseJets SpliceMartingale Kallenberg.Internal.StochasticCalculus

/-! ### Paths in the one-point compactification -/

section Paths

variable {S : Type*} [TopologicalSpace S]

/-- The first time at which the path `p` is at `∞`, equal to `⊤` if there is none. -/
private noncomputable def life (p : C(ℝ≥0, OnePoint S)) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | p t = OnePoint.infty})

/-- The point of `S` given by a point of `S ∪ {∞}`, with the default value `x₀` at `∞`. -/
private def dec (x₀ : S) (y : OnePoint S) : S := y.elim x₀ id

omit [TopologicalSpace S] in
private lemma coe_dec (x₀ : S) {y : OnePoint S} (h : y ≠ OnePoint.infty) : ((dec x₀ y : S) : OnePoint S) = y := by
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rfl

private lemma ne_infty_of_lt_life {p : C(ℝ≥0, OnePoint S)} {t : ℝ≥0} (h : (t : WithTop ℝ≥0) < life p) : p t ≠ OnePoint.infty :=
  fun h1 ↦ (show life p ≤ t from sInf_le ⟨t, h1, rfl⟩).not_gt h

private lemma life_cases (p : C(ℝ≥0, OnePoint S)) :
    (life p = ⊤ ∧ ∀ t, p t ≠ OnePoint.infty) ∨ ∃ z : ℝ≥0, life p = z ∧ p z = OnePoint.infty := by
  rcases Set.eq_empty_or_nonempty {t | p t = OnePoint.infty} with h | h
  · refine .inl ⟨by rw [life, h, Set.image_empty, sInf_empty], fun t ht ↦ ?_⟩
    exact (h ▸ (show t ∈ {t | p t = OnePoint.infty} from ht) : t ∈ (∅ : Set ℝ≥0))
  · have hc : IsClosed {t | p t = OnePoint.infty} := OnePoint.isClosed_infty.preimage p.continuous
    have hz := hc.csInf_mem h (OrderBot.bddBelow _)
    refine .inr ⟨sInf {t | p t = OnePoint.infty}, le_antisymm (sInf_le (Set.mem_image_of_mem _ hz)) (le_sInf ?_), hz⟩
    rintro _ ⟨t, ht, rfl⟩
    exact WithTop.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) ht)

private lemma lt_life {p : C(ℝ≥0, OnePoint S)} (hp : ∀ t, p t = OnePoint.infty → ∀ u, t ≤ u → p u = OnePoint.infty) {t : ℝ≥0}
    (h : p t ≠ OnePoint.infty) : (t : WithTop ℝ≥0) < life p := by
  rcases life_cases p with ⟨h1, -⟩ | ⟨z, h1, hz⟩
  · rw [h1]
    exact WithTop.coe_lt_top t
  · rw [h1, WithTop.coe_lt_coe]
    by_contra! h2
    exact h (hp z hz t h2)

private lemma exists_lt_notMem [T2Space S] {p : C(ℝ≥0, OnePoint S)} (h0 : p 0 ≠ OnePoint.infty) {z : ℝ≥0} (hz : p z = OnePoint.infty)
    {K : Set S} (hK : IsCompact K) : ∃ s < z, p s ∉ ((↑) '' K : Set (OnePoint S)) := by
  have hU : IsOpen (((↑) '' K : Set (OnePoint S))ᶜ) := OnePoint.isOpen_compl_image_coe.2 ⟨hK.isClosed, hK⟩
  have hz0 : 0 < z := pos_iff_ne_zero.2 fun h ↦ h0 (h ▸ hz)
  have hm : p ⁻¹' ((↑) '' K : Set (OnePoint S))ᶜ ∈ 𝓝 z := (hU.preimage p.continuous).mem_nhds (by
    rw [Set.mem_preimage, hz]
    exact OnePoint.infty_notMem_image_coe)
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hm ⟨0, hz0⟩
  obtain ⟨s, h1, h2⟩ := exists_between hl
  exact ⟨s, h2, hsub ⟨h1, h2.le⟩⟩

/-- The open subset of `S ∪ {∞}` given by the interior of `K`. -/
private def lvl (K : Set S) : Set (OnePoint S) := (↑) '' interior K

private lemma isOpen_lvl (K : Set S) : IsOpen (lvl K) := OnePoint.isOpen_image_coe.2 isOpen_interior

private lemma cut_lt_life [T2Space S] {p : C(ℝ≥0, OnePoint S)} (h0 : p 0 ≠ OnePoint.infty) {K : Set S} (hK : IsCompact K) (h : ℝ≥0) :
    (cut (lvl K) h p : WithTop ℝ≥0) < life p := by
  rcases life_cases p with ⟨h1, -⟩ | ⟨z, h1, hz⟩
  · rw [h1]
    exact WithTop.coe_lt_top _
  · obtain ⟨s, hs, hsK⟩ := exists_lt_notMem h0 hz hK
    rw [h1, WithTop.coe_lt_coe]
    refine lt_of_le_of_lt ((cut_le_iff (isOpen_lvl K) h s p).2 (.inr ⟨s, le_rfl, fun h2 ↦ hsK ?_⟩)) hs
    exact Set.image_mono interior_subset h2

private lemma mem_of_le_cut [T2Space S] {p : C(ℝ≥0, OnePoint S)} {K : Set S} (hK : IsCompact K) {h : ℝ≥0} (h0 : 0 < cut (lvl K) h p) {t : ℝ≥0}
    (ht : t ≤ cut (lvl K) h p) : p t ∈ ((↑) '' K : Set (OnePoint S)) := by
  have hc : IsClosed (p ⁻¹' ((↑) '' K : Set (OnePoint S))) := (OnePoint.isClosed_image_coe.2 ⟨hK.isClosed, hK⟩).preimage p.continuous
  have h1 : Set.Iio (cut (lvl K) h p) ⊆ p ⁻¹' ((↑) '' K : Set (OnePoint S)) := by
    intro s hs
    by_contra h2
    exact (not_le.2 hs) ((cut_le_iff (isOpen_lvl K) h s p).2 (.inr ⟨s, le_rfl, fun h3 ↦ h2 (Set.image_mono interior_subset h3)⟩))
  have h2 := closure_minimal h1 hc
  rw [closure_Iio' (show (Set.Iio (cut (lvl K) h p)).Nonempty from ⟨0, h0⟩)] at h2
  exact h2 ht

private lemma cut_mono (K : CompactExhaustion S) (p : C(ℝ≥0, OnePoint S)) : Monotone fun n : ℕ ↦ cut (lvl (K n)) n p := by
  intro m n hmn
  refine (cut_le_iff (isOpen_lvl _) _ _ p).2 ?_
  rcases (cut_le_iff (isOpen_lvl (K n)) n _ p).1 le_rfl with h | ⟨s, hs, h⟩
  · exact .inl ((Nat.cast_le.2 hmn).trans h)
  · exact .inr ⟨s, hs, fun h1 ↦ h (Set.image_mono (interior_mono (K.subset hmn)) h1)⟩

private lemma tendsto_cut [T2Space S] (K : CompactExhaustion S) {p : C(ℝ≥0, OnePoint S)}
    (hp : ∀ t, p t = OnePoint.infty → ∀ u, t ≤ u → p u = OnePoint.infty) (h0 : p 0 ≠ OnePoint.infty) :
    Tendsto (fun n : ℕ ↦ (cut (lvl (K n)) n p : WithTop ℝ≥0)) atTop (𝓝 (life p)) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ .of_forall fun n ↦ (cut_lt_life h0 (K.isCompact n) n).trans hb⟩
  lift b to ℝ≥0 using (hb.trans_le le_top).ne
  have h1 : p '' Set.Icc 0 b ⊆ Set.range ((↑) : S → OnePoint S) := by
    rintro _ ⟨s, hs, rfl⟩
    exact OnePoint.ne_infty_iff_exists.1 fun h ↦ ne_infty_of_lt_life hb (hp s h b hs.2)
  have h2 : IsCompact (((↑) : S → OnePoint S) ⁻¹' (p '' Set.Icc 0 b)) :=
    (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff h1).2 (isCompact_Icc.image p.continuous)
  obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact h2
  obtain ⟨M, hM⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop (max (N + 1) M)] with n hn
  rw [WithTop.coe_lt_coe]
  by_contra! h3
  rcases (cut_le_iff (isOpen_lvl _) _ _ p).1 h3 with h | ⟨s, hs, h⟩
  · exact (hM.trans_le (Nat.cast_le.2 ((le_max_right _ _).trans hn))).not_ge h
  · have h4 : p s ∈ p '' Set.Icc 0 b := ⟨s, ⟨zero_le, hs⟩, rfl⟩
    obtain ⟨x, hx⟩ := h1 h4
    refine h ⟨x, ?_, hx⟩
    exact interior_mono (K.subset ((le_max_left _ _).trans hn)) (K.subset_interior_succ N (hN (by rw [Set.mem_preimage, hx]; exact h4)))

private lemma measurable_elim [T1Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] (r : ℝ) {g : S → ℝ} (hg : Continuous g) :
    Measurable fun y : OnePoint S ↦ y.elim r g := by
  refine measurable_of_measurable_on_compl_singleton OnePoint.infty ?_
  have h : ContinuousOn (fun y : OnePoint S ↦ y.elim r g) {y | y ≠ OnePoint.infty} := by
    intro y hy
    obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hy
    exact ((OnePoint.continuousAt_coe (f := fun y : OnePoint S ↦ y.elim r g)).2 (hg.continuousAt (x := x))).continuousWithinAt
  exact (continuousOn_iff_continuous_domRestrict.1 h).measurable

end Paths

/-! ### Adapted random paths -/

section Adapted

variable {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {Y : Ω → C(ℝ≥0, OnePoint S)}

private lemma isStoppingTime_cut (hY : Adapted 𝓕 fun t ω ↦ Y ω t) {U : Set (OnePoint S)} (hU : IsOpen U) (h : ℝ≥0) :
    IsStoppingTime 𝓕 fun ω ↦ (cut U h (Y ω) : WithTop ℝ≥0) := by
  have : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  intro t
  exact comap_past_le (m := 𝓕 t) (F := Y) (fun s hs ↦ (hY s).mono (𝓕.mono hs) le_rfl) _ ⟨_, (cut_stop U hU h).1 t, rfl⟩

private lemma isStronglyProgressive_elim (hY : Adapted 𝓕 fun t ω ↦ Y ω t) (r : ℝ) {g : S → ℝ} (hg : Continuous g) :
    IsStronglyProgressive 𝓕 fun t ω ↦ (Y ω t).elim r g := by
  have : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  have h := (hY.stronglyAdapted.isStronglyProgressive_of_continuous fun ω ↦ (Y ω).continuous).isProgressive
  have h1 : IsProgressive 𝓕 fun t ω ↦ (Y ω t).elim r g := fun t ↦ (measurable_elim r hg).comp (h t)
  exact h1.isStronglyProgressive

end Adapted

/-! ### The stopped problem -/

section Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A tensor that is nonnegative on the nonnegative forms has the same value at a form and at its
transpose. -/
private lemma symm_of_nonneg {x : S} (c : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hn : ∀ b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, (∀ u, 0 ≤ b u u) → 0 ≤ c b)
    (b b' : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (h : ∀ u v, b' u v = b v u) : c b' = c b := by
  have h1 := hn (b' - b) fun u ↦ by simp [h]
  have h2 := hn (b - b') fun u ↦ by simp [h]
  rw [map_sub] at h1 h2
  linarith

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}

open scoped Classical in
/-- The function `g` along the decoded path, up to the time `σ` and before the first time at `∞`,
and `0` afterwards. -/
private noncomputable def msk (x₀ : S) (Y : Ω → C(ℝ≥0, OnePoint S)) (σ : Ω → ℝ≥0) (g : S → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : WithTop ℝ≥0) < life (Y ω) ∧ (t : WithTop ℝ≥0) ≤ σ ω then g (dec x₀ (Y ω t)) else 0

omit [ChartedSpace H S] in
/-- The masked function is integrable on bounded intervals if the path stays in a compact set up to
the time `σ`. -/
private lemma integrableOn_msk {x₀ : S} {Y : Ω → C(ℝ≥0, OnePoint S)} {σ : Ω → ℝ≥0} {K : Set S} (hK : IsCompact K)
    (hin : ∀ᵐ ω ∂P, 0 < σ ω → ∀ t ≤ σ ω, Y ω t ∈ ((↑) '' K : Set (OnePoint S))) {g : S → ℝ} (hg : Continuous g)
    (hp : IsStronglyProgressive 𝓕 (msk x₀ Y σ g)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ msk x₀ Y σ g s ω) (Set.Ioc 0 t) lebesgueNNReal := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  filter_upwards [hin] with ω h t
  have hfin : lebesgueNNReal (Set.Ioc 0 t) < ⊤ := by simp [Internal.JumpProcess.lebesgueNNReal_Ioc]
  refine Measure.integrableOn_of_bounded (M := max C 0) hfin.ne (measurable_section_of_isStronglyProgressive hp ω).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦ ?_)
  rw [msk]
  split_ifs with h1
  · have h2 : s ≤ σ ω := WithTop.coe_le_coe.1 h1.2
    obtain ⟨x, hx, hxs⟩ := h (hs.1.trans_le h2) s h2
    rw [← hxs]
    exact (hC x hx).trans (le_max_left _ _)
  · simp

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

omit [BoundarylessManifold I S] in
/-- The increments of a test function that agrees with `f` near the compact set `K`, stopped at `σ`,
give the martingale of `f`. -/
private lemma martingale_msk (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c) {Y : Ω → C(ℝ≥0, OnePoint S)}
    (hY : Full D a c 𝓕 P Y) (x₀ : S) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω ↦ (σ ω : WithTop ℝ≥0)) {K : Set S} (hK : IsCompact K)
    (hlt : ∀ᵐ ω ∂P, (σ ω : WithTop ℝ≥0) < life (Y ω))
    (hin : ∀ᵐ ω ∂P, 0 < σ ω → ∀ t ≤ σ ω, Y ω t ∈ ((↑) '' K : Set (OnePoint S))) (f : C^∞⟮I, S; ℝ⟯) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (stoppedProcess (fun t ω ↦ dec x₀ (Y ω t)) (fun ω ↦ (σ ω : WithTop ℝ≥0)) t ω) -
      ∫ s in Set.Ioc 0 t, msk x₀ Y σ (op D a c f) s ω ∂lebesgueNNReal := by
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨q, hq, -, -, hq1⟩ := SmoothCutoff.cutoff I hK isOpen_univ (Set.subset_univ K)
  let F : C^∞⟮I, S; ℝ⟯ := q * f
  have hF : HasCompactSupport F := by
    change HasCompactSupport ((q : S → ℝ) * (f : S → ℝ))
    exact hq.mul_right
  have hFf : ∀ x ∈ K, (F : S → ℝ) =ᶠ[𝓝 x] f := fun x hx ↦ by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hq1 x hx] with y hy
    change q y * f y = f y
    rw [hy, one_mul]
  let F' : BoundedContinuousFunction (OnePoint S) ℝ := .mkOfCompact ⟨_, continuous_elim F.contMDiff.continuous hF⟩
  let G' : BoundedContinuousFunction (OnePoint S) ℝ := .mkOfCompact ⟨_, continuous_elim_op D a c hc F hF⟩
  have hcont (ω : Ω) : Continuous fun t ↦ inc F (op D a c F) t (Y ω) := continuous_J F' G' (Y ω)
  have hN := martingale_stoppedProcess_of_rc h𝓕 (hY.2.2 F hF) (.of_forall fun ω ↦ (hcont ω).isRightContinuous) hσ
  have hN' : IsContinuousLocalMartingale 𝓕 P
      (stoppedProcess (fun t ω ↦ inc F (op D a c F) t (Y ω)) fun ω ↦ (σ ω : WithTop ℝ≥0)) :=
    ⟨isLocalMartingale_of_martingale hN, .of_forall fun ω ↦
      continuous_stoppedProcess (M := fun t ω ↦ inc F (op D a c F) t (Y ω)) (hcont ω) _⟩
  have hξ : Measurable[𝓕 0] fun ω ↦ f (dec x₀ (Y ω 0)) := by
    have h := ((isStronglyProgressive_elim hY.1 (f x₀) f.contMDiff.continuous).stronglyAdapted 0).measurable
    convert h using 2 with ω
    cases Y ω 0 <;> rfl
  refine IsContinuousLocalMartingale.congr h𝓕 (IsContinuousLocalMartingale.add h𝓕 hN' (isCovariation_const (P := P) (𝓕 := 𝓕) hξ).1) ?_
  filter_upwards [hlt, hin] with ω h1 h2 t
  simp only [stoppedProcess, untopA_min_coe]
  rcases eq_or_ne (σ ω) 0 with h0 | h0
  · have h3 : ∫ s in Set.Ioc 0 t, msk x₀ Y σ (op D a c f) s ω ∂lebesgueNNReal = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [msk, ite_eq_right]
      rintro ⟨-, h4⟩
      rw [h0, WithTop.coe_le_coe] at h4
      exact hs.1.not_ge h4
    rw [h3, h0, min_eq_right zero_le, inc_zero, zero_add, sub_zero]
  · have h3 := h2 (pos_iff_ne_zero.2 h0)
    have h4 (s : ℝ≥0) (hs : s ≤ σ ω) : ∃ x ∈ K, (x : OnePoint S) = Y ω s := h3 s hs
    have h5 : ∫ s in Set.Ioc 0 t, msk x₀ Y σ (op D a c f) s ω ∂lebesgueNNReal =
        ∫ s in Set.Ioc 0 (min t (σ ω)), (Y ω s).elim 0 (op D a c F) ∂lebesgueNNReal := by
      have h6 : (fun s ↦ msk x₀ Y σ (op D a c f) s ω) = (Set.Iic (σ ω)).indicator fun s ↦ (Y ω s).elim 0 (op D a c F) := by
        funext s
        by_cases hs : s ≤ σ ω
        · obtain ⟨x, hx, hxs⟩ := h4 s hs
          have hs' : (s : WithTop ℝ≥0) ≤ σ ω := WithTop.coe_le_coe.2 hs
          rw [Set.indicator_of_mem (show s ∈ Set.Iic (σ ω) from hs), msk, ite_eq_left ⟨hs'.trans_lt h1, hs'⟩, ← hxs]
          exact ((calculus D a c hc F).2.2 f x (hFf x hx)).symm
        · rw [Set.indicator_of_notMem (show s ∉ Set.Iic (σ ω) from hs), msk, ite_eq_right fun h ↦ hs (WithTop.coe_le_coe.1 h.2)]
      have h7 : Set.Ioc 0 t ∩ Set.Iic (σ ω) = Set.Ioc 0 (min t (σ ω)) := by
        ext s
        simp
      rw [h6, setIntegral_indicator measurableSet_Iic, h7]
    obtain ⟨x, hx, hxs⟩ := h4 (min t (σ ω)) (min_le_right _ _)
    obtain ⟨y, hy, hys⟩ := h4 0 zero_le
    rw [h5, inc, ← hxs, ← hys]
    change F x - F y - _ + f y = f x - _
    rw [(hFf x hx).self_of_nhds, (hFf y hy).self_of_nhds]
    ring

omit [BoundarylessManifold I S] in
open scoped Classical in
/-- The stopped decoded path solves the local martingale problem, with the rates `a` and `c` up to
the time `σ i`, and `0` afterwards. -/
private lemma stopped_solution (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) {Y : Ω → C(ℝ≥0, OnePoint S)}
    (hY : Full D a c 𝓕 P Y) (x₀ : S) {σ : ℕ → Ω → ℝ≥0}
    (hs : IsAnnouncedBy 𝓕 P (fun ω ↦ life (Y ω)) fun n ω ↦ (σ n ω : WithTop ℝ≥0)) (i : ℕ) {K : Set S} (hK : IsCompact K)
    (hlt : ∀ᵐ ω ∂P, (σ i ω : WithTop ℝ≥0) < life (Y ω))
    (hin : ∀ᵐ ω ∂P, 0 < σ i ω → ∀ t ≤ σ i ω, Y ω t ∈ ((↑) '' K : Set (OnePoint S))) :
    IsRateMartingaleProblemSolution D 𝓕 P (stoppedProcess (fun t ω ↦ dec x₀ (Y ω t)) fun ω ↦ (σ i ω : WithTop ℝ≥0))
      (fun t ω ↦ if (t : WithTop ℝ≥0) < life (Y ω) ∧ (t : WithTop ℝ≥0) ≤ σ i ω then
        a (stoppedProcess (fun t ω ↦ dec x₀ (Y ω t)) (fun ω ↦ (σ i ω : WithTop ℝ≥0)) t ω) else 0)
      (fun t ω ↦ if (t : WithTop ℝ≥0) < life (Y ω) ∧ (t : WithTop ℝ≥0) ≤ σ i ω then
        c (stoppedProcess (fun t ω ↦ dec x₀ (Y ω t)) (fun ω ↦ (σ i ω : WithTop ℝ≥0)) t ω) else 0) := by
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  set X : ℝ≥0 → Ω → S := fun t ω ↦ dec x₀ (Y ω t) with hX
  set τ : Ω → WithTop ℝ≥0 := fun ω ↦ (σ i ω : WithTop ℝ≥0) with hτ
  have hprog {g : S → ℝ} (hg : Continuous g) : IsStronglyProgressive 𝓕 (msk x₀ Y (σ i) g) := by
    convert StopPatching.mask h𝓕 hs i (isStronglyProgressive_elim hY.1 (g x₀) hg) using 1
    funext t ω
    rw [msk]
    congr 1
    cases Y ω t <;> rfl
  have hint {g : S → ℝ} (hg : Continuous g) := integrableOn_msk (P := P) hK hin hg (hprog hg)
  have hda (f : C^∞⟮I, S; ℝ⟯) : Continuous fun x ↦ mvfderiv I f x (a x) := (contMDiff_mvfderiv_apply a f).continuous
  have hcb (b : SmoothBilinearForm I S) : Continuous fun x ↦ c x (b x) := (hc b).continuous
  have hA (f : C^∞⟮I, S; ℝ⟯) : (fun t ω ↦ mvfderiv I f (stoppedProcess X τ t ω)
      (if (t : WithTop ℝ≥0) < life (Y ω) ∧ (t : WithTop ℝ≥0) ≤ τ ω then a (stoppedProcess X τ t ω) else 0)) =
        msk x₀ Y (σ i) fun x ↦ mvfderiv I f x (a x) := by
    funext t ω
    rw [msk]
    split_ifs with h
    · exact congrArg (fun x ↦ mvfderiv I f x (a x)) (stoppedProcess_eq_of_le h.2)
    · exact map_zero _
  have hC (b : SmoothBilinearForm I S) : (fun (t : ℝ≥0) ω ↦
      (if (t : WithTop ℝ≥0) < life (Y ω) ∧ (t : WithTop ℝ≥0) ≤ τ ω then c (stoppedProcess X τ t ω) else 0) (b (stoppedProcess X τ t ω))) =
        msk x₀ Y (σ i) fun x ↦ c x (b x) := by
    funext t ω
    rw [msk]
    split_ifs with h
    · exact congrArg (fun x ↦ c x (b x)) (stoppedProcess_eq_of_le h.2)
    · rfl
  have hM (f : C^∞⟮I, S; ℝ⟯) := martingale_msk h𝓕 D a c hc hY x₀ (hs.isStoppingTime i) hK hlt hin f
  have hop (f : C^∞⟮I, S; ℝ⟯) : msk x₀ Y (σ i) (op D a c f) = fun t ω ↦ 1 / 2 * msk x₀ Y (σ i) (fun x ↦ c x (D.hessian f x)) t ω +
      msk x₀ Y (σ i) (fun x ↦ mvfderiv I f x (a x)) t ω := by
    funext t ω
    simp only [msk]
    split_ifs
    · rfl
    · simp
  have hfin {g : S → ℝ} (hg : Continuous g) :
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖msk x₀ Y (σ i) g s ω‖ₑ ∂lebesgueNNReal < ⊤ := by
    filter_upwards [hint hg] with ω h t using (h t).2
  refine ⟨⟨?_, fun f ↦ ?_⟩, fun t ω b b' h ↦ ?_, fun f ↦ ?_, fun b ↦ ?_, fun f ↦ ?_, fun b ↦ ?_, fun f ↦ ?_⟩
  · filter_upwards [hlt] with ω h
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
    have h1 : Continuous fun t ↦ Y ω (min t (σ i ω)) := (Y ω).continuous.comp (continuous_id.min continuous_const)
    refine h1.congr fun t ↦ ?_
    simp only [Function.comp_apply, stoppedProcess, hτ, untopA_min_coe, hX]
    exact (coe_dec x₀ (ne_infty_of_lt_life ((WithTop.coe_le_coe.2 (min_le_right _ _)).trans_lt h))).symm
  · have hop' : Continuous (op D a c f) := (calculus D a c hc f).1.continuous
    refine ⟨_, _, RateProblem.decomposition ?_ (hprog hop') (hint hop') (hM f)⟩
    have h := (isStronglyProgressive_elim hY.1 (f x₀) f.contMDiff.continuous).stronglyAdapted_stoppedProcess (hs.isStoppingTime i)
    refine StronglyAdapted.adapted ?_
    convert h using 1
    funext t ω
    simp only [stoppedProcess, hX]
    cases Y ω _ <;> rfl
  · split_ifs
    · exact symm_of_nonneg _ (hn _) b b' h
    · rfl
  · rw [hA]
    exact hprog (hda f)
  · rw [hC]
    exact hprog (hcb b)
  · have h := hfin (hda f)
    rw [← hA] at h
    exact h
  · have h := hfin (hcb b)
    rw [← hC] at h
    exact h
  · have h := hM f
    rw [hop, ← hA, ← hC] at h
    exact h

/-- A random path `Y` in `S ∪ {∞}` that starts in `S` and solves the martingale problem of the
operator `f ↦ ½ c(∇f) + df(a)` on the smooth functions with compact support comes from a maximal
solution of the local martingale problem with the rates `a` and `c`: the lifetime `ζ` is the first
time at `∞`, and `Y` is the solution `X` sent to `∞` from the time `ζ` on. -/
theorem recover [MeasurableSpace S] [BorelSpace S] (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b)
    (Y : Ω → C(ℝ≥0, OnePoint S)) (hY : Full D a c 𝓕 P Y) (h0 : ∀ᵐ ω ∂P, Y ω 0 ≠ OnePoint.infty) :
    ∃ (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S), IsMaximalRateSolution D a c 𝓕 P ζ X ∧ ∀ᵐ ω ∂P, ∀ t, Y ω t = killedProcess ζ X t ω := by
  classical
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have : SigmaCompactSpace S := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨ω₀, hω₀⟩ := h0.exists
  obtain ⟨x₀, -⟩ := OnePoint.ne_infty_iff_exists.1 hω₀
  let K : CompactExhaustion S := CompactExhaustion.choice S
  let σ : ℕ → Ω → ℝ≥0 := fun n ω ↦ cut (lvl (K n)) n (Y ω)
  have habs : ∀ᵐ ω ∂P, ∀ t, Y ω t = OnePoint.infty → ∀ u, t ≤ u → Y ω u = OnePoint.infty := by
    filter_upwards [hY.2.1] with ω h t ht u hu using h.absorbing t (.inl ht) u hu
  have hlt (n : ℕ) : ∀ᵐ ω ∂P, (σ n ω : WithTop ℝ≥0) < life (Y ω) := by
    filter_upwards [h0] with ω h using cut_lt_life h (K.isCompact n) n
  have hs : IsAnnouncedBy 𝓕 P (fun ω ↦ life (Y ω)) fun n ω ↦ (σ n ω : WithTop ℝ≥0) := by
    refine ⟨fun n ↦ isStoppingTime_cut hY.1 (isOpen_lvl _) n, .of_forall fun ω m n hmn ↦ WithTop.coe_le_coe.2 (cut_mono K (Y ω) hmn), ?_, ?_⟩
    · filter_upwards [habs, h0] with ω h1 h2 using tendsto_cut K h1 h2
    · filter_upwards [ae_all_iff.2 hlt] with ω h _ using h
  have hsol := fun n : ℕ ↦ (isLocalDrift_and_isLocalDiffusionRate_iff h𝓕).2 (stopped_solution h𝓕 D a c hc hn hY x₀ hs n (K.isCompact n) (hlt n)
    (.of_forall fun ω h t ht ↦ mem_of_le_cut (K.isCompact n) h ht))
  obtain ⟨X, hX⟩ : ∃ X : ℝ≥0 → Ω → S, (fun t ω ↦ dec x₀ (Y ω t)) = X := ⟨_, rfl⟩
  rw [hX] at hsol
  have hXY (t : ℝ≥0) (ω : Ω) (h : (t : WithTop ℝ≥0) < life (Y ω)) : (X t ω : OnePoint S) = Y ω t := by
    rw [← hX]
    exact coe_dec x₀ (ne_infty_of_lt_life h)
  have hA (n : ℕ) (f : C^∞⟮I, S; ℝ⟯) (t : ℝ≥0) (ω : Ω) : mvfderiv I f (stoppedProcess X (fun ω ↦ (σ n ω : WithTop ℝ≥0)) t ω)
      (if (t : WithTop ℝ≥0) < life (Y ω) ∧ (t : WithTop ℝ≥0) ≤ σ n ω then a (stoppedProcess X (fun ω ↦ (σ n ω : WithTop ℝ≥0)) t ω) else 0) =
        if (t : WithTop ℝ≥0) < life (Y ω) ∧ (t : WithTop ℝ≥0) ≤ σ n ω then mvfderiv I f (X t ω) (a (X t ω)) else 0 := by
    split_ifs with h
    · exact congrArg (fun x ↦ mvfderiv I f x (a x)) (stoppedProcess_eq_of_le h.2)
    · exact map_zero _
  have hC (n : ℕ) (b : SmoothBilinearForm I S) (t : ℝ≥0) (ω : Ω) :
      (if (t : WithTop ℝ≥0) < life (Y ω) ∧ (t : WithTop ℝ≥0) ≤ σ n ω then c (stoppedProcess X (fun ω ↦ (σ n ω : WithTop ℝ≥0)) t ω) else 0)
        (b (stoppedProcess X (fun ω ↦ (σ n ω : WithTop ℝ≥0)) t ω)) =
        if (t : WithTop ℝ≥0) < life (Y ω) ∧ (t : WithTop ℝ≥0) ≤ σ n ω then c (X t ω) (b (X t ω)) else 0 := by
    split_ifs with h
    · exact congrArg (fun x ↦ c x (b x)) (stoppedProcess_eq_of_le h.2)
    · rfl
  refine ⟨fun ω ↦ life (Y ω), X, ⟨⟨_, hs, fun n ↦ ⟨(hsol n).1.isManifoldSemimartingale, fun f ↦ ⟨?_, ?_, ?_⟩⟩⟩,
    ⟨fun t ω _ b b' h ↦ symm_of_nonneg _ (hn _) b b' h, _, hs, fun n b ↦ ⟨?_, ?_, ?_⟩⟩, ?_, ?_⟩, ?_⟩
  · simpa only [hA] using (hsol n).1.isStronglyProgressive f
  · simpa only [hA] using (hsol n).1.lintegral_lt_top f
  · simpa only [hA] using (hsol n).1.exists_covariation f
  · simpa only [hC] using (hsol n).2.isStronglyProgressive b
  · simpa only [hC] using (hsol n).2.lintegral_lt_top b
  · simpa only [hC] using (hsol n).2.isManifoldCovariation b
  · filter_upwards [hlt 0] with ω h using zero_le.trans_lt h
  · filter_upwards [h0] with ω h hne L hL
    rcases life_cases (Y ω) with ⟨h1, -⟩ | ⟨z, h1, hz⟩
    · exact absurd h1 hne
    · obtain ⟨s, hsz, hsL⟩ := exists_lt_notMem h hz hL
      have h2 : (s : WithTop ℝ≥0) < life (Y ω) := by
        rw [h1]
        exact WithTop.coe_lt_coe.2 hsz
      exact ⟨s, h2, fun h3 ↦ hsL ⟨_, h3, hXY s ω h2⟩⟩
  · filter_upwards [habs] with ω h t
    rw [killedProcess]
    split_ifs with h1
    · exact (hXY t ω h1).symm
    · by_contra h2
      exact h1 (lt_life h h2)

end Problem

end Kallenberg.Internal.StochasticGeometry.CompactRecovery
