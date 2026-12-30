/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathCompactness
public import Kallenberg.Internal.FunctionalConvergence.GridApproximation
public import Kallenberg.Internal.FunctionalConvergence.PartitionTransport
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Auxiliary results: Identification by finite observations

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathTightness`.

A path is approximated, for the relations `LogWindows.rel`, by the step paths built from its values
on finite grids. It follows that a tight sequence of càdlàg processes converges in distribution as
soon as its finite-dimensional distributions converge along a dense set of times. Neither the
completeness nor the separability of the path space is used. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence.GridSeparation

section Windows

variable {S : Type*} [PseudoMetricSpace S]

/-- The `n`-th window: `y` is `1 / (n + 1)`-close to `x` on the ball of radius `n`. -/
private def Win (n : ℕ) (x y : CadlagMap ℝ≥0 S) : Prop :=
  LogWindows.rel (n : ℝ) (1 / ((n : ℝ) + 1)) x y

private lemma win_mono {m n : ℕ} (h : m ≤ n) {x y : CadlagMap ℝ≥0 S} (hxy : Win n x y) : Win m x y :=
  LogWindows.rel_mono (Nat.cast_le.2 h) (Nat.one_div_le_one_div h) hxy

private lemma win_refl (n : ℕ) (x : CadlagMap ℝ≥0 S) : Win n x x :=
  LogWindows.rel_refl _ (by positivity) x

/-- The index of a window whose third iterate is contained in the `n`-th window. -/
private abbrev fine (n : ℕ) : ℕ := 3 * n + 6

private lemma fine_bound (n : ℕ) : 1 / (((fine n : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) / 3 := by
  rw [div_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  push_cast
  linarith

private lemma win_symm {n : ℕ} {x y : CadlagMap ℝ≥0 S} (h : Win (fine n) x y) : Win n y x := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  refine LogWindows.rel_symm (LogWindows.rel_mono ?_ ?_ h)
  · push_cast
    linarith
  · linarith [fine_bound n]

private lemma win_trans {n : ℕ} {x y z w : CadlagMap ℝ≥0 S} (h : Win (fine n) x y) (h' : Win (fine n) y z) (h'' : Win (fine n) z w) :
    Win n x w := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h2 := fine_bound n
  have hL : (n : ℝ) + 2 ≤ (fine n : ℕ) := by
    push_cast
    linarith
  have h3 := LogWindows.rel_trans (LogWindows.rel_mono (L' := (n : ℝ)) (by linarith) h2 h) (LogWindows.rel_mono (by linarith) h2 h')
  have h4 := LogWindows.rel_trans h3 (LogWindows.rel_mono (by linarith) h2 h'')
  exact LogWindows.rel_mono le_rfl (by linarith) h4

private lemma nhds_basis (x : CadlagMap ℝ≥0 S) :
    (𝓝 x).HasBasis (fun p : ℝ × ℝ ↦ 0 < p.2) fun p ↦ {y | LogWindows.rel p.1 p.2 x y} := by
  obtain ⟨U, hU, -, hb⟩ := LogWindows.exists_uniformSpace_skorohodTopology (S := S) ClockFit.axis_nnreal
  have h := @nhds_basis_uniformity' _ _ U _ _ hb x
  rw [← hU] at h
  exact h

private lemma win_mem_nhds (n : ℕ) (x : CadlagMap ℝ≥0 S) : {y | Win n x y} ∈ 𝓝 x :=
  (nhds_basis x).mem_of_mem (i := ((n : ℝ), 1 / ((n : ℝ) + 1))) (by positivity)

private lemma exists_win_subset {x : CadlagMap ℝ≥0 S} {O : Set (CadlagMap ℝ≥0 S)} (hO : O ∈ 𝓝 x) : ∃ n, {y | Win n x y} ⊆ O := by
  obtain ⟨p, hp, h⟩ := (nhds_basis x).mem_iff.1 hO
  obtain ⟨n, hn⟩ := exists_nat_ge p.1
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hp
  refine ⟨max n m, fun y hy ↦ h (LogWindows.rel_mono (hn.trans (Nat.cast_le.2 (le_max_left n m))) ?_ hy)⟩
  exact (Nat.one_div_le_one_div (le_max_right n m)).trans hm.le

/-- The paths whose whole `n`-th window is contained in `O`. -/
private def core (n : ℕ) (O : Set (CadlagMap ℝ≥0 S)) : Set (CadlagMap ℝ≥0 S) :=
  {x | ∀ y, Win n x y → y ∈ O}

private lemma core_mono (O : Set (CadlagMap ℝ≥0 S)) : Monotone fun n ↦ core n O :=
  fun _ _ h _ hx y hy ↦ hx y (win_mono h hy)

private lemma iUnion_core {O : Set (CadlagMap ℝ≥0 S)} (hO : IsOpen O) : ⋃ n, core n O = O := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun n x hx ↦ hx x (win_refl n x)) fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := exists_win_subset (hO.mem_nhds hx)
  exact Set.mem_iUnion.2 ⟨n, hn⟩

/-- A path close to a path of a core is in the interior of a larger core. -/
private lemma mem_interior_core {n : ℕ} {O : Set (CadlagMap ℝ≥0 S)} {x s : CadlagMap ℝ≥0 S} (hx : x ∈ core n O) (h : Win (fine n) x s) :
    s ∈ interior (core (fine n) O) :=
  mem_interior_iff_mem_nhds.2 (mem_of_superset (win_mem_nhds (fine n) s) fun _ hz y hy ↦ hx y (win_trans h hz hy))

private lemma mem_of_win_core {n : ℕ} {O : Set (CadlagMap ℝ≥0 S)} {y s : CadlagMap ℝ≥0 S} (hs : s ∈ core n O) (h : Win (fine n) y s) :
    y ∈ O :=
  hs y (win_symm h)

private lemma approx_win {A : Set ℝ≥0} (ha : Dense A) (n : ℕ) {h : ℝ} (hh : 0 < h) :
    ∃ (G : Finset ℝ≥0) (hg : G.Nonempty), (∀ r ∈ G, r ∈ A) ∧ ∀ x : CadlagMap ℝ≥0 S,
      modifiedModulus x (Real.toNNReal n + 2) h < ENNReal.ofReal (1 / ((n : ℝ) + 1)) → Win n x (StepSampler.step G hg fun i ↦ x i) :=
  GridApproximation.exists_finset_rel_step ha n _ h (by positivity) hh

/-- The paths with a small modified modulus, for the mesh `1 / (k + 1)`. -/
private def Calm (n k : ℕ) : Set (CadlagMap ℝ≥0 S) :=
  {x | modifiedModulus x (Real.toNNReal n + 2) (1 / ((k : ℝ) + 1)) < ENNReal.ofReal (1 / ((n : ℝ) + 1))}

private lemma calm_mono (n : ℕ) : Monotone fun k ↦ (Calm n k : Set (CadlagMap ℝ≥0 S)) :=
  fun _ _ h x hx ↦ (PartitionTransport.modifiedModulus_mono x le_rfl (Nat.one_div_le_one_div h)).trans_lt hx

private lemma tendsto_mesh : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k ↦ Set.mem_Ioi.2 (by positivity)⟩

private lemma exists_subset_calm (n : ℕ) {K : Set (CadlagMap ℝ≥0 S)} (hK : IsCompact K) : ∃ k, K ⊆ Calm n k := by
  have he : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨k, hk⟩ := (((PartitionTransport.tendsto_iSup_modifiedModulus_of_isCompact hK (Real.toNNReal n + 2)).comp tendsto_mesh).eventually (Iio_mem_nhds he)).exists
  exact ⟨k, fun x hx ↦ (le_iSup₂ (f := fun x (_ : x ∈ K) ↦ modifiedModulus x (Real.toNNReal n + 2) (1 / ((k : ℝ) + 1))) x hx).trans_lt hk⟩

private lemma iUnion_calm (n : ℕ) : ⋃ k, (Calm n k : Set (CadlagMap ℝ≥0 S)) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨k, hk⟩ := exists_subset_calm n (isCompact_singleton (x := x))
    exact Set.mem_iUnion.2 ⟨k, hk rfl⟩

end Windows

section Measurability

variable {S : Type*} [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [OpensMeasurableSpace S]

omit [SecondCountableTopology S] [OpensMeasurableSpace S] in
private lemma measurable_eval (t : ℝ≥0) : Measurable fun x : CadlagMap ℝ≥0 S ↦ x t :=
  (measurable_pi_apply t).comp (comap_measurable _)

/-- For a separable space `S`, the Skorohod open sets of càdlàg paths belong to the σ-field
generated by the evaluations. -/
theorem opensMeasurableSpace : OpensMeasurableSpace (CadlagMap ℝ≥0 S) := by
  refine ⟨MeasurableSpace.generateFrom_le fun O hO ↦ ?_⟩
  change IsOpen O at hO
  choose G hg _ hG using fun j k : ℕ ↦ approx_win (S := S) dense_univ j (h := 1 / ((k : ℝ) + 1)) (by positivity)
  let R : ℕ → ℕ → CadlagMap ℝ≥0 S → CadlagMap ℝ≥0 S := fun j k x ↦ StepSampler.step (G j k) (hg j k) fun i ↦ x i
  have hR : ∀ j x, ∃ k₀, ∀ k, Win j x (R j (k₀ + k) x) := fun j x ↦ by
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 ((iUnion_calm (S := S) j).symm ▸ Set.mem_univ x)
    exact ⟨k₀, fun k ↦ hG j (k₀ + k) x (calm_mono j (Nat.le_add_right k₀ k) hk₀)⟩
  have key : O = ⋃ n : ℕ, ⋃ j₀ : ℕ, ⋂ j : ℕ, ⋃ k₀ : ℕ, ⋂ k : ℕ, R (j₀ + j) (k₀ + k) ⁻¹' interior (core n O) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ((iUnion_core hO).symm ▸ hx)
      refine ⟨fine n, fine n, fun j ↦ ?_⟩
      obtain ⟨k₀, hk₀⟩ := hR (fine n + j) x
      exact ⟨k₀, fun k ↦ mem_interior_core hn (win_mono (Nat.le_add_right _ _) (hk₀ k))⟩
    · rintro ⟨n, j₀, h⟩
      obtain ⟨k₀, hk₀⟩ := h (fine n)
      obtain ⟨k₁, hk₁⟩ := hR (j₀ + fine n) x
      have h1 := hk₁ k₀
      rw [add_comm k₁ k₀] at h1
      exact mem_of_win_core (interior_subset (hk₀ k₁)) (win_mono (Nat.le_add_left _ _) h1)
  rw [key]
  refine .iUnion fun n ↦ .iUnion fun j₀ ↦ .iInter fun j ↦ .iUnion fun k₀ ↦ .iInter fun k ↦ ?_
  have hopen : IsOpen (StepSampler.step (S := S) (G (j₀ + j) (k₀ + k)) (hg (j₀ + j) (k₀ + k)) ⁻¹' interior (core n O)) :=
    isOpen_interior.preimage (StepSampler.continuous_step _ _)
  exact (measurable_pi_iff.2 fun i : ↥(G (j₀ + j) (k₀ + k)) ↦ measurable_eval (S := S) i) hopen.measurableSet

end Measurability

/-- Identification of the limit by finite observations: if the càdlàg processes `X n` are tight for
the Skorohod topology, and if their finite-dimensional distributions converge to those of the càdlàg
process `Z`, for times in a dense set `A`, then `X n` tends to `Z` in distribution for the Skorohod
topology. No continuity of `Z` at the times of `A` is assumed. -/
theorem tendstoInDistribution_of_isTightMeasureSet_of_tendstoInFiniteDimDistribution
    {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Type*} [MetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} {Z : Ω' → CadlagMap ℝ≥0 S}
    {A : Set ℝ≥0} (ha : Dense A) (hx : ∀ n, AEMeasurable (X n) (P n)) (hz : AEMeasurable Z P')
    (hf : TendstoInFiniteDimDistribution (fun n t ω => X n ω t) atTop (fun t ω => Z ω t) A P P')
    (ht : IsTightMeasureSet (Set.range fun n => (P n).map (X n))) :
    TendstoInDistribution X atTop Z P P' := by
  refine ⟨hx, hz, tendsto_of_forall_isOpen_le_liminf' fun O hO ↦ ?_⟩
  change P'.map Z O ≤ liminf (fun n ↦ (P n).map (X n) O) atTop
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  -- a core of `O` with almost all the mass
  rw [← iUnion_core hO, (core_mono O).measure_iUnion] at hr
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hr
  -- the precision of the reconstruction, and a mesh for the limit law
  set N := fine (fine n) with hN
  have hcalm : Monotone fun k ↦ core n O ∩ Calm N k := fun _ _ h ↦ Set.inter_subset_inter_right _ (calm_mono N h)
  have hunion : core n O = ⋃ k, core n O ∩ Calm N k := by rw [← Set.inter_iUnion, iUnion_calm, Set.inter_univ]
  rw [hunion, hcalm.measure_iUnion] at hn
  obtain ⟨k₀, hk₀⟩ := lt_iSup_iff.1 hn
  obtain ⟨η, hη, hrη⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hk₀
  obtain ⟨K, hK, hKη⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht η (ENNReal.coe_pos.2 hη)
  obtain ⟨k₁, hk₁⟩ := exists_subset_calm N hK
  -- the grid
  obtain ⟨G, hg, hGA, hG⟩ := approx_win (S := S) ha N (h := 1 / (((max k₀ k₁ : ℕ) : ℝ) + 1)) (by positivity)
  let c := Fintype.equivFin ↥G
  let t : Fin (Fintype.card ↥G) → ℝ≥0 := fun j ↦ c.symm j
  let E : Set (Fin (Fintype.card ↥G) → S) := {v | StepSampler.step G hg (fun i ↦ v (c i)) ∈ interior (core (fine n) O)}
  have hE : IsOpen E :=
    isOpen_interior.preimage ((StepSampler.continuous_step G hg).comp (continuous_pi fun i ↦ continuous_apply (c i)))
  let q : CadlagMap ℝ≥0 S → Fin (Fintype.card ↥G) → S := fun x j ↦ x (t j)
  have hq : Measurable q := measurable_pi_iff.2 fun j ↦ measurable_cadlagMap_eval (t j)
  have hqE : ∀ x, q x ∈ E ↔ StepSampler.step G hg (fun i ↦ x i) ∈ interior (core (fine n) O) := fun x ↦ by
    simp [q, E, t]
  -- the finite observations
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hf _ t fun j ↦ hGA _ (c.symm j).2).tendsto hE
  change P'.map (q ∘ Z) E ≤ liminf (fun n ↦ (P n).map (q ∘ X n) E) atTop at hlim
  rw [← AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hz, Measure.map_apply hq hE.measurableSet] at hlim
  have hlt : (r + η : ℝ≥0∞) < liminf (fun n ↦ (P n).map (q ∘ X n) E) atTop := by
    refine hrη.trans_le (le_trans (measure_mono fun x hx ↦ ?_) hlim)
    exact (hqE x).2 (mem_interior_core hx.1 (win_mono (by simp only [hN, fine]; omega) (hG x (calm_mono N (le_max_left _ _) hx.2))))
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_lt_liminf hlt] with i hi
  rw [← AEMeasurable.map_map_of_aemeasurable hq.aemeasurable (hx i), Measure.map_apply hq hE.measurableSet] at hi
  have hsub : q ⁻¹' E ⊆ O ∪ Kᶜ := fun x hxE ↦ by
    by_cases hxK : x ∈ K
    · exact .inl (mem_of_win_core (interior_subset ((hqE x).1 hxE)) (hG x (calm_mono N (le_max_right _ _) (hk₁ hxK))))
    · exact .inr hxK
  have h1 : (r + η : ℝ≥0∞) ≤ (P i).map (X i) O + η :=
    hi.le.trans ((measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl (hKη _ ⟨i, rfl⟩))))
  exact (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).1 h1

end Kallenberg.Internal.FunctionalConvergence.GridSeparation
