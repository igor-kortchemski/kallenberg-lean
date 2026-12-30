/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
public import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
public import Kallenberg.Internal.VagueConvergence.IntegralConvergence
public import Kallenberg.Internal.VagueConvergence.ThinningContinuity
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
public import Kallenberg.PointProcesses.CoxAndThinning
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Topology.Instances.ENNReal.ENatENNReal

/-! # Auxiliary results: continuity of thinning: existence of the other limit

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.CoxContinuity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.VagueConvergence

/-! ### Integer-valued limits -/

/-- A finite sum of natural numbers in `ℝ≥0∞` is a natural number. -/
private lemma exists_nat_of_tsum_natCast_ne_top {m : ℕ → ℕ}
    (h : (∑' i, (m i : ℝ≥0∞)) ≠ ∞) :
    ∃ n : ℕ, (∑' i, (m i : ℝ≥0∞)) = n := by
  classical
  have hsumm : Summable fun i => (m i : ℝ) :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.1 h
  have htend : Tendsto (fun i => (m i : ℝ)) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have hev : ∀ᶠ i in atTop, (m i : ℝ) < 1 :=
    htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have hzero : ∀ i, N ≤ i → m i = 0 := by
    intro i hi
    have hlt := hN i hi
    by_contra hne
    have hpos : 0 < m i := Nat.pos_of_ne_zero hne
    have hge : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hpos
    linarith
  refine ⟨∑ i ∈ Finset.range N, m i, ?_⟩
  have htsum : (∑' i, (m i : ℝ≥0∞)) = ∑ i ∈ Finset.range N, (m i : ℝ≥0∞) :=
    tsum_eq_sum (s := Finset.range N) (fun i hi => by
      have hi' : ¬ i < N := by simpa using hi
      have hNi : N ≤ i := Nat.le_of_not_lt hi'
      simp [hzero i hNi])
  rw [htsum]
  norm_cast

/-- A sequence of random variables taking natural values almost surely and converging in
distribution to a finite random variable has a natural-valued limit almost surely. -/
private lemma ae_mem_range_natCast_of_tendstoInDistribution {Ω : ℕ → Type*}
    {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, Ω n → ℝ≥0∞} {Y : Ω' → ℝ≥0∞} (h : TendstoInDistribution X atTop Y P P')
    (hXint : ∀ n, ∀ᵐ ω ∂P n, X n ω ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞))
    (hYfin : ∀ᵐ ω ∂P', Y ω ≠ ∞) :
    ∀ᵐ ω ∂P', Y ω ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := by
  let φ : ℝ≥0∞ → ℝ := ENNReal.expNeg
  have hφ_eq : φ = Kallenberg.Internal.LimitTheorems.extendedExpNeg := rfl
  have hφ_closed : Topology.IsClosedEmbedding φ := by
    rw [hφ_eq]
    exact Kallenberg.Internal.LimitTheorems.continuous_extendedExpNeg.isClosedEmbedding
      Kallenberg.Internal.LimitTheorems.extendedExpNeg_injective
  have hcompClosed : Topology.IsClosedEmbedding
      (fun n : ℕ∞ => φ (ENat.toENNReal n)) :=
    hφ_closed.comp ENat.isClosedEmbedding_toENNReal
  let E : Set ℝ := Set.range (fun n : ℕ∞ => φ (ENat.toENNReal n))
  have hEclosed : IsClosed E := hcompClosed.isClosed_range
  have hEmeas : MeasurableSet E := hEclosed.measurableSet
  have hcomp := h.continuous_comp Kallenberg.Internal.PointProcesses.continuous_expNeg
  have hmem_n : ∀ n, ∀ᵐ ω ∂P n, φ (X n ω) ∈ E := by
    intro n
    filter_upwards [hXint n] with ω hω
    obtain ⟨k, hk⟩ := hω
    refine ⟨(k : ℕ∞), ?_⟩
    change φ (ENat.toENNReal (k : ℕ∞)) = φ (X n ω)
    rw [← hk]
    simp
  have hmeasure_one : ∀ n, ((⟨(P n).map (φ ∘ X n), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) E = 1 := by
    intro n
    rw [Measure.map_apply_of_aemeasurable (hcomp.forall_aemeasurable n) hEmeas]
    have hs : NullMeasurableSet ((φ ∘ X n) ⁻¹' E) (P n) :=
      (hcomp.forall_aemeasurable n).nullMeasurableSet_preimage hEmeas
    have h1 : P n ((φ ∘ X n) ⁻¹' E) = P n Set.univ :=
      (ae_mem_iff_measure_eq hs).mp (by simpa [Function.comp_def] using hmem_n n)
    simpa using h1
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hcomp.tendsto (F := E) hEclosed
  have hlimsup_one : (atTop.limsup fun n =>
      ((⟨(P n).map (φ ∘ X n), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) E) = 1 := by
    have hfun : (fun n =>
        ((⟨(P n).map (φ ∘ X n), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) E) = fun _ => 1 :=
      funext hmeasure_one
    rw [hfun]
    simp
  have htarget_ge : 1 ≤ ((⟨P'.map (φ ∘ Y), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) E := by
    rw [← hlimsup_one]
    exact hlimsup
  have htarget_le : ((⟨P'.map (φ ∘ Y), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) E ≤ 1 := by
    calc _ ≤ _ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have htarget : ((⟨P'.map (φ ∘ Y), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) E = 1 :=
    le_antisymm htarget_le htarget_ge
  have hpre : P' ((φ ∘ Y) ⁻¹' E) = 1 := by
    rw [← htarget]
    exact (Measure.map_apply_of_aemeasurable hcomp.aemeasurable_limit hEmeas).symm
  have haeE : ∀ᵐ ω ∂P', φ (Y ω) ∈ E := by
    have hs : NullMeasurableSet ((φ ∘ Y) ⁻¹' E) P' :=
      hcomp.aemeasurable_limit.nullMeasurableSet_preimage hEmeas
    have h1 : P' ((φ ∘ Y) ⁻¹' E) = P' Set.univ := by
      rw [measure_univ, hpre]
    simpa [Function.comp_def] using (ae_mem_iff_measure_eq hs).mpr h1
  filter_upwards [haeE, hYfin] with ω hω hfin
  obtain ⟨n, hn⟩ := hω
  have hYn : Y ω = ENat.toENNReal n := (hφ_closed.injective hn).symm
  cases n with
  | top =>
      exfalso
      apply hfin
      rw [hYn]
      simp
  | coe k =>
      refine ⟨k, ?_⟩
      rw [hYn]
      simp

/-- The image of a boundedly finite measure under the distance to a fixed point is boundedly finite.
-/
private lemma isBoundedlyFinite_map_dist {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) (hμ : μ.IsBoundedlyFinite) (x : S) :
    (μ.map fun y ↦ dist x y).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B _ hBb
  obtain ⟨R, hR⟩ := hBb.subset_closedBall (0 : ℝ)
  have hdist : Measurable fun y : S ↦ dist x y :=
    (continuous_const.dist continuous_id).measurable
  have hpre : ((fun y : S ↦ dist x y) ⁻¹' Metric.closedBall (0 : ℝ) R) = Metric.closedBall x R := by
    ext y
    simp [Metric.mem_closedBall, dist_comm]
  calc
    (μ.map fun y ↦ dist x y) B ≤ (μ.map fun y ↦ dist x y) (Metric.closedBall (0 : ℝ) R) :=
      measure_mono hR
    _ = μ ((fun y ↦ dist x y) ⁻¹' Metric.closedBall (0 : ℝ) R) :=
      Measure.map_apply hdist measurableSet_closedBall
    _ = μ (Metric.closedBall x R) := by rw [hpre]
    _ < ∞ := hμ.measure_lt_top_of_isBounded Metric.isBounded_closedBall

/-- A boundedly finite measure on the line has countably many atoms. -/
private lemma countable_atoms_real (μ : Measure ℝ) (hμ : μ.IsBoundedlyFinite) :
    Set.Countable {r : ℝ | 0 < μ {r}} := by
  have hball : ∀ N : ℕ, Set.Countable {r : ℝ | 0 < μ {r} ∧ r ∈ Metric.closedBall (0 : ℝ) N} := by
    intro N
    have hfin : μ (Metric.closedBall (0 : ℝ) N) ≠ ∞ :=
      (hμ.measure_lt_top_of_isBounded Metric.isBounded_closedBall).ne
    have hc := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top (μ := μ)
      (As := fun x : ↥(Metric.closedBall (0 : ℝ) N) ↦ {x.1})
      (fun x ↦ measurableSet_singleton x.1)
      (fun x y hxy ↦ by
        have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
        exact Set.disjoint_singleton.mpr hne)
      (by
        have hunion : (⋃ x : ↥(Metric.closedBall (0 : ℝ) N), {x.1}) =
            Metric.closedBall (0 : ℝ) N := by
          ext r
          constructor
          · intro hr
            simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hr
            obtain ⟨x, rfl⟩ := hr
            exact x.2
          · intro hr
            exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, rfl⟩
        rwa [hunion])
    refine (hc.image Subtype.val).mono ?_
    rintro r ⟨hrpos, hrball⟩
    exact ⟨⟨r, hrball⟩, hrpos, rfl⟩
  have hall : {r : ℝ | 0 < μ {r}} ⊆
      ⋃ N : ℕ, {r : ℝ | 0 < μ {r} ∧ r ∈ Metric.closedBall (0 : ℝ) N} := by
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_ge |r|
    refine Set.mem_iUnion.mpr ⟨N, hr, ?_⟩
    simpa using hN
  exact (Set.countable_iUnion hball).mono hall

/-- For a boundedly finite measure and a center, the integral over the radius of the mass of the
sphere vanishes. -/
private lemma lintegral_atom_map_dist_eq_zero {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) (hμ : μ.IsBoundedlyFinite) (x : S) :
    ∫⁻ r, ((μ.map fun y ↦ dist x y).boundedlyFiniteVersion : Measure ℝ) {r} ∂volume = 0 := by
  let ν : Measure ℝ := μ.map fun y ↦ dist x y
  have hνbf : ν.IsBoundedlyFinite := isBoundedlyFinite_map_dist μ hμ x
  let νb : BoundedlyFiniteMeasure ℝ := ν.boundedlyFiniteVersion
  have hmeas : Measurable fun r : ℝ ↦ (νb : Measure ℝ) {r} := by
    have h := Kallenberg.Internal.Measure.measurable_apply_singleton (S := ℝ)
    have hp : Measurable fun r : ℝ ↦ (νb, r) := measurable_const.prodMk measurable_id
    exact h.comp hp
  have hcount : Set.Countable {r : ℝ | 0 < (νb : Measure ℝ) {r}} :=
    countable_atoms_real (νb : Measure ℝ) (νb.2)
  have hae : (fun r : ℝ ↦ (νb : Measure ℝ) {r}) =ᵐ[volume] 0 := by
    have hmem : ∀ᵐ r ∂volume, r ∉ {r : ℝ | 0 < (νb : Measure ℝ) {r}} :=
      compl_mem_ae_iff.mpr (hcount.measure_zero volume)
    filter_upwards [hmem] with r hr
    simpa using not_lt.mp hr
  calc
    ∫⁻ r, ((μ.map fun y ↦ dist x y).boundedlyFiniteVersion : Measure ℝ) {r} ∂volume
        = ∫⁻ r, (νb : Measure ℝ) {r} ∂volume := rfl
    _ = ∫⁻ r, (0 : ℝ≥0∞) ∂volume := lintegral_congr_ae hae
    _ = 0 := by simp

/-- For a random measure, there are good radii in every interval: all but countably many radii give
spheres of zero mass almost surely. -/
private lemma exists_good_radius {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
 {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ζ : Ω' → Measure S} (hζ : IsRandomMeasure ζ P') (x : S)
    {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, ∀ᵐ ω ∂P', ζ ω (Metric.sphere x r) = 0 := by
  let g : S → ℝ := fun y ↦ dist x y
  have hg_meas : Measurable g := (continuous_const.dist continuous_id).measurable
  let ν : Ω' → Measure ℝ := fun ω ↦ (ζ ω).map g
  have hν_meas : Measurable ν := (Measure.measurable_map g hg_meas).comp hζ.measurable
  let νv : Ω' → BoundedlyFiniteMeasure ℝ := fun ω ↦ (ν ω).boundedlyFiniteVersion
  have hνv_meas : Measurable νv :=
    (measurable_boundedlyFiniteVersion (S := ℝ)).comp hν_meas
  let F : Ω' × ℝ → ℝ≥0∞ := fun p ↦ (νv p.1 : Measure ℝ) {p.2}
  have hF_meas : Measurable F := by
    have h := Kallenberg.Internal.Measure.measurable_apply_singleton (S := ℝ)
    have hp : Measurable fun p : Ω' × ℝ ↦ (νv p.1, p.2) :=
      (hνv_meas.comp measurable_fst).prodMk measurable_snd
    exact h.comp hp
  have hinner : ∀ᵐ ω ∂P', ∫⁻ r, F (ω, r) ∂volume = 0 := by
    filter_upwards [hζ.ae_isBoundedlyFinite] with ω hω
    have h0 := lintegral_atom_map_dist_eq_zero (ζ ω) hω x
    simpa [F, νv, ν, g] using h0
  have hF_ae : AEMeasurable (Function.uncurry fun ω r ↦ F (ω, r)) (P'.prod volume) := by
    have huncurry_eq : Function.uncurry (fun ω r ↦ F (ω, r)) = F := by
      ext p
      rfl
    rw [huncurry_eq]
    exact hF_meas.aemeasurable
  have hswap : ∫⁻ ω, ∫⁻ r, F (ω, r) ∂volume ∂P' =
      ∫⁻ r, ∫⁻ ω, F (ω, r) ∂P' ∂volume :=
    lintegral_lintegral_swap (μ := P') (ν := volume)
      (f := fun ω r ↦ F (ω, r)) hF_ae
  have hleft : ∫⁻ ω, ∫⁻ r, F (ω, r) ∂volume ∂P' = 0 := by
    have hfun : (fun ω ↦ ∫⁻ r, F (ω, r) ∂volume) =ᵐ[P'] fun _ ↦ 0 := hinner
    rw [lintegral_congr_ae hfun]
    simp
  have hright : ∫⁻ r, ∫⁻ ω, F (ω, r) ∂P' ∂volume = 0 := by
    rw [← hswap, hleft]
  have hinner_meas : Measurable fun r : ℝ ↦ ∫⁻ ω, F (ω, r) ∂P' :=
    hF_meas.lintegral_prod_left'
  have hae_r : ∀ᵐ r ∂volume, ∫⁻ ω, F (ω, r) ∂P' = 0 :=
    (lintegral_eq_zero_iff hinner_meas).mp hright
  have hgood_ae : ∀ᵐ r ∂volume, ∀ᵐ ω ∂P', ζ ω (Metric.sphere x r) = 0 := by
    filter_upwards [hae_r] with r hr
    have hF_eq : (fun ω ↦ F (ω, r)) =ᵐ[P'] fun ω ↦ ζ ω (Metric.sphere x r) := by
      filter_upwards [hζ.ae_isBoundedlyFinite] with ω hω
      have hνbf : ((ζ ω).map g).IsBoundedlyFinite := isBoundedlyFinite_map_dist (ζ ω) hω x
      have hcoe : (νv ω : Measure ℝ) = (ζ ω).map g := by
        simp only [νv, ν]
        exact coe_boundedlyFiniteVersion_of_isBoundedlyFinite hνbf
      simp only [F, hcoe]
      rw [Measure.map_apply hg_meas (measurableSet_singleton r)]
      congr 1
      ext y
      simp [g, Metric.mem_sphere, dist_comm]
    have h0 : ∫⁻ ω, ζ ω (Metric.sphere x r) ∂P' = 0 := by
      rw [← lintegral_congr_ae hF_eq]
      exact hr
    have hmeas_sph : Measurable fun ω ↦ ζ ω (Metric.sphere x r) :=
      (Measure.measurable_coe Metric.isClosed_sphere.measurableSet).comp hζ.measurable
    exact (lintegral_eq_zero_iff hmeas_sph).mp h0
  have hpos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  by_contra hno
  have hno' : ∀ r, r ∈ Set.Ioo a b → ¬ (∀ᵐ ω ∂P', ζ ω (Metric.sphere x r) = 0) := by
    intro r hr hgood
    exact hno ⟨r, hr, hgood⟩
  have hsubset : Set.Ioo a b ⊆ {r : ℝ | ¬ ∀ᵐ ω ∂P', ζ ω (Metric.sphere x r) = 0} :=
    fun r hr ↦ hno' r hr
  have hnull : volume {r : ℝ | ¬ ∀ᵐ ω ∂P', ζ ω (Metric.sphere x r) = 0} = 0 :=
    ae_iff.mp hgood_ae
  exact hpos.ne' (measure_mono_null hsubset hnull)

/-- The frontier of a finite intersection is contained in the union of the frontiers. -/
private lemma frontier_biInter_subset {X : Type*} {ι : Type*} [TopologicalSpace X]
    (F : Finset ι) (s : ι → Set X) :
    frontier (⋂ i ∈ F, s i) ⊆ ⋃ i ∈ F, frontier (s i) := by
  have hcomp : (⋂ i ∈ F, s i) = (⋃ i ∈ F, (s i)ᶜ)ᶜ := by
    ext x
    simp
  rw [hcomp, frontier_compl]
  simpa [frontier_compl] using Finset.frontier_biUnion_subset F (fun i ↦ (s i)ᶜ)

/-- There is a countable family of balls, good for `ζ`, which is a base of the topology and covers
every bounded set. -/
private lemma exists_good_ball_family {S : Type u} [MetricSpace S] [SecondCountableTopology S]
 [MeasurableSpace S] [BorelSpace S] [Nonempty S]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ζ : Ω' → Measure S} (hζ : IsRandomMeasure ζ P') :
    ∃ G : Set (Set S), G.Countable ∧
      (∀ B ∈ G, ∃ x r, 0 < r ∧ B = Metric.ball x r) ∧
      (∀ B ∈ G, ∀ᵐ ω ∂P', ζ ω (frontier B) = 0) ∧
      (∀ x : S, ∀ U : Set S, IsOpen U → x ∈ U → ∃ B ∈ G, x ∈ B ∧ B ⊆ U) ∧
      (∀ B : Set S, Bornology.IsBounded B → ∃ D ∈ G, B ⊆ D) := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq S
  have hgood : ∀ (k : ℕ) (a b : ℚ), 0 < (a : ℝ) → (a : ℝ) < (b : ℝ) →
      ∃ r ∈ Set.Ioo (a : ℝ) (b : ℝ), ∀ᵐ ω ∂P', ζ ω (Metric.sphere (d k) r) = 0 :=
    fun k a b _ hab ↦ exists_good_radius hζ (d k) hab
  let ρ : ℕ × ℚ × ℚ → ℝ := fun p ↦
    if h : 0 < (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) < (p.2.2 : ℝ) then
      (hgood p.1 p.2.1 p.2.2 h.1 h.2).choose
    else 0
  have hρ_mem : ∀ (k : ℕ) (a b : ℚ) (h0 : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)),
      (a : ℝ) < ρ (k, a, b) ∧ ρ (k, a, b) < (b : ℝ) := by
    intro k a b h0 hab
    dsimp only [ρ]
    rw [dite_eq_left ⟨h0, hab⟩]
    exact (hgood k a b h0 hab).choose_spec.1
  have hρ_good : ∀ (k : ℕ) (a b : ℚ) (h0 : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)),
      ∀ᵐ ω ∂P', ζ ω (Metric.sphere (d k) (ρ (k, a, b))) = 0 := by
    intro k a b h0 hab
    dsimp only [ρ]
    rw [dite_eq_left ⟨h0, hab⟩]
    exact (hgood k a b h0 hab).choose_spec.2
  let G : Set (Set S) :=
    {B | ∃ (k : ℕ) (a b : ℚ) (h0 : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)),
      B = Metric.ball (d k) (ρ (k, a, b))}
  have hGcount : G.Countable := by
    have hsub : G ⊆ Set.range (fun p : ℕ × ℚ × ℚ ↦ Metric.ball (d p.1) (ρ p)) := by
      rintro B ⟨k, a, b, h0, hab, rfl⟩
      exact ⟨(k, a, b), rfl⟩
    exact (Set.countable_range _).mono hsub
  have hGball : ∀ B ∈ G, ∃ x r, 0 < r ∧ B = Metric.ball x r := by
    rintro B ⟨k, a, b, h0, hab, rfl⟩
    exact ⟨d k, ρ (k, a, b), lt_trans h0 (hρ_mem k a b h0 hab).1, rfl⟩
  have hGgood : ∀ B ∈ G, ∀ᵐ ω ∂P', ζ ω (frontier B) = 0 := by
    rintro B ⟨k, a, b, h0, hab, rfl⟩
    filter_upwards [hρ_good k a b h0 hab] with ω hω
    exact measure_mono_null Metric.frontier_ball_subset_sphere hω
  have hGbase : ∀ x : S, ∀ U : Set S, IsOpen U → x ∈ U → ∃ B ∈ G, x ∈ B ∧ B ⊆ U := by
    intro x U hU hx
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨k, hk⟩ := hd.exists_dist_lt x (ε := ε / 4) (by positivity)
    set s : ℝ := dist x (d k) with hs_def
    have hs : s < ε / 4 := by simpa [hs_def, dist_comm] using hk
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s + ε / 8 < s + ε / 4 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show (a : ℝ) < s + ε / 2 by linarith)
    have h0 : 0 < (a : ℝ) := by
      have : 0 ≤ s := dist_nonneg
      linarith
    have hab : (a : ℝ) < (b : ℝ) := hb1
    have hb_le : (b : ℝ) < ε - s := by linarith
    refine ⟨Metric.ball (d k) (ρ (k, a, b)), ⟨k, a, b, h0, hab, rfl⟩, ?_, ?_⟩
    · rw [Metric.mem_ball]
      have hsa : s < (a : ℝ) := by linarith
      have hxa : dist x (d k) < (a : ℝ) := by simpa [hs_def] using hsa
      exact hxa.trans (hρ_mem k a b h0 hab).1
    · intro y hy
      rw [Metric.mem_ball] at hy
      apply hεsub
      rw [Metric.mem_ball]
      have hρb : ρ (k, a, b) < (b : ℝ) := (hρ_mem k a b h0 hab).2
      have hdky : dist y (d k) < ε - s := by linarith
      have hdkx : dist (d k) x = s := by
        have := dist_comm (d k) x
        simpa [hs_def] using this
      calc
        dist y x ≤ dist y (d k) + dist (d k) x := dist_triangle _ _ _
        _ < (ε - s) + s := by linarith
        _ = ε := by ring
  have hGcover : ∀ B : Set S, Bornology.IsBounded B → ∃ D ∈ G, B ⊆ D := by
    intro B hB
    obtain ⟨R, hR⟩ := hB.subset_closedBall (d 0)
    obtain ⟨k, hk⟩ := hd.exists_dist_lt (d 0) (ε := (1 / 2 : ℝ)) (by norm_num)
    have hdist_d0 : dist (d 0) (d k) < 1 / 2 := by simpa [dist_comm] using hk
    set R' : ℝ := max R 0 with hR'_def
    have hR' : B ⊆ Metric.closedBall (d 0) R' :=
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
    have hR'0 : 0 ≤ R' := le_max_right R 0
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show R' + 1 < R' + 2 by linarith)
    have h0 : 0 < (a : ℝ) := by linarith
    let b : ℚ := a + 1
    have hab : (a : ℝ) < (b : ℝ) := by
      have hb_eq : (b : ℝ) = (a : ℝ) + 1 := by simp [b]
      linarith
    refine ⟨Metric.ball (d k) (ρ (k, a, b)), ⟨k, a, b, h0, hab, rfl⟩, ?_⟩
    intro y hy
    rw [Metric.mem_ball]
    have hy0 : dist (d 0) y ≤ R' := by
      have := hR' hy
      simpa [Metric.mem_closedBall, dist_comm] using this
    have hρa : (a : ℝ) < ρ (k, a, b) := (hρ_mem k a b h0 hab).1
    calc
      dist y (d k) ≤ dist y (d 0) + dist (d 0) (d k) := dist_triangle _ _ _
      _ < R' + 1 / 2 := by
          have hy0' : dist y (d 0) ≤ R' := by simpa [dist_comm] using hy0
          linarith
      _ < ρ (k, a, b) := by linarith [hρa, ha1]
  exact ⟨G, hGcount, hGball, hGgood, hGbase, hGcover⟩

/-- A vague limit in law of point processes is a point process: under its limit law on `𝓜_S`, the
coordinate measure is almost surely a point measure. -/
private lemma ae_isPointMeasure_coe_of_tendstoInLaw {S : Type u} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {η : ∀ n, Ω n → Measure S} {Z : Ω' → BoundedlyFiniteMeasure S}
    (hη : ∀ n, IsPointProcess (η n) (P n)) (hZmeas : Measurable Z)
    (h : TendstoInLaw (fun n ω ↦ (η n ω).boundedlyFiniteVersion) atTop Z P P') :
    ∀ᵐ ω ∂P', (Z ω : Measure S).IsPointMeasure := by
  classical
  by_cases hS : Nonempty S
  · have : Nonempty S := hS
    let ζm : Ω' → Measure S := fun ω ↦ (Z ω : Measure S)
    have hζm_meas : Measurable ζm :=
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp hZmeas
    have hζrm : IsRandomMeasure ζm P' :=
      ⟨hζm_meas, Eventually.of_forall fun ω ↦ (Z ω).2⟩
    have hver : ∀ ω, ((Z ω : Measure S).boundedlyFiniteVersion : BoundedlyFiniteMeasure S) = Z ω := by
      intro ω
      exact Subtype.ext (coe_boundedlyFiniteVersion_of_isBoundedlyFinite (Z ω).2)
    have hTL : TendstoInLawVague η atTop ζm P P' := by
      show TendstoInLaw (fun n ω ↦ (η n ω).boundedlyFiniteVersion) atTop
        (fun ω ↦ (ζm ω).boundedlyFiniteVersion) P P'
      refine (tendstoInLaw_congr_ae
        (X := fun n ω ↦ (η n ω).boundedlyFiniteVersion)
        (Y := fun n ω ↦ (η n ω).boundedlyFiniteVersion)
        (Z := Z) (W := fun ω ↦ (ζm ω).boundedlyFiniteVersion) ?_ ?_).1 h
      · intro n
        exact Eventually.of_forall fun _ ↦ rfl
      · exact Eventually.of_forall fun ω ↦ by simpa [ζm] using (hver ω).symm
    obtain ⟨G, hGcount, hGball, hGgood, hGbase, hGcover⟩ :=
      exists_good_ball_family (S := S) (ζ := ζm) hζrm
    have hpoint_cont : ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B →
        (∀ᵐ ω ∂P', ζm ω (frontier B) = 0) →
        ∀ᵐ ω ∂P', ζm ω B ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := by
      intro B hBmeas hBbdd hBnull
      let f : S → ℝ≥0 := B.indicator (fun _ ↦ 1)
      have hf_meas : Measurable f := Measurable.indicator measurable_const hBmeas
      have hf_bdd : ∃ C : ℝ≥0, ∀ s, f s ≤ C := by
        refine ⟨1, fun s ↦ ?_⟩
        by_cases hs : s ∈ B <;> simp [f, hs]
      have hf_supp : Bornology.IsBounded (Function.support f) := by
        refine hBbdd.subset ?_
        intro s hs
        by_contra hnot
        have hs' : s ∈ B := by simpa [f] using hs
        exact hnot hs' 
      have hf_dis : ∀ᵐ ω ∂P', ζm ω {s | ¬ ContinuousAt f s} = 0 := by
        filter_upwards [hBnull] with ω hω
        refine measure_mono_null ?_ hω
        intro s hs
        by_contra hnot
        exact hs (ContinuousOn.continuousAt_indicator continuousOn_const hnot)
      have hdist := tendstoInDistribution_lintegral_of_tendstoInLawVague
        (fun n ↦ (hη n).toIsRandomMeasure) hζrm hTL hf_meas hf_bdd hf_supp hf_dis
      let X : ∀ n, Ω n → ℝ≥0∞ := fun n ω ↦ η n ω B
      let Y : Ω' → ℝ≥0∞ := fun ω ↦ ζm ω B
      have hdistB : TendstoInDistribution X atTop Y P P' := by
        have hInt : ∀ μ : Measure S, ∫⁻ s, (f s : ℝ≥0∞) ∂μ = μ B := by
          intro μ
          simpa [f] using lintegral_indicator_const_nnreal hBmeas 1 μ
        simpa [X, Y, hInt] using hdist
      have hXint : ∀ n, ∀ᵐ ω ∂P n, X n ω ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := by
        intro n
        filter_upwards [(hη n).ae_isPointMeasure] with ω hpm
        obtain ⟨k, hk⟩ := hpm B hBmeas hBbdd
        exact ⟨k, hk.symm⟩
      have hYfin : ∀ᵐ ω ∂P', Y ω ≠ ∞ := by
        filter_upwards with ω
        exact (Z ω).2.measure_lt_top_of_isBounded hBbdd |>.ne
      exact ae_mem_range_natCast_of_tendstoInDistribution hdistB hXint hYfin
    -- a countable enumeration of `G`
    have hGne : G.Nonempty := by
      obtain ⟨x⟩ := hS
      obtain ⟨B, hBG, -, -⟩ := hGbase x Set.univ isOpen_univ (Set.mem_univ x)
      exact ⟨B, hBG⟩
    obtain ⟨gseq, hgseq⟩ := hGcount.exists_eq_range hGne
    have hGmeas : ∀ i : ℕ, MeasurableSet (gseq i) := by
      intro i
      have hi : gseq i ∈ G := by rw [hgseq]; exact Set.mem_range_self i
      obtain ⟨x, r, _, hr⟩ := hGball _ hi
      rw [hr]
      exact Metric.isOpen_ball.measurableSet
    have hGbdd : ∀ i : ℕ, Bornology.IsBounded (gseq i) := by
      intro i
      have hi : gseq i ∈ G := by rw [hgseq]; exact Set.mem_range_self i
      obtain ⟨x, r, _, hr⟩ := hGball _ hi
      rw [hr]
      exact Metric.isBounded_ball
    have hGboundary : ∀ i : ℕ, ∀ᵐ ω ∂P', ζm ω (frontier (gseq i)) = 0 := by
      intro i
      have hi : gseq i ∈ G := by rw [hgseq]; exact Set.mem_range_self i
      exact hGgood _ hi
    -- the π-system of finite intersections
    let Pπ : Set (Set S) := {∅} ∪ {t | ∃ F : Finset ℕ, F.Nonempty ∧ t = ⋂ i ∈ F, gseq i}
    have hPcount : Pπ.Countable := by
      have h1 : ({∅} : Set (Set S)).Countable := Set.countable_singleton _
      have h2 : {t : Set S | ∃ F : Finset ℕ, F.Nonempty ∧ t = ⋂ i ∈ F, gseq i}.Countable := by
        refine (Set.countable_range (fun F : Finset ℕ ↦ ⋂ i ∈ F, gseq i)).mono ?_
        rintro t ⟨F, _, rfl⟩
        exact ⟨F, rfl⟩
      exact h1.union h2
    have hPpi : IsPiSystem Pπ := by
      rintro t ht u hu htu
      rcases ht with rfl | ⟨F, hFne, rfl⟩
      · simp at htu
      rcases hu with rfl | ⟨H, hHne, rfl⟩
      · simp at htu
      refine Set.mem_union_right _ ⟨F ∪ H, ?_, ?_⟩
      · exact hFne.mono Finset.subset_union_left
      · ext x
        simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2⟩ i (hi | hi)
          · exact h1 i hi
          · exact h2 i hi
        · intro h
          exact ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩
    have hGgen : MeasurableSpace.generateFrom G = ‹MeasurableSpace S› := by
      apply le_antisymm
      · refine MeasurableSpace.generateFrom_le ?_
        intro B hB
        obtain ⟨x0, r0, _, rfl⟩ := hGball B hB
        exact Metric.isOpen_ball.measurableSet
      · rw [(@BorelSpace.measurable_eq S _ _ _), borel]
        refine MeasurableSpace.generateFrom_le ?_
        intro U hU
        let J : Set (Set S) := {B | B ∈ G ∧ B ⊆ U}
        have hJcount : Set.Countable J := hGcount.mono (fun B hB ↦ hB.1)
        have : Countable J := hJcount.to_subtype
        have hUeq : U = ⋃ B : J, B.1 := by
          ext x
          constructor
          · intro hx
            obtain ⟨B, hBG, hxB, hBU⟩ := hGbase x U hU hx
            exact Set.mem_iUnion.mpr ⟨⟨B, hBG, hBU⟩, hxB⟩
          · intro hx
            rcases Set.mem_iUnion.mp hx with ⟨B, hxB⟩
            exact B.2.2 hxB
        rw [hUeq]
        exact MeasurableSet.iUnion fun B : J ↦ MeasurableSpace.measurableSet_generateFrom B.2.1
    have hgenP : MeasurableSpace.generateFrom Pπ = ‹MeasurableSpace S› := by
      apply le_antisymm
      · refine MeasurableSpace.generateFrom_le ?_
        intro t ht
        rcases ht with rfl | ⟨F, hFne, rfl⟩
        · exact MeasurableSet.empty
        · exact Finset.measurableSet_biInter F (fun i _ ↦ hGmeas i)
      · rw [← hGgen]
        refine MeasurableSpace.generateFrom_mono ?_
        intro B hB
        rw [hgseq] at hB
        obtain ⟨i, rfl⟩ := hB
        exact Set.mem_union_right _ ⟨{i}, by simp, by simp⟩
    have hint_sub : ∀ᵐ ω ∂P', ∀ A : Pπ, ζm ω (A : Set S) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := by
      have : Countable Pπ := hPcount.to_subtype
      refine ae_all_iff.mpr fun A ↦ ?_
      by_cases hAempty : (A : Set S) = ∅
      · filter_upwards with ω
        rw [hAempty, measure_empty]
        exact ⟨0, by simp⟩
      · rcases A.2 with h | ⟨F, hFne, hFeq⟩
        · exact absurd h hAempty
        · have hAmeas : MeasurableSet (A : Set S) := by
            rw [hFeq]
            exact Finset.measurableSet_biInter F (fun i _ ↦ hGmeas i)
          have hAbdd : Bornology.IsBounded (A : Set S) := by
            rw [hFeq]
            obtain ⟨i0, hi0⟩ := hFne
            refine (hGbdd i0).subset ?_
            intro x hx
            have hx' := Set.mem_iInter₂.mp hx i0 hi0
            simpa using hx'
          have hAboundary : ∀ᵐ ω ∂P', ζm ω (frontier (A : Set S)) = 0 := by
            rw [hFeq]
            have hEach : ∀ i ∈ F, ∀ᵐ ω ∂P', ζm ω (frontier (gseq i)) = 0 :=
              fun i _ ↦ hGboundary i
            filter_upwards [(Finset.eventually_all F).mpr hEach] with ω hω
            have hfin_union : ζm ω (⋃ i ∈ F, frontier (gseq i)) = 0 := by
              have hsum0 : ∑ i ∈ F, ζm ω (frontier (gseq i)) = 0 :=
                Finset.sum_eq_zero fun i hi ↦ hω i hi
              exact le_antisymm (by
                calc ζm ω (⋃ i ∈ F, frontier (gseq i))
                    ≤ ∑ i ∈ F, ζm ω (frontier (gseq i)) :=
                      measure_biUnion_finset_le F (fun i ↦ frontier (gseq i))
                  _ = 0 := hsum0) zero_le
            exact measure_mono_null (frontier_biInter_subset F (gseq)) hfin_union
          exact hpoint_cont (A : Set S) hAmeas hAbdd hAboundary
    filter_upwards [hint_sub] with ω hω
    intro B hBmeas hBbdd
    obtain ⟨D, hDG, hBD⟩ := hGcover B hBbdd
    rw [hgseq] at hDG
    obtain ⟨i, rfl⟩ := hDG
    have hDfin : ζm ω (gseq i) < ∞ := (Z ω).2.measure_lt_top_of_isBounded (hGbdd i)
    have hDP : gseq i ∈ Pπ := Set.mem_union_right _ ⟨{i}, by simp, by simp⟩
    have hDint : ζm ω (gseq i) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := hω ⟨gseq i, hDP⟩
    have hgen := MeasurableSpace.induction_on_inter
      (m := ‹MeasurableSpace S›)
      (C := fun t _ ↦ ζm ω (t ∩ gseq i) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞))
      (s := Pπ) hgenP.symm hPpi ?_ ?_ ?_ ?_
    · have hBeq : B ∩ gseq i = B := Set.inter_eq_left.mpr hBD
      have hBint := hgen B hBmeas
      rw [hBeq] at hBint
      obtain ⟨n, hn⟩ := hBint
      exact ⟨n, hn.symm⟩
    · exact ⟨0, by simp⟩
    · intro t ht
      rcases ht with rfl | ⟨F, hFne, rfl⟩
      · exact ⟨0, by simp⟩
      · have hmem : (⋂ j ∈ F, gseq j) ∩ gseq i ∈ Pπ := by
          refine Set.mem_union_right _ ⟨insert i F, Finset.insert_nonempty i F, ?_⟩
          ext x
          simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩ j (rfl | hj)
            · exact h2
            · exact h1 j hj
          · intro h
            exact ⟨fun j hj ↦ h j (Or.inr hj), h i (Or.inl rfl)⟩
        exact hω ⟨_, hmem⟩
    · intro t htm ih
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := hDint
      have hDmeas : MeasurableSet (gseq i) := hGmeas i
      have hsub : t ∩ gseq i ⊆ gseq i := Set.inter_subset_right
      have htDfin : ζm ω (t ∩ gseq i) ≠ ∞ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono hsub) hDfin)
      have hcompl : tᶜ ∩ gseq i = gseq i \ (t ∩ gseq i) := by
        ext x
        constructor
        · rintro ⟨hx1, hx2⟩
          exact ⟨hx2, fun h ↦ hx1 h.1⟩
        · rintro ⟨hx2, hx3⟩
          exact ⟨fun hxt ↦ hx3 ⟨hxt, hx2⟩, hx2⟩
      have hdiff : ζm ω (tᶜ ∩ gseq i) = ζm ω (gseq i) - ζm ω (t ∩ gseq i) := by
        rw [hcompl]
        exact measure_sdiff hsub (htm.inter hDmeas).nullMeasurableSet htDfin
      refine ⟨m - n, ?_⟩
      rw [hdiff, ← hm, ← hn]
      exact ENNReal.natCast_sub m n
    · intro f hfd hfm ihf
      have hunion : (⋃ k, f k) ∩ gseq i = ⋃ k, (f k ∩ gseq i) := by
        rw [Set.iUnion_inter]
      have hdisj : Pairwise (Function.onFun Disjoint fun k ↦ f k ∩ gseq i) :=
        fun k l hkl ↦ (hfd hkl).mono Set.inter_subset_left Set.inter_subset_left
      have hmeas_k : ∀ k, MeasurableSet (f k ∩ gseq i) := fun k ↦ (hfm k).inter (hGmeas i)
      choose m hm using ihf
      have hsum_eq : (∑' k, (m k : ℝ≥0∞)) = ζm ω ((⋃ k, f k) ∩ gseq i) := by
        rw [hunion, measure_iUnion hdisj hmeas_k]
        congr 1
        funext k
        exact hm k
      have hsum_ne : (∑' k, (m k : ℝ≥0∞)) ≠ ∞ := by
        rw [hsum_eq]
        exact ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hDfin)
      obtain ⟨N, hN⟩ := exists_nat_of_tsum_natCast_ne_top hsum_ne
      exact ⟨N, hN.symm.trans hsum_eq⟩
  · have hEmpty : IsEmpty S := not_nonempty_iff.mp hS
    filter_upwards with ω
    intro B _ _
    refine ⟨0, ?_⟩
    simpa using Measure.apply_eq_zero_of_isEmpty (Z ω : Measure S) B

/-- Every law of a point process on `Measure S` can be realized as the law of the source of a
`p`-thinning on an extension of its probability space. -/
private lemma exists_thinning_on_extension {S : Type u} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (Q : Measure (Measure S)) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite ∧ μ.IsPointMeasure) {p : I} :
    ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
      IsProbabilityMeasure P₀ ∧ IsThinning ζ₀ θ₀ (fun _ ↦ p) P₀ ∧ MeasurePreserving θ₀ P₀ Q := by
  have hξ : IsPointProcess (id : Measure S → Measure S) Q :=
    { toIsRandomMeasure :=
        ⟨measurable_id, by filter_upwards [hQ] with μ hμ using hμ.1⟩
      ae_isPointMeasure := by filter_upwards [hQ] with μ hμ using hμ.2 }
  obtain ⟨Ω₀, m₀, P₀, π, ζ₀, hP₀, hmp, _, hth⟩ :=
    Kallenberg.exists_extension_isThinning (ξ := id) hξ (p := fun _ ↦ p) measurable_const
  exact ⟨Ω₀, m₀, P₀, ζ₀, π, hP₀, hth, hmp⟩

/-- A vague limit in law of point processes is a point process. -/
private lemma isPointProcess_of_tendstoInLawVague {S : Type u} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {η : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}
    (hη : ∀ n, IsPointProcess (η n) (P n)) (hζ : IsRandomMeasure ζ P')
    (h : TendstoInLawVague η atTop ζ P P') :
    IsPointProcess ζ P' := by
  have hZmeas : Measurable fun ω ↦ (ζ ω).boundedlyFiniteVersion :=
    measurable_boundedlyFiniteVersion.comp hζ.measurable
  have hae := ae_isPointMeasure_coe_of_tendstoInLaw (S := S) (P := P) (P' := P')
    (η := η) (Z := fun ω ↦ (ζ ω).boundedlyFiniteVersion) hη hZmeas h
  refine { toIsRandomMeasure := hζ, ae_isPointMeasure := ?_ }
  filter_upwards [hae, hζ.ae_isBoundedlyFinite] with ω hpt hbf
  rwa [coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbf] at hpt

/-- The source sequence of a `p`-thinning converging in law is vaguely tight, from the thinning
Laplace identity. -/
private lemma isVaguelyTight_of_thinning_tendstoInLawVague {S : Type u} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ η : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S} {p : I} (hp : 0 < p)
    (hξ : ∀ n, IsThinning (ξ n) (η n) (fun _ ↦ p) (P n))
    (hζ : IsRandomMeasure ζ P') (hconv : TendstoInLawVague ξ atTop ζ P P') :
    IsVaguelyTight η P := by
  have hξp : ∀ n, IsPointProcess (ξ n) (P n) := fun n ↦
    (Kallenberg.isPointProcess_and_ae_le_of_isThinning (hξ n)).1
  have hξr : ∀ n, IsRandomMeasure (ξ n) (P n) := fun n ↦ (hξp n).toIsRandomMeasure
  have hηr : ∀ n, IsRandomMeasure (η n) (P n) := fun n ↦ (hξ n).source.toIsRandomMeasure
  let c : ℝ≥0 := ⟨(p : ℝ) / 2, div_nonneg (le_of_lt (show 0 < (p : ℝ) from hp)) (by norm_num)⟩
  have hc : 0 < c := by
    rw [← NNReal.coe_pos]
    show 0 < (p : ℝ) / 2
    have hpR : 0 < (p : ℝ) := hp
    linarith
  let M : ℝ≥0 := Real.toNNReal (2 / (p : ℝ))
  refine isVaguelyTight_of_laplace_le_liminf hηr hζ hc M ?_
  intro g hg hgc
  have hg_le : ∀ s, (g s : ℝ) ≤ (p : ℝ) / 2 := fun s ↦ by
    have hs : g s ≤ c := hgc s
    exact NNReal.coe_le_coe.mp hs
  obtain ⟨hf, hk, -⟩ := isVagueTestFunction_thinningInverseTestFunction hp hg hg_le
  let f : S → ℝ≥0 := thinningInverseTestFunction p g
  have hk' : thinningTestFunction p f = g := hk
  have hfle : ∀ s, f s ≤ M * g s := by
    intro s
    have h := thinningInverseTestFunction_le hp hg_le s
    simpa [M, f] using h
  have hηE : ∀ n, ∫ ω, ENNReal.expNeg (∫⁻ s, g s ∂η n ω) ∂P n =
      ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n := by
    intro n
    have h := integral_expNeg_eq_of_isThinning (hξ n) hf
    rw [hk'] at h
    exact h.symm
  have hξ_conv : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n) atTop
      (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P')) :=
    tendsto_integral_expNeg_of_tendstoInLaw
      (tendstoInLaw_lintegral_of_tendstoInLawVague hξr hζ hconv hf)
  have hliminf_eq : liminf (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, g s ∂η n ω) ∂P n) atTop =
      ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P' := by
    have hcongr : (fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, g s ∂η n ω) ∂P n) =
        fun n ↦ ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ n ω) ∂P n := funext hηE
    rw [hcongr, hξ_conv.liminf_eq]
  have hpoint_le : ∀ᵐ ω ∂P', ∫⁻ s, f s ∂ζ ω ≤
      (M : ℝ≥0∞) * ∫⁻ s, g s ∂ζ ω := by
    filter_upwards with ω
    have hcard : ∫⁻ s, f s ∂ζ ω ≤ ∫⁻ s, (M : ℝ≥0∞) * g s ∂ζ ω := by
      refine lintegral_mono fun s ↦ ?_
      have h := hfle s
      rw [← ENNReal.coe_mul]
      exact ENNReal.coe_le_coe.mpr h
    calc
      ∫⁻ s, f s ∂ζ ω ≤ ∫⁻ s, (M : ℝ≥0∞) * g s ∂ζ ω := hcard
      _ = (M : ℝ≥0∞) * ∫⁻ s, g s ∂ζ ω := by
          rw [lintegral_const_mul]
          exact hg.continuous.measurable.coe_nnreal_ennreal
  have hineq : ∫ ω, ENNReal.expNeg ((M : ℝ≥0∞) * ∫⁻ s, g s ∂ζ ω) ∂P' ≤
      ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ζ ω) ∂P' := by
    refine integral_mono_ae ?_ ?_ (hpoint_le.mono fun ω hω ↦ Kallenberg.Internal.PointProcesses.expNeg_anti hω)
    · refine Kallenberg.Internal.PointProcesses.integrable_of_abs_le 1 ?_ fun ω ↦ ?_
      · exact Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
          ((measurable_lintegral_of_isRandomMeasure hζ hg.continuous).const_mul (M : ℝ≥0∞))
      · rw [abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
        exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
    · refine Kallenberg.Internal.PointProcesses.integrable_of_abs_le 1 ?_ fun ω ↦ ?_
      · exact Kallenberg.Internal.PointProcesses.measurable_expNeg.comp
          (measurable_lintegral_of_isRandomMeasure hζ hf.continuous)
      · rw [abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
        exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
  rw [hliminf_eq]
  exact hineq

/-- [kallenberg2021], Theorem 23.21, for thinnings, existence of the other limit: for a fixed `p` in
`(0, 1]`, let `ξ_n` be a `p`-thinning of the point process `η_n`. If one of the sequences `ξ_n` and
`η_n` converges in distribution to some random measure `ζ`, for the vague topology, then there are a
point process `θ₀` and a `p`-thinning `ζ₀` of `θ₀` such that `ξ_n → ζ₀`, `η_n → θ₀` and
`(ξ_n, η_n) → (ζ₀, θ₀)`, and `ζ` has the law of `ζ₀`, or of `θ₀`, respectively. It is not assumed
that `ζ` is a point process. -/
theorem exists_isThinning_of_tendstoInLawVague {S : Type u} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ η : ∀ n, Ω n → Measure S} {ζ : Ω' → Measure S}
    {p : I} (hp : 0 < p) (hξ : ∀ n, IsThinning (ξ n) (η n) (fun _ ↦ p) (P n))
    (hζ : IsRandomMeasure ζ P') :
    (TendstoInLawVague ξ atTop ζ P P' →
      ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsThinning ζ₀ θ₀ (fun _ ↦ p) P₀ ∧ IdentDistrib ζ₀ ζ P₀ P' ∧
          TendstoInLawVague ξ atTop ζ₀ P P₀ ∧ TendstoInLawVague η atTop θ₀ P P₀ ∧ TendstoInLawVaguePair ξ η atTop ζ₀ θ₀ P P₀) ∧
      (TendstoInLawVague η atTop ζ P P' →
        ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsThinning ζ₀ θ₀ (fun _ ↦ p) P₀ ∧ IdentDistrib θ₀ ζ P₀ P' ∧
            TendstoInLawVague ξ atTop ζ₀ P P₀ ∧ TendstoInLawVague η atTop θ₀ P P₀ ∧
              TendstoInLawVaguePair ξ η atTop ζ₀ θ₀ P P₀) := by
  constructor
  · intro hconv
    let _ : TopologicalSpace.MetrizableSpace (BoundedlyFiniteMeasure S) :=
      metrizableSpace_boundedlyFiniteMeasure (S := S)
    let _ : SecondCountableTopology (BoundedlyFiniteMeasure S) :=
      secondCountableTopology_boundedlyFiniteMeasure (S := S)
    let _ : BorelSpace (BoundedlyFiniteMeasure S) :=
      borelSpace_boundedlyFiniteMeasure (S := S)
    let _ : T2Space (BoundedlyFiniteMeasure S) :=
      t2Space_boundedlyFiniteMeasure (S := S)
    have hηp : ∀ n, IsPointProcess (η n) (P n) := fun n ↦ (hξ n).source
    have htightη : IsVaguelyTight η P :=
      isVaguelyTight_of_thinning_tendstoInLawVague hp hξ hζ hconv
    obtain ⟨Q0, φ, hφ_strict, hQ0_lim⟩ :=
      exists_tendsto_subseq_law_of_isTightMeasureSet
        (X := fun n ω ↦ (η n ω).boundedlyFiniteVersion) htightη
    have hQ0_ae : ∀ᵐ m : BoundedlyFiniteMeasure S ∂(Q0 : Measure (BoundedlyFiniteMeasure S)),
        m.1.IsPointMeasure := by
      have hTID : TendstoInDistribution (fun k ω ↦ (η (φ k) ω).boundedlyFiniteVersion) atTop
          (id : BoundedlyFiniteMeasure S → BoundedlyFiniteMeasure S) (fun k ↦ P (φ k))
          (Q0 : Measure (BoundedlyFiniteMeasure S)) := by
        refine ⟨fun k ↦ ?_, measurable_id.aemeasurable, ?_⟩
        · exact (measurable_boundedlyFiniteVersion.comp (hηp (φ k)).measurable).aemeasurable
        · have htarget : (⟨(Q0 : Measure (BoundedlyFiniteMeasure S)).map id, inferInstance⟩ :
              ProbabilityMeasure (BoundedlyFiniteMeasure S)) = Q0 := by
            apply Subtype.ext
            simp
          rw [htarget]
          exact hQ0_lim
      have hTL : TendstoInLaw (fun k ω ↦ (η (φ k) ω).boundedlyFiniteVersion) atTop
          (id : BoundedlyFiniteMeasure S → BoundedlyFiniteMeasure S) (fun k ↦ P (φ k))
          (Q0 : Measure (BoundedlyFiniteMeasure S)) :=
        (tendstoInLaw_iff_tendstoInDistribution (fun k ↦ hTID.forall_aemeasurable k)
          hTID.aemeasurable_limit).2 hTID
      exact ae_isPointMeasure_coe_of_tendstoInLaw (η := fun k ↦ η (φ k))
        (P := fun k ↦ P (φ k)) (fun k ↦ hηp (φ k)) measurable_id hTL
    let Q : Measure (Measure S) :=
      (Q0 : Measure (BoundedlyFiniteMeasure S)).map (fun m : BoundedlyFiniteMeasure S => (m : Measure S))
    have hQprob : IsProbabilityMeasure Q := by
      dsimp [Q]
      infer_instance
    have hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite ∧ μ.IsPointMeasure := by
      have hbase : ∀ᵐ m : BoundedlyFiniteMeasure S ∂(Q0 : Measure (BoundedlyFiniteMeasure S)),
          ((m : BoundedlyFiniteMeasure S) : Measure S).IsBoundedlyFinite ∧
            ((m : BoundedlyFiniteMeasure S) : Measure S).IsPointMeasure := by
        filter_upwards [hQ0_ae] with m hm
        exact ⟨m.2, hm⟩
      have := (ae_map_iff (f := fun m : BoundedlyFiniteMeasure S => (m : Measure S))
        BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.aemeasurable
        Kallenberg.Internal.PointProcesses.measurableSet_isBoundedlyFinite_and_isPointMeasure).2 hbase
      simpa only [Q] using this
    obtain ⟨Ω₀, m₀, P₀, ζ₀, θ₀, hP₀, hthin, hmp⟩ :=
      exists_thinning_on_extension (S := S) Q hQ (p := p)
    have hθr : IsRandomMeasure θ₀ P₀ := hthin.source.toIsRandomMeasure
    have hζ₀r : IsRandomMeasure ζ₀ P₀ :=
      (Kallenberg.isPointProcess_and_ae_le_of_isThinning hthin).1.toIsRandomMeasure
    have hQ_bv : Q.map (Measure.boundedlyFiniteVersion) = (Q0 : Measure (BoundedlyFiniteMeasure S)) := by
      have h1 : (Measure.map (fun m : BoundedlyFiniteMeasure S => (m : Measure S))
            (Q0 : Measure (BoundedlyFiniteMeasure S))).map Measure.boundedlyFiniteVersion =
          (Q0 : Measure (BoundedlyFiniteMeasure S)).map
            (Measure.boundedlyFiniteVersion ∘ (fun m : BoundedlyFiniteMeasure S => (m : Measure S))) :=
        Measure.map_map measurable_boundedlyFiniteVersion
          BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
      have hfun : (Measure.boundedlyFiniteVersion ∘
          (fun m : BoundedlyFiniteMeasure S => (m : Measure S))) = id := by
        funext m
        exact Subtype.ext (coe_boundedlyFiniteVersion_of_isBoundedlyFinite m.2)
      have h2 : (Q0 : Measure (BoundedlyFiniteMeasure S)).map
          (Measure.boundedlyFiniteVersion ∘ (fun m : BoundedlyFiniteMeasure S => (m : Measure S))) =
          (Q0 : Measure (BoundedlyFiniteMeasure S)) := by
        rw [hfun, Measure.map_id]
      exact h1.trans h2
    have hθ_map_bv : P₀.map (fun ω ↦ (θ₀ ω).boundedlyFiniteVersion) =
        (Q0 : Measure (BoundedlyFiniteMeasure S)) := by
      change P₀.map (Measure.boundedlyFiniteVersion ∘ θ₀) = (Q0 : Measure (BoundedlyFiniteMeasure S))
      rw [← Measure.map_map measurable_boundedlyFiniteVersion hmp.measurable, hmp.map_eq, hQ_bv]
    have hη_sub : TendstoInLawVague (fun k ↦ η (φ k)) atTop θ₀ (fun k ↦ P (φ k)) P₀ := by
      have hTID_sub : TendstoInDistribution
          (fun k ω ↦ (η (φ k) ω).boundedlyFiniteVersion) atTop
          (fun ω ↦ (θ₀ ω).boundedlyFiniteVersion) (fun k ↦ P (φ k)) P₀ := by
        refine ⟨fun k ↦ ?_, (measurable_boundedlyFiniteVersion.comp hthin.source.measurable).aemeasurable, ?_⟩
        · exact (measurable_boundedlyFiniteVersion.comp (hηp (φ k)).measurable).aemeasurable
        · have htarget : (⟨P₀.map (fun ω ↦ (θ₀ ω).boundedlyFiniteVersion), inferInstance⟩ :
              ProbabilityMeasure (BoundedlyFiniteMeasure S)) = Q0 := by
            apply Subtype.ext
            exact hθ_map_bv
          rw [htarget]
          exact hQ0_lim
      have hTL_sub : TendstoInLaw (fun k ω ↦ (η (φ k) ω).boundedlyFiniteVersion) atTop
          (fun ω ↦ (θ₀ ω).boundedlyFiniteVersion) (fun k ↦ P (φ k)) P₀ :=
        (tendstoInLaw_iff_tendstoInDistribution (fun k ↦ hTID_sub.forall_aemeasurable k)
          hTID_sub.aemeasurable_limit).2 hTID_sub
      exact hTL_sub
    have hThin_sub := tendstoInLawVague_iff_and_pair_of_isThinning hp
      (fun k ↦ hξ (φ k)) hthin
    have hξ_sub_ζ₀ : TendstoInLawVague (fun k ↦ ξ (φ k)) atTop ζ₀ (fun k ↦ P (φ k)) P₀ :=
      (hThin_sub.1).2 hη_sub
    have hξ_sub_ζ : TendstoInLawVague (fun k ↦ ξ (φ k)) atTop ζ (fun k ↦ P (φ k)) P' := by
      intro F
      exact (hconv F).comp hφ_strict.tendsto_atTop
    have hIDver : IdentDistrib (fun ω ↦ (ζ ω).boundedlyFiniteVersion)
        (fun ω ↦ (ζ₀ ω).boundedlyFiniteVersion) P' P₀ :=
      identDistrib_of_tendstoInLaw_of_neBot
        (measurable_boundedlyFiniteVersion.comp hζ.measurable).aemeasurable
        (measurable_boundedlyFiniteVersion.comp hζ₀r.measurable).aemeasurable
        hξ_sub_ζ hξ_sub_ζ₀
    have hID : IdentDistrib ζ ζ₀ P' P₀ :=
      (identDistrib_boundedlyFiniteVersion_iff_of_isRandomMeasure hζ hζ₀r).1 hIDver
    have hξ_conv_ζ₀ : TendstoInLawVague ξ atTop ζ₀ P P₀ :=
      (tendstoInLawVague_congr_identDistrib hζ hζ₀r hID).1 hconv
    have hThin := tendstoInLawVague_iff_and_pair_of_isThinning hp hξ hthin
    have hη_conv : TendstoInLawVague η atTop θ₀ P P₀ := (hThin.1).1 hξ_conv_ζ₀
    have hpair : TendstoInLawVaguePair ξ η atTop ζ₀ θ₀ P P₀ := hThin.2 hη_conv
    exact ⟨Ω₀, m₀, P₀, ζ₀, θ₀, hP₀, hthin, hID.symm, hξ_conv_ζ₀, hη_conv, hpair⟩
  · intro hconv
    let _ : TopologicalSpace.MetrizableSpace (BoundedlyFiniteMeasure S) :=
      metrizableSpace_boundedlyFiniteMeasure (S := S)
    let _ : SecondCountableTopology (BoundedlyFiniteMeasure S) :=
      secondCountableTopology_boundedlyFiniteMeasure (S := S)
    let _ : BorelSpace (BoundedlyFiniteMeasure S) :=
      borelSpace_boundedlyFiniteMeasure (S := S)
    let _ : T2Space (BoundedlyFiniteMeasure S) :=
      t2Space_boundedlyFiniteMeasure (S := S)
    have hηp : ∀ n, IsPointProcess (η n) (P n) := fun n ↦ (hξ n).source
    have hζp : IsPointProcess ζ P' := isPointProcess_of_tendstoInLawVague hηp hζ hconv
    have hQ : ∀ᵐ μ ∂(P'.map ζ), μ.IsBoundedlyFinite ∧ μ.IsPointMeasure :=
      Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_and_isPointMeasure_map hζp
    obtain ⟨Ω₀, m₀, P₀, ζ₀, θ₀, hP₀, hthin, hmp⟩ :=
      exists_thinning_on_extension (S := S) (P'.map ζ) hQ (p := p)
    have hθr : IsRandomMeasure θ₀ P₀ := hthin.source.toIsRandomMeasure
    have hIDθ : IdentDistrib θ₀ ζ P₀ P' :=
      ⟨hmp.measurable.aemeasurable, hζp.measurable.aemeasurable, hmp.map_eq⟩
    have hη_conv_θ₀ : TendstoInLawVague η atTop θ₀ P P₀ :=
      (tendstoInLawVague_congr_identDistrib hζ hθr hIDθ.symm).1 hconv
    have hThin := tendstoInLawVague_iff_and_pair_of_isThinning hp hξ hthin
    have hξ_conv_ζ₀ : TendstoInLawVague ξ atTop ζ₀ P P₀ := (hThin.1).2 hη_conv_θ₀
    have hpair : TendstoInLawVaguePair ξ η atTop ζ₀ θ₀ P P₀ := hThin.2 hη_conv_θ₀
    exact ⟨Ω₀, m₀, P₀, ζ₀, θ₀, hP₀, hthin, hIDθ, hξ_conv_ζ₀, hη_conv_θ₀, hpair⟩

end Kallenberg.Internal.VagueConvergence
