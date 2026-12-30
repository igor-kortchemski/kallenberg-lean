/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.WienerLpConvergence
public import Kallenberg.Internal.ErgodicTheory.ConvexSetAlmostSureAverages
public import Kallenberg.Internal.ErgodicTheory.ConvexSetParallelGeometry
public import Kallenberg.Internal.ErgodicTheory.ExtendedValueConvergenceChecks
public import Kallenberg.Internal.Measure.AsymptoticInvariance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Auxiliary results: Convergence in L^p of the averages on convex sets

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SampleAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- The invariant σ-field of the flow of translations pulled back along the boundedly finite
version of a random measure. -/
private noncomputable abbrev jointInvariantsBoundedlyFiniteTranslate {Ω : Type*} {d : ℕ}
    (ξ' : Ω → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) : MeasurableSpace Ω :=
  (MeasurableSpace.jointInvariants (boundedlyFiniteTranslate (d := d))).comap ξ'

/-! ### Translates of the unit cube, and elementary lemmas -/

/-- A bounded subset of `ℝ^d` is contained in a finite union of translates of the half-open
unit cube by integer grid points. -/
private lemma exists_finset_translates_euclideanCube_subset {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Bornology.IsBounded B) :
    ∃ F : Finset (Fin d → ℤ), B ⊆ ⋃ z ∈ F,
      {x : EuclideanSpace ℝ (Fin d) |
        x - Kallenberg.Internal.Measure.gridPoint (d := d) 1 z ∈ Kallenberg.euclideanCube 1} := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin d))).1 hB
  let N : ℕ := Nat.ceil |R|
  let F : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N
  refine ⟨F, fun x hx ↦ ?_⟩
  have hxR : ‖x‖ < R := by
    have := hR hx
    rwa [Metric.mem_ball, dist_zero_right] at this
  let z : Fin d → ℤ := Kallenberg.Internal.Measure.gridIndex (d := d) 1 x
  have hzF : z ∈ F := by
    refine Fintype.mem_piFinset.mpr fun j ↦ ?_
    rw [Finset.mem_Icc]
    have hcoord : |x j| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have hRleN : R ≤ (N : ℝ) := by
      calc R ≤ |R| := le_abs_self R
        _ ≤ (Nat.ceil |R| : ℝ) := Nat.le_ceil |R|
        _ = (N : ℝ) := by simp [N]
    have hxcoord_lt : |x j| < (N : ℝ) := lt_of_le_of_lt hcoord (lt_of_lt_of_le hxR hRleN)
    have hxj_lt : x j < (N : ℝ) := lt_of_le_of_lt (le_abs_self _) hxcoord_lt
    have hneg_lt : -(N : ℝ) < x j := by
      have h1 : -|x j| ≤ x j := neg_abs_le _
      linarith
    rw [show z j = ⌊x j⌋ by simp [z, Kallenberg.Internal.Measure.gridIndex]]
    constructor
    · exact Int.le_floor.mpr (by simpa using le_of_lt hneg_lt)
    · have hfloor_lt_real : ((⌊x j⌋ : ℤ) : ℝ) < (N : ℝ) :=
        lt_of_le_of_lt (Int.floor_le (x j)) hxj_lt
      have hfloor_lt_int : ⌊x j⌋ < (N : ℤ) := by exact_mod_cast hfloor_lt_real
      omega
  refine Set.mem_iUnion₂.mpr ⟨z, hzF, ?_⟩
  intro j
  have hmem := Kallenberg.Internal.Measure.gridPoint_gridIndex_sub_mem (d := d)
    (by norm_num : (0 : ℝ) < 1) x
  have hj := hmem j
  simpa [z, Kallenberg.euclideanCube, PiLp.neg_apply, PiLp.sub_apply, neg_sub] using hj

/-- If `a ≤ x ≤ b`, then `|x - z| ≤ |a - z| + |b - z|`. -/
private lemma abs_sub_le_of_between {a x b z : ℝ} (hax : a ≤ x) (hxb : x ≤ b) :
    |x - z| ≤ |a - z| + |b - z| := by
  rcases le_total z x with hzx | hzx
  · have h1 : |x - z| = x - z := abs_of_nonneg (sub_nonneg.mpr hzx)
    have h2 : |b - z| = b - z := abs_of_nonneg (sub_nonneg.mpr (hzx.trans hxb))
    rw [h1, h2]
    linarith [abs_nonneg (a - z)]
  · have h1 : |x - z| = z - x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hzx), neg_sub]
    have h2 : |a - z| = z - a := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (hax.trans hzx))
    rw [h1, h2]
    linarith [abs_nonneg (b - z)]

/-- The `L^p` norm of `ρ f - g` is bounded by `ρ ‖f - g‖_p + |ρ - 1| ‖g‖_p` for `ρ ≥ 0`. -/
private lemma eLpNorm_const_mul_sub_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Ω → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) :
    eLpNorm (fun ω ↦ ρ * f ω - g ω) p P ≤
      ENNReal.ofReal ρ * eLpNorm (fun ω ↦ f ω - g ω) p P +
        ENNReal.ofReal |ρ - 1| * eLpNorm g p P := by
  have hfsub : AEStronglyMeasurable (fun ω ↦ ρ * f ω - g ω) P :=
    (hf.const_mul ρ).sub hg
  have hpt : ∀ ω, ‖ρ * f ω - g ω‖ ≤ ρ * |f ω - g ω| + |ρ - 1| * |g ω| := by
    intro ω
    have h1 : ρ * f ω - g ω = ρ * (f ω - g ω) + (ρ - 1) * g ω := by ring
    rw [h1, Real.norm_eq_abs]
    calc |ρ * (f ω - g ω) + (ρ - 1) * g ω|
        ≤ |ρ * (f ω - g ω)| + |(ρ - 1) * g ω| := abs_add_le _ _
      _ = ρ * |f ω - g ω| + |ρ - 1| * |g ω| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hρ]
  have hstep1 : eLpNorm (fun ω ↦ ρ * f ω - g ω) p P ≤
      eLpNorm (fun ω ↦ ρ * |f ω - g ω| + |ρ - 1| * |g ω|) p P :=
    eLpNorm_mono_real hfsub hpt
  have hstep2 : eLpNorm (fun ω ↦ ρ * |f ω - g ω| + |ρ - 1| * |g ω|) p P ≤
      eLpNorm (fun ω ↦ ρ * |f ω - g ω|) p P +
        eLpNorm (fun ω ↦ |ρ - 1| * |g ω|) p P :=
    eLpNorm_add_le hp
  have hterm1 : eLpNorm (fun ω ↦ ρ * |f ω - g ω|) p P =
      ENNReal.ofReal ρ * eLpNorm (fun ω ↦ f ω - g ω) p P := by
    have hsmul : (fun ω ↦ ρ * |f ω - g ω|) = ρ • (fun ω ↦ |f ω - g ω|) := rfl
    rw [hsmul, eLpNorm_const_smul]
    have hen : ‖ρ‖ₑ = ENNReal.ofReal ρ := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hρ]
    rw [hen]
    congr 1
    refine eLpNorm_congr_enorm_ae ?_ ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact continuous_abs.comp_aestronglyMeasurable (hf.sub hg)
    · exact hf.sub hg
    · rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_abs]
  have hterm2 : eLpNorm (fun ω ↦ |ρ - 1| * |g ω|) p P =
      ENNReal.ofReal |ρ - 1| * eLpNorm g p P := by
    have hsmul : (fun ω ↦ |ρ - 1| * |g ω|) = |ρ - 1| • (fun ω ↦ |g ω|) := rfl
    rw [hsmul, eLpNorm_const_smul]
    have hen : ‖|ρ - 1|‖ₑ = ENNReal.ofReal |ρ - 1| := by
      rw [Real.enorm_eq_ofReal_abs, abs_abs]
    rw [hen]
    congr 1
    refine eLpNorm_congr_enorm_ae ?_ ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact continuous_abs.comp_aestronglyMeasurable hg
    · exact hg
    · rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_abs]
  calc eLpNorm (fun ω ↦ ρ * f ω - g ω) p P
      ≤ eLpNorm (fun ω ↦ ρ * |f ω - g ω| + |ρ - 1| * |g ω|) p P := hstep1
    _ ≤ eLpNorm (fun ω ↦ ρ * |f ω - g ω|) p P +
        eLpNorm (fun ω ↦ |ρ - 1| * |g ω|) p P := hstep2
    _ = ENNReal.ofReal ρ * eLpNorm (fun ω ↦ f ω - g ω) p P +
        ENNReal.ofReal |ρ - 1| * eLpNorm g p P := by rw [hterm1, hterm2]

/-! ### Covering a bounded set by integer translates of the unit cube -/

/-- The integral over a bounded set of the translated unit-cube mass of a boundedly finite
measure is finite. -/
private lemma lintegral_translate_apply_euclideanCube_lt_top {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [μ.IsBoundedlyFinite]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) :
    (∫⁻ s in D, μ {x | x - s ∈ Kallenberg.euclideanCube (d := d) 1} ∂volume) < ∞ := by
  let E := EuclideanSpace ℝ (Fin d)
  let a : ℝ := (d : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hCsub : Kallenberg.euclideanCube (d := d) 1 ⊆ Metric.ball (0 : E) a := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_lt_of_mem_euclideanCube_one hx
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).1 hD
  have hR_nonneg : 0 ≤ max R 0 := le_max_right R 0
  have hshift_bdd : Bornology.IsBounded (Metric.ball (0 : E) (a + max R 0)) :=
    Metric.isBounded_ball
  have hμball : μ (Metric.ball (0 : E) (a + max R 0)) < ∞ :=
    Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded hshift_bdd
  have hvolD : volume D < ∞ := hD.measure_lt_top
  have hbound : ∀ s ∈ D, μ {x | x - s ∈ Kallenberg.euclideanCube (d := d) 1} ≤
      μ (Metric.ball (0 : E) (a + max R 0)) := by
    intro s hs
    refine measure_mono ?_
    intro x hx
    have hs_norm : ‖s‖ < R := by
      have := hR hs
      rwa [Metric.mem_ball, dist_zero_right] at this
    have hxsub : ‖x - s‖ < a := by
      have := hCsub hx
      rwa [Metric.mem_ball, dist_zero_right] at this
    rw [Metric.mem_ball, dist_zero_right]
    have hRle : R ≤ max R 0 := le_max_left R 0
    have htri : ‖x‖ ≤ ‖x - s‖ + ‖s‖ := by
      have := norm_add_le (x - s) s
      simpa [sub_add_cancel] using this
    nlinarith
  calc (∫⁻ s in D, μ {x | x - s ∈ Kallenberg.euclideanCube (d := d) 1} ∂volume)
      ≤ ∫⁻ _s in D, μ (Metric.ball (0 : E) (a + max R 0)) ∂volume :=
        setLIntegral_mono_ae aemeasurable_const (ae_of_all _ hbound)
    _ = μ (Metric.ball (0 : E) (a + max R 0)) * volume D := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top hμball hvolD

/-- The mass of any bounded measurable set of a stationary random measure is integrable in
`L^p` as soon as the mass of the unit cube is integrable in `L^p`, for `p ≠ 0`. -/
private lemma memLp_measure_apply_of_isBounded {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsStationaryRandomMeasure ξ P) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hξp : MemLp (fun ω ↦ ξ ω (Kallenberg.euclideanCube 1)) p P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBmeas : MeasurableSet B)
    (hBbdd : Bornology.IsBounded B) :
    MemLp (fun ω ↦ (ξ ω B).toReal) p P := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := Kallenberg.euclideanCube 1
  let ξ' : Ω → BoundedlyFiniteMeasure E := fun ω ↦ (ξ ω).boundedlyFiniteVersion
  have hCmeas : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hCbdd : Bornology.IsBounded C := isBounded_euclideanCube_one d
  have hξ'm : Measurable ξ' := measurable_boundedlyFiniteVersion_comp hξ.measurable
  have hCfin : ∀ᵐ ω ∂P, ξ ω C < ∞ := ae_lt_top_of_memLp hp0 hξp
  have hξC_lp : MemLp (fun ω ↦ (ξ ω C).toReal) p P := (memLp_toReal_iff hCfin).mpr hξp
  obtain ⟨F, hF⟩ := exists_finset_translates_euclideanCube_subset (d := d) hBbdd
  let f : BoundedlyFiniteMeasure E → ℝ := fun μ ↦ ((μ : Measure E) C).toReal
  have hf_meas : Measurable f :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe hCmeas).comp
      (BoundedlyFiniteMeasure.measurableEmbedding_val (S := E)).measurable)
  have hfξ'_eq : (fun ω ↦ f (ξ' ω)) =ᵐ[P] fun ω ↦ (ξ ω C).toReal := by
    filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ] with ω hω
    simp only [f, ξ', hω]
  have hfξ'_lp : MemLp (fun ω ↦ f (ξ' ω)) p P := hξC_lp.ae_eq hfξ'_eq.symm
  have hf_map : MemLp f p (P.map ξ') :=
    (memLp_map_measure_iff hf_meas.aestronglyMeasurable hξ'm.aemeasurable).mpr hfξ'_lp
  have hz_lp : ∀ z : Fin d → ℤ,
      MemLp (fun ω ↦ f (boundedlyFiniteTranslate (d := d)
        (Kallenberg.Internal.Measure.gridPoint (d := d) 1 z) (ξ' ω))) p P := by
    intro z
    let s : E := Kallenberg.Internal.Measure.gridPoint (d := d) 1 z
    have hMP : MeasurePreserving (boundedlyFiniteTranslate (d := d) s) (P.map ξ') (P.map ξ') :=
      measurePreserving_boundedlyFiniteTranslate hξ s
    have hcomp : MemLp (f ∘ boundedlyFiniteTranslate (d := d) s) p (P.map ξ') :=
      hf_map.comp_measurePreserving hMP
    exact (memLp_map_measure_iff hcomp.aestronglyMeasurable hξ'm.aemeasurable).mp hcomp
  have hsum_lp : MemLp (fun ω ↦ ∑ z ∈ F, f (boundedlyFiniteTranslate (d := d)
      (Kallenberg.Internal.Measure.gridPoint (d := d) 1 z) (ξ' ω))) p P :=
    memLp_finsetSum F (fun z _ ↦ hz_lp z)
  have hdom : ∀ ω, (ξ' ω : Measure E) B ≤
      ∑ z ∈ F, ((boundedlyFiniteTranslate (d := d)
        (Kallenberg.Internal.Measure.gridPoint (d := d) 1 z) (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C := by
    intro ω
    let μ : Measure E := (ξ' ω : Measure E)
    have h1 : μ B ≤ μ (⋃ z ∈ F, {x |
        x - Kallenberg.Internal.Measure.gridPoint (d := d) 1 z ∈ C}) :=
      measure_mono hF
    have h2 : μ (⋃ z ∈ F, {x |
        x - Kallenberg.Internal.Measure.gridPoint (d := d) 1 z ∈ C}) ≤
        ∑ z ∈ F, μ {x |
          x - Kallenberg.Internal.Measure.gridPoint (d := d) 1 z ∈ C} :=
      measure_biUnion_finset_le F _
    have h3 : ∀ z ∈ F, μ {x |
        x - Kallenberg.Internal.Measure.gridPoint (d := d) 1 z ∈ C} =
        ((boundedlyFiniteTranslate (d := d)
          (Kallenberg.Internal.Measure.gridPoint (d := d) 1 z) (ξ' ω) :
            BoundedlyFiniteMeasure E) : Measure E) C := by
      intro z _
      exact (boundedlyFiniteTranslate_apply
        (Kallenberg.Internal.Measure.gridPoint (d := d) 1 z) (ξ' ω) hCmeas).symm
    calc μ B ≤ μ (⋃ z ∈ F, {x |
          x - Kallenberg.Internal.Measure.gridPoint (d := d) 1 z ∈ C}) := h1
      _ ≤ ∑ z ∈ F, μ {x |
          x - Kallenberg.Internal.Measure.gridPoint (d := d) 1 z ∈ C} := h2
      _ = ∑ z ∈ F, ((boundedlyFiniteTranslate (d := d)
          (Kallenberg.Internal.Measure.gridPoint (d := d) 1 z) (ξ' ω) :
            BoundedlyFiniteMeasure E) : Measure E) C := Finset.sum_congr rfl h3
  have hdom_real : ∀ ω, ((ξ' ω : Measure E) B).toReal ≤
      ∑ z ∈ F, f (boundedlyFiniteTranslate (d := d)
        (Kallenberg.Internal.Measure.gridPoint (d := d) 1 z) (ξ' ω)) := by
    intro ω
    have hμB_fin : (ξ' ω : Measure E) B < ∞ :=
      (inferInstance : ((ξ' ω : BoundedlyFiniteMeasure E) : Measure E).IsBoundedlyFinite).measure_lt_top_of_isBounded hBbdd
    have hsum_fin : ∀ z ∈ F, ((boundedlyFiniteTranslate (d := d)
        (Kallenberg.Internal.Measure.gridPoint (d := d) 1 z) (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C < ∞ := by
      intro z _
      let s : E := Kallenberg.Internal.Measure.gridPoint (d := d) 1 z
      have hbf : ((boundedlyFiniteTranslate (d := d) s (ξ' ω) : BoundedlyFiniteMeasure E) :
          Measure E).IsBoundedlyFinite := inferInstance
      exact hbf.measure_lt_top_of_isBounded hCbdd
    have hle := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun z hz ↦ (hsum_fin z hz).ne))
      (hdom ω)
    rw [ENNReal.toReal_sum (fun z hz ↦ (hsum_fin z hz).ne)] at hle
    exact hle
  have hdom_meas : AEStronglyMeasurable (fun ω ↦ ((ξ' ω : Measure E) B).toReal) P :=
    ((ENNReal.measurable_toReal.comp ((Measure.measurable_coe hBmeas).comp
      (BoundedlyFiniteMeasure.measurableEmbedding_val (S := E)).measurable)).comp hξ'm).aestronglyMeasurable
  have hξ'_lp : MemLp (fun ω ↦ ((ξ' ω : Measure E) B).toReal) p P :=
    MemLp.mono' hsum_lp hdom_meas (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact hdom_real ω)
  have hcongr : (fun ω ↦ ((ξ' ω : Measure E) B).toReal) =ᵐ[P] fun ω ↦ (ξ ω B).toReal := by
    filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ] with ω hω
    rw [hω]
  exact hξ'_lp.ae_eq hcongr

/-! ### The target -/

/-- [kallenberg2021], Theorem 30.10 (Nguyen and Zessin), convergence in `L^p`: if the mass of the
unit cube is in `L^p`, with `1 ≤ p < ∞`, then the convergence also holds in `L^p`. The book's cube
`[0, 1]^d` is closed; the cube here is `[0, 1)^d`, which has almost surely the same mass, since the
mean measure of `ξ` is a multiple of Lebesgue measure. -/
theorem tendstoInLpENNReal_div_volume_sampleIntensity {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsStationaryRandomMeasure ξ P) {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsConvexAveragingSequence B) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hξp : MemLp (fun ω ↦ ξ ω (euclideanCube 1)) p P) :
    TendstoInLpENNReal (fun n ω ↦ ξ ω (B n) / volume (B n)) atTop (sampleIntensity ξ P) p P := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := Kallenberg.euclideanCube 1
  let a : ℝ := (d : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  let Bi : ℕ → Set E := fun n ↦ innerParallel a (B n)
  let Bo : ℕ → Set E := fun n ↦ outerParallel a (B n)
  have hBi : IsConvexAveragingSequence Bi := by
    simpa only [Bi, a] using isConvexAveragingSequence_innerParallel (d := d) ha hB
  have hBo : IsConvexAveragingSequence Bo := by
    simpa only [Bo, a] using isConvexAveragingSequence_outerParallel (d := d) ha hB
  let ξ' : Ω → BoundedlyFiniteMeasure E := fun ω ↦ (ξ ω).boundedlyFiniteVersion
  let f : BoundedlyFiniteMeasure E → ℝ := fun μ ↦ ((μ : Measure E) C).toReal
  let Zreal : Ω → ℝ := fun ω ↦ (sampleIntensity ξ P ω).toReal
  have hCmeas : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hξ'm : Measurable ξ' := measurable_boundedlyFiniteVersion_comp hξ.measurable

  -- Step 1: the averages are in `L^p` and almost surely finite.
  have hX_bdd_lp : ∀ n, MemLp (fun ω ↦ (ξ ω (B n)).toReal) p P := fun n ↦
    memLp_measure_apply_of_isBounded hξ hp0 hξp (hB.measurableSet n) (hB.isBounded n)
  have hXlp : ∀ n, MemLp (fun ω ↦ (ξ ω (B n) / volume (B n)).toReal) p P := by
    intro n
    have h := (hX_bdd_lp n).mul_const ((volume (B n)).toReal)⁻¹
    refine h.ae_eq ?_
    filter_upwards with ω
    rw [ENNReal.toReal_div, div_eq_mul_inv]
  have hzero_vol : ∀ n, volume (B n) = 0 → ∀ᵐ ω ∂P, ξ ω (B n) = 0 := by
    intro n hvol
    have hlint : ∫⁻ ω, ξ ω (B n) ∂P = 0 := by
      have hbind := bind_eq_smul_volume_of_isStationaryRandomMeasure hξ
      calc ∫⁻ ω, ξ ω (B n) ∂P
          = (P.bind ξ) (B n) := by
              rw [Measure.bind_apply (hB.measurableSet n) hξ.measurable.aemeasurable]
        _ = (P.bind ξ C • volume) (B n) :=
              congrArg (fun μ : Measure E ↦ μ (B n)) hbind
        _ = 0 := by rw [Measure.smul_apply, smul_eq_mul, hvol, mul_zero]
    exact (lintegral_eq_zero_iff
      ((Measure.measurable_coe (hB.measurableSet n)).comp hξ.measurable)).mp hlint
  have hXfin : ∀ n, ∀ᵐ ω ∂P, ξ ω (B n) / volume (B n) < ∞ := by
    intro n
    by_cases hvol : volume (B n) = 0
    · filter_upwards [hzero_vol n hvol] with ω hω
      rw [hvol, hω, ENNReal.zero_div]
      exact ENNReal.zero_lt_top
    · filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ] with ω hω
      have hbf : ((ξ' ω : BoundedlyFiniteMeasure E) : Measure E).IsBoundedlyFinite := inferInstance
      have hmeas : ξ ω (B n) = (ξ' ω : Measure E) (B n) := by rw [← hω]
      have hlt : ξ ω (B n) < ∞ := by
        rw [hmeas]
        exact hbf.measure_lt_top_of_isBounded (hB.isBounded n)
      rw [div_eq_mul_inv]
      exact ENNReal.mul_lt_top hlt (ENNReal.inv_ne_top.mpr hvol).lt_top

  -- Step 2: the sample intensity is almost surely finite and its real part is in `L^p`.
  have hCfin : ∀ᵐ ω ∂P, ξ ω C < ∞ := ae_lt_top_of_memLp hp0 hξp
  have hξC_lp : MemLp (fun ω ↦ (ξ ω C).toReal) p P := (memLp_toReal_iff hCfin).mpr hξp
  have hfin : ∫⁻ ω, ξ ω C ∂P < ∞ := by
    have h1 : MemLp (fun ω ↦ ξ ω C) 1 P := hξp.mono_exponent hp
    have hlt : eLpNorm (fun ω ↦ ξ ω C) 1 P < ∞ := h1.eLpNorm_lt_top
    rw [eLpNorm_one_eq_lintegral_enorm h1.aestronglyMeasurable] at hlt
    simpa only [enorm_eq_self] using hlt
  have hcondL : sampleIntensity ξ P =ᵐ[P]
      P⁻[fun ω ↦ ((ξ' ω : Measure E) C) | jointInvariantsBoundedlyFiniteTranslate ξ'] :=
    sampleIntensity_ae_eq_condLExp_boundedlyFiniteVersion hξ
  have hlin' : ∫⁻ ω, ((ξ' ω : Measure E) C) ∂P < ∞ := by
    rw [lintegral_congr_ae ?_]
    · exact hfin
    filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ] with ω hω
    rw [hω]
  have hZfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞ := by
    have hlt : ∀ᵐ ω ∂P, P⁻[fun ω ↦ ((ξ' ω : Measure E) C) | jointInvariantsBoundedlyFiniteTranslate ξ'] ω < ∞ :=
      condLExp_lt_top hlin'.ne
    filter_upwards [hcondL, hlt] with ω hω hltω
    rw [hω]
    exact hltω
  have hcondExp : P[fun ω ↦ ((ξ' ω : Measure E) C).toReal | jointInvariantsBoundedlyFiniteTranslate ξ'] =ᵐ[P] Zreal :=
    condExp_toReal_boundedlyFiniteVersion_ae_eq_toReal_sampleIntensity hξ hfin
  have hg_lp : MemLp (fun ω ↦ ((ξ' ω : Measure E) C).toReal) p P := by
    refine hξC_lp.ae_eq ?_
    filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ] with ω hω
    rw [hω]
  have hZlp : MemLp Zreal p P := by
    have hcond_lp : MemLp (P[fun ω ↦ ((ξ' ω : Measure E) C).toReal | jointInvariantsBoundedlyFiniteTranslate ξ']) p P :=
      MemLp.condExp hp hg_lp
    exact hcond_lp.ae_eq hcondExp

  -- Step 3: the `L^p` averaging limits on the inner and outer parallel sets.
  have hf_map : MemLp f p (P.map ξ') := by
    have hf_meas : Measurable f :=
      ENNReal.measurable_toReal.comp ((Measure.measurable_coe hCmeas).comp
        (BoundedlyFiniteMeasure.measurableEmbedding_val (S := E)).measurable)
    refine (memLp_map_measure_iff hf_meas.aestronglyMeasurable hξ'm.aemeasurable).mpr ?_
    simpa only [f, Function.comp_def] using hg_lp
  have hT : IsMeasurableFlow (boundedlyFiniteTranslate (d := d)) :=
    isMeasurableFlow_boundedlyFiniteTranslate
  have hTξ : ∀ s, MeasurePreserving (boundedlyFiniteTranslate (d := d) s) (P.map ξ') (P.map ξ') :=
    fun s ↦ measurePreserving_boundedlyFiniteTranslate hξ s
  have hlimBi0 := tendsto_eLpNorm_inv_volume_mul_setIntegral_sub_condExp_jointInvariants
    (P := P) (ξ := ξ') (T := boundedlyFiniteTranslate (d := d)) (B := Bi)
    hξ'm hT hTξ hBi hp hp' hf_map
  have hlimBo0 := tendsto_eLpNorm_inv_volume_mul_setIntegral_sub_condExp_jointInvariants
    (P := P) (ξ := ξ') (T := boundedlyFiniteTranslate (d := d)) (B := Bo)
    hξ'm hT hTξ hBo hp hp' hf_map
  let YBi : ℕ → Ω → ℝ := fun n ω ↦
    (volume.real (Bi n))⁻¹ * ∫ s in Bi n, f (boundedlyFiniteTranslate (d := d) s (ξ' ω))
  let YBo : ℕ → Ω → ℝ := fun n ω ↦
    (volume.real (Bo n))⁻¹ * ∫ s in Bo n, f (boundedlyFiniteTranslate (d := d) s (ξ' ω))
  have hlimBi : Tendsto (fun n ↦ eLpNorm (fun ω ↦ YBi n ω - Zreal ω) p P) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ hlimBi0
    filter_upwards with n
    refine eLpNorm_congr_ae ?_
    filter_upwards [hcondExp] with ω hω
    simp only [YBi, f, hω]
    rfl
  have hlimBo : Tendsto (fun n ↦ eLpNorm (fun ω ↦ YBo n ω - Zreal ω) p P) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ hlimBo0
    filter_upwards with n
    refine eLpNorm_congr_ae ?_
    filter_upwards [hcondExp] with ω hω
    simp only [YBo, f, hω]
    rfl

  -- Step 4: the real integral is the `toReal` of the `lintegral`, and the sandwich.
  have hint : ∀ (ω : Ω) (D : Set E),
      ∫ s in D, f (boundedlyFiniteTranslate (d := d) s (ξ' ω)) =
        (∫⁻ s in D, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C ∂volume).toReal := by
    intro ω D
    have hmeas : Measurable fun s : E ↦
        ((boundedlyFiniteTranslate (d := d) s (ξ' ω) : BoundedlyFiniteMeasure E) : Measure E) C :=
      ((Measure.measurable_coe hCmeas).comp
        (BoundedlyFiniteMeasure.measurableEmbedding_val (S := E)).measurable).comp
        (isMeasurableFlow_boundedlyFiniteTranslate.measurable_uncurry.comp
          (measurable_const.prodMk measurable_id))
    have hfin_ae : ∀ᵐ s ∂(volume.restrict D),
        ((boundedlyFiniteTranslate (d := d) s (ξ' ω) : BoundedlyFiniteMeasure E) : Measure E) C < ∞ := by
      refine Eventually.of_forall fun s ↦ ?_
      have hbf : ((boundedlyFiniteTranslate (d := d) s (ξ' ω) : BoundedlyFiniteMeasure E) :
          Measure E).IsBoundedlyFinite := inferInstance
      exact hbf.measure_lt_top_of_isBounded (isBounded_euclideanCube_one d)
    have h := integral_toReal (μ := volume.restrict D)
      (f := fun s : E ↦ ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
        BoundedlyFiniteMeasure E) : Measure E) C) hmeas.aemeasurable hfin_ae
    simpa only [f] using h
  have hlo : ∀ (ω : Ω) (n : ℕ),
      (∫⁻ s in Bi n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C ∂volume) ≤
        ((ξ' ω : Measure E) (B n)) := by
    intro ω n
    have h := lintegral_innerParallel_translate_apply_le_measure
      (μ := ((ξ' ω : BoundedlyFiniteMeasure E) : Measure E)) (hB.measurableSet n)
    have hcongr : (∫⁻ s in innerParallel a (B n),
          ((ξ' ω : Measure E) {x | x - s ∈ C}) ∂volume) =
        ∫⁻ s in Bi n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C ∂volume := by
      refine lintegral_congr fun s ↦ ?_
      exact (boundedlyFiniteTranslate_apply
        (d := d) s (ξ' ω) hCmeas).symm
    calc (∫⁻ s in Bi n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
            BoundedlyFiniteMeasure E) : Measure E) C ∂volume)
        = (∫⁻ s in innerParallel a (B n),
            ((ξ' ω : Measure E) {x | x - s ∈ C}) ∂volume) := hcongr.symm
      _ ≤ ((ξ' ω : Measure E) (B n)) := h
  have hhi : ∀ (ω : Ω) (n : ℕ),
      ((ξ' ω : Measure E) (B n)) ≤
        (∫⁻ s in Bo n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C ∂volume) := by
    intro ω n
    have h := measure_le_lintegral_outerParallel_translate_apply
      (μ := ((ξ' ω : BoundedlyFiniteMeasure E) : Measure E)) (hB.measurableSet n)
    have hcongr : (∫⁻ s in outerParallel a (B n),
          ((ξ' ω : Measure E) {x | x - s ∈ C}) ∂volume) =
        ∫⁻ s in Bo n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C ∂volume := by
      refine lintegral_congr fun s ↦ ?_
      exact (boundedlyFiniteTranslate_apply
        (d := d) s (ξ' ω) hCmeas).symm
    calc ((ξ' ω : Measure E) (B n))
        ≤ (∫⁻ s in outerParallel a (B n),
            ((ξ' ω : Measure E) {x | x - s ∈ C}) ∂volume) := h
      _ = (∫⁻ s in Bo n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
            BoundedlyFiniteMeasure E) : Measure E) C ∂volume) := hcongr
  have hfin_i : ∀ (ω : Ω) (n : ℕ),
      (∫⁻ s in Bi n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C ∂volume) < ∞ := by
    intro ω n
    have hbf : ((ξ' ω : BoundedlyFiniteMeasure E) : Measure E).IsBoundedlyFinite := inferInstance
    exact lt_of_le_of_lt (hlo ω n) (hbf.measure_lt_top_of_isBounded (hB.isBounded n))
  have hfin_o : ∀ (ω : Ω) (n : ℕ),
      (∫⁻ s in Bo n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C ∂volume) < ∞ := by
    intro ω n
    have h := lintegral_translate_apply_euclideanCube_lt_top
      (μ := ((ξ' ω : BoundedlyFiniteMeasure E) : Measure E)) (hBo.isBounded n)
    have hcongr : (∫⁻ s in Bo n, ((ξ' ω : Measure E) {x | x - s ∈ C}) ∂volume) =
        ∫⁻ s in Bo n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C ∂volume := by
      refine lintegral_congr fun s ↦ ?_
      exact (boundedlyFiniteTranslate_apply
        (d := d) s (ξ' ω) hCmeas).symm
    rwa [hcongr] at h

  let ρi : ℕ → ℝ := fun n ↦ (volume (Bi n)).toReal / (volume (B n)).toReal
  let ρo : ℕ → ℝ := fun n ↦ (volume (Bo n)).toReal / (volume (B n)).toReal
  have hρi : Tendsto ρi atTop (𝓝 1) := by
    simpa only [ρi, Bi] using tendsto_volume_real_innerParallel_div_volume (d := d) ha hB
  have hρo : Tendsto ρo atTop (𝓝 1) := by
    simpa only [ρo, Bo] using tendsto_volume_real_outerParallel_div_volume (d := d) ha hB
  have hposB_real : ∀ᶠ n in atTop, 0 < (volume (B n)).toReal :=
    isConvexAveragingSequence_eventually_volume_real_pos hB
  have hposBi_real : ∀ᶠ n in atTop, 0 < (volume (Bi n)).toReal :=
    isConvexAveragingSequence_eventually_volume_real_pos hBi
  have hposBo_real : ∀ᶠ n in atTop, 0 < (volume (Bo n)).toReal :=
    isConvexAveragingSequence_eventually_volume_real_pos hBo
  have hpoint_sandwich : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      ρi n * YBi n ω ≤ (ξ ω (B n) / volume (B n)).toReal ∧
      (ξ ω (B n) / volume (B n)).toReal ≤ ρo n * YBo n ω := by
    filter_upwards [hposB_real, hposBi_real, hposBo_real] with n hnB hnBi hnBo
    filter_upwards [coe_boundedlyFiniteVersion_ae_eq hξ] with ω hμω
    have hr_ne : (volume (B n)).toReal ≠ 0 := hnB.ne'
    have hρi_YBi : ρi n * YBi n ω =
        (∫⁻ s in Bi n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C ∂volume).toReal /
            (volume (B n)).toReal := by
      simp only [ρi, YBi, Measure.real]
      rw [hint ω (Bi n)]
      field_simp [hnBi.ne', hr_ne]
    have hρo_YBo : ρo n * YBo n ω =
        (∫⁻ s in Bo n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C ∂volume).toReal /
            (volume (B n)).toReal := by
      simp only [ρo, YBo, Measure.real]
      rw [hint ω (Bo n)]
      field_simp [hnBo.ne', hr_ne]
    have hX_eq : (ξ ω (B n) / volume (B n)).toReal =
        ((ξ' ω : Measure E) (B n)).toReal / (volume (B n)).toReal := by
      rw [ENNReal.toReal_div, ← hμω]
    have hbf : ((ξ' ω : BoundedlyFiniteMeasure E) : Measure E).IsBoundedlyFinite := inferInstance
    have hlo_num : (∫⁻ s in Bi n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C ∂volume).toReal ≤
        ((ξ' ω : Measure E) (B n)).toReal :=
      ENNReal.toReal_mono (ne_of_lt (hbf.measure_lt_top_of_isBounded (hB.isBounded n))) (hlo ω n)
    have hhi_num : ((ξ' ω : Measure E) (B n)).toReal ≤
        (∫⁻ s in Bo n, ((boundedlyFiniteTranslate (d := d) s (ξ' ω) :
          BoundedlyFiniteMeasure E) : Measure E) C ∂volume).toReal :=
      ENNReal.toReal_mono (ne_of_lt (hfin_o ω n)) (hhi ω n)
    refine ⟨?_, ?_⟩
    · rw [hρi_YBi, hX_eq]
      exact div_le_div_of_nonneg_right hlo_num hnB.le
    · rw [hX_eq, hρo_YBo]
      exact div_le_div_of_nonneg_right hhi_num hnB.le

  -- Step 5: the `L^p` squeeze.
  let Bnd : ℕ → ℝ≥0∞ := fun n ↦
    (ENNReal.ofReal (ρi n) * eLpNorm (fun ω ↦ YBi n ω - Zreal ω) p P +
      ENNReal.ofReal |ρi n - 1| * eLpNorm Zreal p P) +
    (ENNReal.ofReal (ρo n) * eLpNorm (fun ω ↦ YBo n ω - Zreal ω) p P +
      ENNReal.ofReal |ρo n - 1| * eLpNorm Zreal p P)
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (fun ω ↦ (ξ ω (B n) / volume (B n)).toReal - Zreal ω) p P ≤ Bnd n := by
    filter_upwards [hpoint_sandwich,
      hlimBi.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ∞ by simp)),
      hlimBo.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ∞ by simp))] with n hpt hBi_fin hBo_fin
    have hYBi_mem : MemLp (YBi n) p P := by
      have hsub : MemLp (fun ω ↦ YBi n ω - Zreal ω) p P := hBi_fin
      have hsum : MemLp (fun ω ↦ (YBi n ω - Zreal ω) + Zreal ω) p P :=
        hsub.add hZlp
      simpa only [sub_add_cancel] using hsum
    have hYBo_mem : MemLp (YBo n) p P := by
      have hsub : MemLp (fun ω ↦ YBo n ω - Zreal ω) p P := hBo_fin
      have hsum : MemLp (fun ω ↦ (YBo n ω - Zreal ω) + Zreal ω) p P :=
        hsub.add hZlp
      simpa only [sub_add_cancel] using hsum
    have hX_mem : MemLp (fun ω ↦ (ξ ω (B n) / volume (B n)).toReal) p P := hXlp n
    have hpt_abs : ∀ᵐ ω ∂P,
        ‖(ξ ω (B n) / volume (B n)).toReal - Zreal ω‖ ≤
          |ρi n * YBi n ω - Zreal ω| + |ρo n * YBo n ω - Zreal ω| := by
      filter_upwards [hpt] with ω hω
      exact abs_sub_le_of_between hω.1 hω.2
    have hstep1 : eLpNorm (fun ω ↦ (ξ ω (B n) / volume (B n)).toReal - Zreal ω) p P ≤
        eLpNorm (fun ω ↦ |ρi n * YBi n ω - Zreal ω| + |ρo n * YBo n ω - Zreal ω|) p P :=
      eLpNorm_mono_ae_real (hX_mem.sub hZlp).aestronglyMeasurable hpt_abs
    have hstep2 : eLpNorm (fun ω ↦ |ρi n * YBi n ω - Zreal ω| + |ρo n * YBo n ω - Zreal ω|) p P ≤
        eLpNorm (fun ω ↦ |ρi n * YBi n ω - Zreal ω|) p P +
          eLpNorm (fun ω ↦ |ρo n * YBo n ω - Zreal ω|) p P :=
      eLpNorm_add_le hp
    have hnorm_i : eLpNorm (fun ω ↦ |ρi n * YBi n ω - Zreal ω|) p P =
        eLpNorm (fun ω ↦ ρi n * YBi n ω - Zreal ω) p P := by
      refine eLpNorm_congr_enorm_ae ?_ ?_ (Eventually.of_forall fun ω ↦ ?_)
      · exact continuous_abs.comp_aestronglyMeasurable
          (((hYBi_mem.const_mul (ρi n)).sub hZlp).aestronglyMeasurable)
      · exact ((hYBi_mem.const_mul (ρi n)).sub hZlp).aestronglyMeasurable
      · rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_abs]
    have hnorm_o : eLpNorm (fun ω ↦ |ρo n * YBo n ω - Zreal ω|) p P =
        eLpNorm (fun ω ↦ ρo n * YBo n ω - Zreal ω) p P := by
      refine eLpNorm_congr_enorm_ae ?_ ?_ (Eventually.of_forall fun ω ↦ ?_)
      · exact continuous_abs.comp_aestronglyMeasurable
          (((hYBo_mem.const_mul (ρo n)).sub hZlp).aestronglyMeasurable)
      · exact ((hYBo_mem.const_mul (ρo n)).sub hZlp).aestronglyMeasurable
      · rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_abs]
    have hρi_nonneg : 0 ≤ ρi n := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hρo_nonneg : 0 ≤ ρo n := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hbound_i := eLpNorm_const_mul_sub_le (p := p) (P := P) hp
      (f := YBi n) (g := Zreal) (ρ := ρi n) hρi_nonneg
      hYBi_mem.aestronglyMeasurable hZlp.aestronglyMeasurable
    have hbound_o := eLpNorm_const_mul_sub_le (p := p) (P := P) hp
      (f := YBo n) (g := Zreal) (ρ := ρo n) hρo_nonneg
      hYBo_mem.aestronglyMeasurable hZlp.aestronglyMeasurable
    calc eLpNorm (fun ω ↦ (ξ ω (B n) / volume (B n)).toReal - Zreal ω) p P
        ≤ eLpNorm (fun ω ↦ |ρi n * YBi n ω - Zreal ω| + |ρo n * YBo n ω - Zreal ω|) p P :=
          hstep1
      _ ≤ eLpNorm (fun ω ↦ |ρi n * YBi n ω - Zreal ω|) p P +
          eLpNorm (fun ω ↦ |ρo n * YBo n ω - Zreal ω|) p P := hstep2
      _ = eLpNorm (fun ω ↦ ρi n * YBi n ω - Zreal ω) p P +
          eLpNorm (fun ω ↦ ρo n * YBo n ω - Zreal ω) p P := by rw [hnorm_i, hnorm_o]
      _ ≤ (ENNReal.ofReal (ρi n) * eLpNorm (fun ω ↦ YBi n ω - Zreal ω) p P +
            ENNReal.ofReal |ρi n - 1| * eLpNorm Zreal p P) +
          (ENNReal.ofReal (ρo n) * eLpNorm (fun ω ↦ YBo n ω - Zreal ω) p P +
            ENNReal.ofReal |ρo n - 1| * eLpNorm Zreal p P) := add_le_add hbound_i hbound_o
      _ = Bnd n := rfl
  have hBnd_tendsto : Tendsto Bnd atTop (𝓝 0) := by
    have hEZ_ne_top : eLpNorm Zreal p P ≠ ∞ := hZlp.ne
    have hρi_enn : Tendsto (fun n ↦ ENNReal.ofReal (ρi n)) atTop (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal hρi
    have hρo_enn : Tendsto (fun n ↦ ENNReal.ofReal (ρo n)) atTop (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal hρo
    have habsρi_enn : Tendsto (fun n ↦ ENNReal.ofReal |ρi n - 1|) atTop (𝓝 0) := by
      have h : Tendsto (fun n ↦ |ρi n - 1|) atTop (𝓝 0) := by
        simpa using (hρi.sub_const 1).abs
      simpa using ENNReal.tendsto_ofReal h
    have habsρo_enn : Tendsto (fun n ↦ ENNReal.ofReal |ρo n - 1|) atTop (𝓝 0) := by
      have h : Tendsto (fun n ↦ |ρo n - 1|) atTop (𝓝 0) := by
        simpa using (hρo.sub_const 1).abs
      simpa using ENNReal.tendsto_ofReal h
    have ht1 : Tendsto (fun n ↦ ENNReal.ofReal (ρi n) *
        eLpNorm (fun ω ↦ YBi n ω - Zreal ω) p P) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.mul hρi_enn (Or.inl one_ne_zero) hlimBi
        (Or.inr ENNReal.one_ne_top)
      simpa using h
    have ht2 : Tendsto (fun n ↦ ENNReal.ofReal |ρi n - 1| * eLpNorm Zreal p P) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.mul habsρi_enn (Or.inr hEZ_ne_top)
        (tendsto_const_nhds (x := eLpNorm Zreal p P)) (Or.inr ENNReal.zero_ne_top)
      simpa using h
    have ht3 : Tendsto (fun n ↦ ENNReal.ofReal (ρo n) *
        eLpNorm (fun ω ↦ YBo n ω - Zreal ω) p P) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.mul hρo_enn (Or.inl one_ne_zero) hlimBo
        (Or.inr ENNReal.one_ne_top)
      simpa using h
    have ht4 : Tendsto (fun n ↦ ENNReal.ofReal |ρo n - 1| * eLpNorm Zreal p P) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.mul habsρo_enn (Or.inr hEZ_ne_top)
        (tendsto_const_nhds (x := eLpNorm Zreal p P)) (Or.inr ENNReal.zero_ne_top)
      simpa using h
    have h12 : Tendsto (fun n ↦
        ENNReal.ofReal (ρi n) * eLpNorm (fun ω ↦ YBi n ω - Zreal ω) p P +
        ENNReal.ofReal |ρi n - 1| * eLpNorm Zreal p P) atTop (𝓝 0) := by
      simpa using ht1.add ht2
    have h34 : Tendsto (fun n ↦
        ENNReal.ofReal (ρo n) * eLpNorm (fun ω ↦ YBo n ω - Zreal ω) p P +
        ENNReal.ofReal |ρo n - 1| * eLpNorm Zreal p P) atTop (𝓝 0) := by
      simpa using ht3.add ht4
    have h1234 := h12.add h34
    simpa only [Bnd, add_zero] using h1234

  refine (tendstoInLpENNReal_iff_toReal (P := P) hp0).mpr ⟨hXfin, hZfin, hXlp, hZlp, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBnd_tendsto
    (Eventually.of_forall fun _ ↦ bot_le) hbound

end Kallenberg.Internal.ErgodicTheory
