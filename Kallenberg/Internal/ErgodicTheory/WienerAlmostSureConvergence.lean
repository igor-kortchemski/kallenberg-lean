/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.BirkhoffPointwiseConvergence
public import Kallenberg.Internal.ErgodicTheory.ConvexAveragingSequences
public import Kallenberg.Internal.ErgodicTheory.InvariantFunctions
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureMaximalInequality
public import Kallenberg.Internal.ErgodicTheory.AbstractMeanErgodicTheorem
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureDensities
public import Kallenberg.Invariance.Asymptotic
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Auxiliary results: Wiener's theorem: almost sure convergence for integrable functions

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConvexAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Integrability along orbits over a convex averaging sequence -/

section OrbitAverages

variable {d : ℕ} {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
  {T : EuclideanSpace ℝ (Fin d) → S → S} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}

/-- Almost surely, the orbit of a measurable integrable real function is integrable over every set
of a convex averaging sequence. -/
private theorem ae_forall_integrableOn_convexAverage (hT : IsMeasurableFlow T)
    (hTQ : ∀ s, MeasurePreserving (T s) Q Q) (hB : IsConvexAveragingSequence B)
    {g : S → ℝ} (hg : Measurable g) (hgint : Integrable g Q) :
    ∀ᵐ x ∂Q, ∀ n, IntegrableOn (fun s ↦ g (T s x)) (B n) := by
  have hfun_meas : ∀ x : S, Measurable fun s : EuclideanSpace ℝ (Fin d) ↦ g (T s x) := fun x ↦
    hg.comp (hT.measurable_uncurry.comp (measurable_const.prodMk measurable_id))
  have hfin : ∀ n : ℕ, ∀ᵐ x ∂Q,
      (∫⁻ s in B n, ‖g (T s x)‖ₑ ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) < ∞ := by
    intro n
    let F : S → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x s ↦
      (B n).indicator (fun s ↦ ‖g (T s x)‖ₑ) s
    have hFmeas : Measurable (Function.uncurry F) := by
      have h1 : Measurable fun p : S × EuclideanSpace ℝ (Fin d) ↦ ‖g (T p.2 p.1)‖ₑ :=
        hg.enorm.comp hT.measurable_uncurry
      have h2 : MeasurableSet {p : S × EuclideanSpace ℝ (Fin d) | p.2 ∈ B n} :=
        measurable_snd (hB.measurableSet n)
      have h3 := h1.indicator h2
      convert h3 using 1
      ext p
      simp [F, Function.uncurry, Set.indicator]
    have hmeas : Measurable fun x : S ↦
        ∫⁻ s in B n, ‖g (T s x)‖ₑ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      have hInt : Measurable fun x : S ↦ ∫⁻ s, Function.uncurry F (x, s) ∂volume :=
        hFmeas.lintegral_prod_right' (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      convert hInt using 1
      funext x
      rw [← lintegral_indicator (hB.measurableSet n)]
      rfl
    have heq : ∫⁻ x, (∫⁻ s in B n, ‖g (T s x)‖ₑ ∂volume) ∂Q =
        (∫⁻ x, ‖g x‖ₑ ∂Q) * volume (B n) := by
      have hL : ∫⁻ x, (∫⁻ s in B n, ‖g (T s x)‖ₑ ∂volume) ∂Q =
          ∫⁻ x, ∫⁻ s, F x s ∂volume ∂Q := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_indicator (hB.measurableSet n)]
      rw [hL, lintegral_lintegral_swap (f := F) (μ := Q) (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hFmeas.aemeasurable]
      have hinner : ∀ s : EuclideanSpace ℝ (Fin d),
          ∫⁻ x, F x s ∂Q =
            (B n).indicator (fun _ ↦ ∫⁻ x, ‖g x‖ₑ ∂Q) s := by
        intro s
        by_cases hs : s ∈ B n
        · have hFs : (fun x ↦ F x s) = fun x ↦ ‖g (T s x)‖ₑ := by
            funext x
            simp [F, hs]
          rw [hFs, Set.indicator_of_mem hs]
          rw [← lintegral_map (μ := Q) (f := fun x ↦ ‖g x‖ₑ) (g := T s)
            (hg.enorm) (hTQ s).measurable, (hTQ s).map_eq]
        · have hFs : (fun x ↦ F x s) = fun _ ↦ (0 : ℝ≥0∞) := by
            funext x
            simp [F, hs]
          rw [hFs, Set.indicator_of_notMem hs]
          simp
      simp_rw [hinner]
      rw [lintegral_indicator (hB.measurableSet n), setLIntegral_const, mul_comm]
    have hlt : ∫⁻ x, (∫⁻ s in B n, ‖g (T s x)‖ₑ ∂volume) ∂Q < ∞ := by
      rw [heq]
      exact ENNReal.mul_lt_top hgint.2 (isConvexAveragingSequence_volume_lt_top hB n)
    exact ae_lt_top hmeas hlt.ne
  filter_upwards [ae_all_iff.2 hfin] with x hx n
  exact ⟨(hfun_meas x).aestronglyMeasurable, hx n⟩

/-- If two functions agree almost everywhere for a probability measure, then along the orbits of a
measure-preserving measurable flow they agree for almost every starting point and almost every time.
-/
private theorem flow_ae_eq_of_ae_eq (hT : IsMeasurableFlow T)
    (hTQ : ∀ s, MeasurePreserving (T s) Q Q) {f g : S → ℝ} (hfg : f =ᵐ[Q] g) :
    ∀ᵐ x ∂Q, ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), f (T s x) = g (T s x) := by
  have hnull : Q {x | f x ≠ g x} = 0 := ae_iff.1 hfg
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null hnull
  let A : S → EuclideanSpace ℝ (Fin d) → Prop := fun x s ↦ T s x ∉ N
  have hmeas : MeasurableSet {p : S × EuclideanSpace ℝ (Fin d) | A p.1 p.2} :=
    (hT.measurable_uncurry hNm).compl
  have hswap : ∀ᵐ x ∂Q, ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), A x s :=
    (Measure.ae_ae_comm (μ := Q) (ν := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p := A) hmeas).2
      (Filter.Eventually.of_forall fun s ↦ by
        have hpre : Q {x | ¬ A x s} = 0 := by
          have hset : {x | ¬ A x s} = (T s) ⁻¹' N := by
            ext x
            simp [A]
          rw [hset, ← Measure.map_apply (hTQ s).measurable hNm, (hTQ s).map_eq, hN0]
        exact ae_iff.2 hpre)
  filter_upwards [hswap] with x hx
  filter_upwards [hx] with s hs
  by_contra hne
  exact hs (hsub hne)

omit [IsProbabilityMeasure Q] in
/-- The conditional expectation given the jointly invariant σ-field is exactly invariant under every
map of the flow. -/
private theorem condExp_jointInvariants_comp_eq {g : S → ℝ} (s : EuclideanSpace ℝ (Fin d)) :
    (Q[g | MeasurableSpace.jointInvariants T]) ∘ T s =
      Q[g | MeasurableSpace.jointInvariants T] := by
  have hcond_smeas : StronglyMeasurable (Q[g | MeasurableSpace.jointInvariants T]) :=
    (stronglyMeasurable_condExp (m := MeasurableSpace.jointInvariants T) (μ := Q) (f := g)).mono
      (jointInvariants_le T)
  have hcond_meas : Measurable (Q[g | MeasurableSpace.jointInvariants T]) := hcond_smeas.measurable
  have hIle : MeasurableSpace.jointInvariants T ≤ MeasurableSpace.invariants (T s) :=
    inf_le_right.trans (iInf_le _ s)
  have hcond_I : Measurable[MeasurableSpace.jointInvariants T] (Q[g | MeasurableSpace.jointInvariants T]) :=
    (stronglyMeasurable_condExp (m := MeasurableSpace.jointInvariants T) (μ := Q) (f := g)).measurable
  have hcond_inv : Measurable[MeasurableSpace.invariants (T s)]
      (Q[g | MeasurableSpace.jointInvariants T]) :=
    Measurable.mono hcond_I hIle le_rfl
  exact (comp_eq_iff_measurable_invariants hcond_meas).2 hcond_inv

omit [IsProbabilityMeasure Q] in
/-- Averaging an exactly invariant integrable function over a probability measure gives back its
value. -/
private theorem integral_convexAverage_condExp_comp_eq (hB : IsConvexAveragingSequence B)
    {g : S → ℝ} (n : ℕ) (x : S) :
    ∫ s, (Q[g | MeasurableSpace.jointInvariants T]) (T s x) ∂(convexAverageMeasure B n) =
      Q[g | MeasurableSpace.jointInvariants T] x := by
  have : IsProbabilityMeasure (convexAverageMeasure B n) :=
    convexAverageMeasure_isProbabilityMeasure hB n
  have hinv : ∀ s, (Q[g | MeasurableSpace.jointInvariants T]) (T s x) =
      Q[g | MeasurableSpace.jointInvariants T] x := fun s ↦
    congrFun (condExp_jointInvariants_comp_eq (T := T) s) x
  simp_rw [hinv]
  simp

/-- For a bounded measurable function, the difference between its convex average along the flow and
the convex average of its orbit average is asymptotically zero at every point. -/
private theorem tendsto_convexAverage_sub_flowAverage_conv (hT : IsMeasurableFlow T)
    (hB : IsConvexAveragingSequence B)
    (hν : Measure.IsAsymptoticallyInvariant (convexAverageMeasure B) atTop)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {u : S → ℝ} (hu : Measurable u) {C : ℝ} (hC : ∀ x, |u x| ≤ C) (x : S) :
    Tendsto (fun n : ℕ ↦
      (∫ s, u (T s x) ∂(convexAverageMeasure B n)) -
      (∫ s, (∫ t, u (T t (T s x)) ∂ρ) ∂(convexAverageMeasure B n)))
      atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν : ℕ → Measure E := convexAverageMeasure B
  have hmeas_y : Measurable fun y : E ↦ u (T y x) :=
    hu.comp (hT.measurable_uncurry.comp (measurable_const.prodMk measurable_id))
  have houter : ∀ s t : E, u (T t (T s x)) = u (T (s + t) x) := by
    intro s t
    congr 1
    calc T t (T s x) = (T t ∘ T s) x := rfl
      _ = T (t + s) x := by rw [← hT.add t s]
      _ = T (s + t) x := by rw [add_comm]
  have hint_eq : ∀ n : ℕ,
      (∫ s, (∫ t, u (T t (T s x)) ∂ρ) ∂ν n) = ∫ y, u (T y x) ∂(ν n ∗ ρ) := by
    intro n
    have : IsProbabilityMeasure (ν n) := convexAverageMeasure_isProbabilityMeasure hB n
    have hint : Integrable (fun y : E ↦ u (T y x)) (ν n ∗ ρ) :=
      Integrable.of_bound hmeas_y.aestronglyMeasurable C (.of_forall fun y ↦ hC (T y x))
    rw [integral_conv hint]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    exact integral_congr_ae (ae_of_all _ fun t ↦ houter s t)
  have hdiff : ∀ n : ℕ,
      (∫ s, u (T s x) ∂ν n) - (∫ s, (∫ t, u (T t (T s x)) ∂ρ) ∂ν n) =
        (∫ y, u (T y x) ∂ν n) - (∫ y, u (T y x) ∂(ν n ∗ ρ)) := by
    intro n
    rw [hint_eq n]
  have hbound : ∀ n : ℕ,
      ‖((∫ s, u (T s x) ∂ν n) -
        (∫ s, (∫ t, u (T t (T s x)) ∂ρ) ∂ν n))‖ₑ ≤
          ENNReal.ofReal (2 * C) * etvDist (ν n) (ν n ∗ ρ) := by
    intro n
    have : IsProbabilityMeasure (ν n) := convexAverageMeasure_isProbabilityMeasure hB n
    rw [hdiff n]
    exact enorm_integral_sub_integral_le_mul_etvDist (ν n) (ν n ∗ ρ) hmeas_y
      (fun y ↦ hC (T y x))
  have htv := Measure.IsAsymptoticallyInvariant.tendsto_etvDist_conv (convexAverageMeasure B) hν ρ
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * C) * etvDist (ν n) (ν n ∗ ρ)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * C)) htv
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using this
  have hnorm : Tendsto (fun n : ℕ ↦
      ‖((∫ s, u (T s x) ∂ν n) -
        (∫ s, (∫ t, u (T t (T s x)) ∂ρ) ∂ν n))‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) hbound
  exact tendsto_zero_iff_enorm_tendsto_zero.2 hnorm

/-- The maximal inequality for convex averages of a real measurable integrable function along a
measure-preserving flow, restricted to the tail starting at a set of positive volume. -/
private theorem mul_measure_lt_iSup_convexAverage_le (hT : IsMeasurableFlow T)
    (hTQ : ∀ s, MeasurePreserving (T s) Q Q) (hB : IsConvexAveragingSequence B)
    {n0 : ℕ} (hvol : 0 < volume (B n0)) {h : S → ℝ} (hh : Measurable h) (hhint : Integrable h Q)
    (r : ℝ≥0∞) :
    r * Q {x | r < ⨆ k, ‖∫ s, h (T s x) ∂(convexAverageMeasure B (n0 + k))‖ₑ} ≤
      ((2 * d).choose d : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ ∂Q) := by
  let E := EuclideanSpace ℝ (Fin d)
  let η : S → Measure E := fun x ↦
    (volume : Measure E).withDensity fun s ↦ ‖h (T s x)‖ₑ
  have hstat := isStationaryRandomMeasure_withDensity_flow (P := Q) (ξ := id)
    (hξ := measurable_id) (hT := hT) (hTξ := by simpa using hTQ) (hf := hh.enorm) hhint.2
  obtain ⟨hstat, hbind⟩ := hstat
  let Bt : ℕ → Set E := fun k ↦ B (n0 + k)
  have hmono : Monotone Bt := fun k l hkl ↦ hB.monotone (Nat.add_le_add_left hkl n0)
  have hconv : ∀ k, Convex ℝ (Bt k) := fun k ↦ hB.convex (n0 + k)
  have hmeas : ∀ k, MeasurableSet (Bt k) := fun k ↦ hB.measurableSet (n0 + k)
  have hbdd : ∀ k, Bornology.IsBounded (Bt k) := fun k ↦ hB.isBounded (n0 + k)
  have h0 : 0 < volume (Bt 0) := by simpa [Bt] using hvol
  have hmax := mul_measure_lt_iSup_div_volume_le (d := d) (P := Q) hstat hbind hmono hconv
    hmeas hbdd h0 r
  have hsub : {x | r < ⨆ k, ‖∫ s, h (T s x) ∂(convexAverageMeasure B (n0 + k))‖ₑ} ⊆
      {x | r < ⨆ k, η x (Bt k) / volume (Bt k)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    refine lt_of_lt_of_le hx (iSup_le fun k ↦ ?_)
    have hvolpos : 0 < volume (Bt k) := by
      refine hvol.trans_le (measure_mono ?_)
      exact hB.monotone (Nat.le_add_right n0 k)
    have hνeq : convexAverageMeasure B (n0 + k) =
        (volume (Bt k))⁻¹ • volume.restrict (Bt k) := by
      change (if volume (Bt k) = 0 then Measure.dirac 0 else ProbabilityTheory.cond volume (Bt k)) = _
      simp [hvolpos.ne', ProbabilityTheory.cond]
    calc ‖∫ s, h (T s x) ∂(convexAverageMeasure B (n0 + k))‖ₑ
        ≤ ∫⁻ s, ‖h (T s x)‖ₑ ∂(convexAverageMeasure B (n0 + k)) :=
          enorm_integral_le_lintegral_enorm _
      _ = (volume (Bt k))⁻¹ * ∫⁻ s in Bt k, ‖h (T s x)‖ₑ ∂volume := by
          rw [hνeq, lintegral_smul_measure, smul_eq_mul]
      _ = η x (Bt k) / volume (Bt k) := by
          rw [ENNReal.div_eq_inv_mul]
          congr 1
          exact (withDensity_apply (μ := (volume : Measure E))
            (f := fun s ↦ ‖h (T s x)‖ₑ) (hB.measurableSet (n0 + k))).symm
      _ ≤ ⨆ k, η x (Bt k) / volume (Bt k) := le_iSup (fun k ↦ η x (Bt k) / volume (Bt k)) k
  calc r * Q {x | r < ⨆ k, ‖∫ s, h (T s x) ∂(convexAverageMeasure B (n0 + k))‖ₑ}
      ≤ r * Q {x | r < ⨆ k, η x (Bt k) / volume (Bt k)} := by
        exact mul_le_mul' le_rfl (measure_mono hsub)
    _ ≤ ((2 * d).choose d : ℝ≥0∞) * (∫⁻ x, ‖h x‖ₑ ∂Q) := by
        simpa [mul_comm] using hmax

/-- Convert an upper bound for a scaled extended-real measure into a real inequality. -/
private theorem toReal_mul_measure_le_of_ofReal_mul_le {μ : Measure S} {A : Set S} {r : ℝ}
    {a : ℝ≥0∞} (ha : a ≠ ∞) (hr : 0 ≤ r) (h : ENNReal.ofReal r * μ A ≤ a) :
    r * μ.real A ≤ a.toReal := by
  have hreal := ENNReal.toReal_mono ha h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr, Measure.real] using hreal

/-- On the state space with a probability measure preserved by a measurable flow, the convex
averages of a measurable integrable real function converge almost surely to its conditional
expectation given the jointly invariant σ-field. -/
private theorem ae_tendsto_convexAverage_condExp_jointInvariants (hT : IsMeasurableFlow T)
    (hTQ : ∀ s, MeasurePreserving (T s) Q Q) (hB : IsConvexAveragingSequence B)
    {g : S → ℝ} (hg : Measurable g) (hgint : Integrable g Q) :
    ∀ᵐ x ∂Q, Tendsto (fun n ↦ ∫ s, g (T s x) ∂(convexAverageMeasure B n)) atTop
      (𝓝 (Q[g | MeasurableSpace.jointInvariants T] x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν : ℕ → Measure E := convexAverageMeasure B
  let bar : S → ℝ := Q[g | MeasurableSpace.jointInvariants T]
  have hbar_meas : Measurable bar :=
    ((stronglyMeasurable_condExp (m := MeasurableSpace.jointInvariants T) (μ := Q) (f := g)).mono
      (jointInvariants_le T)).measurable
  have hν_inv : Measure.IsAsymptoticallyInvariant ν atTop :=
    isAsymptoticallyInvariant_convexAverageMeasure hB
  have hν_prob : ∀ n : ℕ, IsProbabilityMeasure (ν n) :=
    convexAverageMeasure_isProbabilityMeasure hB
  have hint_good := ae_forall_integrableOn_convexAverage (d := d) (Q := Q) (T := T) (B := B) hT hTQ hB hg hgint
  obtain ⟨n0, hn0⟩ := (isConvexAveragingSequence_eventually_volume_pos hB).exists
  have hgm : MemLp g 1 Q := memLp_one_iff_integrable.2 hgint
  let κR : ℝ := ((2 * d).choose d : ℝ)
  let κE : ℝ≥0∞ := ((2 * d).choose d : ℝ≥0∞)
  have hκ_pos : 0 < κR := by
    dsimp [κR]
    exact_mod_cast Nat.choose_pos (by omega : d ≤ 2 * d)
  have hL_threshold : ∀ l : ℝ, 0 < l → ∀ᵐ x ∂Q,
      limsup (fun n ↦ ‖∫ s, g (T s x) ∂ν n - bar x‖ₑ) atTop ≤
        ENNReal.ofReal (5 * l) := by
    intro l hl
    have hlpos : 0 < l := hl
    let Efin : Set S := {x | ENNReal.ofReal (5 * l) <
      limsup (fun n ↦ ‖∫ s, g (T s x) ∂ν n - bar x‖ₑ) atTop}
    have hε_bound : ∀ ε : ℝ, 0 < ε → Q.real Efin ≤ ((2 * κR + 1) * ε) / l := by
      intro ε hε
      let εE : ℝ≥0∞ := ENNReal.ofReal ε
      have hεE0 : εE ≠ 0 := ENNReal.ofReal_pos.2 hε |>.ne'
      obtain ⟨φ, hφ, hφmem⟩ := hgm.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hεE0
      let u : S → ℝ := ⇑φ
      have hu_meas : Measurable u := φ.measurable
      have hu_int : Integrable u Q := memLp_one_iff_integrable.1 hφmem
      obtain ⟨C, hC_norm⟩ := φ.exists_forall_norm_le
      have hC_abs : ∀ x, |u x| ≤ C := fun x ↦ by
        simpa [Real.norm_eq_abs, u] using hC_norm x
      have hC_norm' : ∀ x, ‖u x‖ ≤ C := hC_norm
      obtain ⟨ρ, hρ_prob, hρ_inv⟩ := exists_isProbabilityMeasure_isAsymptoticallyInvariant d
      have hρ_inst : ∀ m : ℕ, IsProbabilityMeasure (ρ m) := hρ_prob
      let F : ℕ → S → ℝ := fun m y ↦ ∫ t, u (T t y) ∂(ρ m)
      have hF_meas : ∀ m : ℕ, Measurable (F m) := by
        intro m
        have hjoint : Measurable fun p : S × E ↦ u (T p.2 p.1) :=
          hu_meas.comp hT.measurable_uncurry
        exact (hjoint.stronglyMeasurable.integral_prod_right' (ν := ρ m)).measurable
      have hF_bound : ∀ m : ℕ, ∀ y : S, ‖F m y‖ ≤ C := by
        intro m y
        have : IsProbabilityMeasure (ρ m) := hρ_inst m
        have hsec_meas : Measurable fun t : E ↦ u (T t y) :=
          hu_meas.comp (hT.measurable_uncurry.comp (measurable_const.prodMk measurable_id))
        have hsec_int : Integrable (fun t : E ↦ u (T t y)) (ρ m) :=
          Integrable.of_bound hsec_meas.aestronglyMeasurable C (.of_forall fun t ↦ hC_norm' (T t y))
        calc ‖F m y‖ ≤ ∫ t, ‖u (T t y)‖ ∂(ρ m) := norm_integral_le_integral_norm _
          _ ≤ ∫ _t : E, C ∂(ρ m) := integral_mono hsec_int.norm (integrable_const C)
              (fun t ↦ hC_norm' (T t y))
          _ = C := by
            rw [integral_const]
            simp [Measure.real]
      have hF_tendsto : Tendsto (fun m : ℕ ↦
          eLpNorm (fun y : S ↦ F m y - (Q[u | MeasurableSpace.jointInvariants T]) y) 1 Q)
          atTop (𝓝 0) := by
        have h := tendsto_eLpNorm_integral_sub_condExp_jointInvariants (P := Q) (Q := Q) (T := T)
          hT hTQ (X := id) (MeasurePreserving.id Q) (μ := ρ) hρ_inv (p := 1)
          (by simp) ENNReal.one_ne_top (memLp_one_iff_integrable.2 hu_int)
        simpa [F, E] using h
      have hF_small_ev : ∀ᶠ m : ℕ in atTop,
          eLpNorm (fun y : S ↦ F m y - (Q[u | MeasurableSpace.jointInvariants T]) y) 1 Q ≤ εE :=
        ENNReal.tendsto_nhds_zero.1 hF_tendsto εE (ENNReal.ofReal_pos.2 hε)
      obtain ⟨m, hm⟩ := hF_small_ev.exists
      let Fm : S → ℝ := F m
      let ub : S → ℝ := Q[u | MeasurableSpace.jointInvariants T]
      have hub_meas : Measurable ub :=
        ((stronglyMeasurable_condExp (m := MeasurableSpace.jointInvariants T) (μ := Q) (f := u)).mono
          (jointInvariants_le T)).measurable
      have hub_int : Integrable ub Q := integrable_condExp
      have hFm_int : Integrable Fm Q :=
        Integrable.of_bound (hF_meas m).aestronglyMeasurable C (.of_forall (hF_bound m))
      have hFmub_int : Integrable (Fm - ub) Q := hFm_int.sub hub_int
      let r : ℝ≥0∞ := ENNReal.ofReal l
      have hr_pos : 0 < r := ENNReal.ofReal_pos.2 hlpos
      let E1 : Set S := {x | r < ⨆ k, ‖∫ s, (g - u) (T s x) ∂ν (n0 + k)‖ₑ}
      let E2 : Set S := {x | r < ⨆ k, ‖∫ s, (Fm - ub) (T s x) ∂ν (n0 + k)‖ₑ}
      let E3 : Set S := {x | r < ‖ub x - bar x‖ₑ}
      have hE1_enorm : r * Q E1 ≤ κE * eLpNorm (g - u) 1 Q := by
        have hmax := mul_measure_lt_iSup_convexAverage_le (d := d) (Q := Q) (T := T) (B := B)
          hT hTQ hB hn0 (h := g - u) (hg.sub hu_meas) (hgint.sub hu_int) r
        rw [← eLpNorm_one_eq_lintegral_enorm (hgint.sub hu_int).1] at hmax
        simpa [E1, ν, κE] using hmax
      have hE2_enorm : r * Q E2 ≤ κE * eLpNorm (Fm - ub) 1 Q := by
        have hmax := mul_measure_lt_iSup_convexAverage_le (d := d) (Q := Q) (T := T) (B := B)
          hT hTQ hB hn0 (h := Fm - ub) ((hF_meas m).sub hub_meas) hFmub_int r
        rw [← eLpNorm_one_eq_lintegral_enorm hFmub_int.1] at hmax
        simpa [E2, ν, κE, Fm] using hmax
      have hE3_enorm : r * Q E3 ≤ eLpNorm (g - u) 1 Q := by
        have hmarkov := mul_meas_ge_le_lintegral (μ := Q)
          (f := fun x ↦ ‖ub x - bar x‖ₑ) ((hub_meas.sub hbar_meas).enorm) r
        have hsub : E3 ⊆ {x | r ≤ ‖ub x - bar x‖ₑ} := by
          intro x hx
          simp only [Set.mem_ofPred_eq] at hx ⊢
          exact le_of_lt hx
        have hle1 : r * Q E3 ≤ r * Q {x | r ≤ ‖ub x - bar x‖ₑ} :=
          mul_le_mul' le_rfl (measure_mono hsub)
        have hlin : ∫⁻ x, ‖ub x - bar x‖ₑ ∂Q = eLpNorm (fun x ↦ ub x - bar x) 1 Q := by
          simpa [bar] using (eLpNorm_one_eq_lintegral_enorm (μ := Q) (f := fun x ↦ ub x - bar x)
            ((hub_int.sub integrable_condExp).1)).symm
        have hle2 : r * Q E3 ≤ eLpNorm (fun x ↦ ub x - bar x) 1 Q := by
          rw [hlin] at hmarkov
          exact hle1.trans hmarkov
        have hcond_eq : (Q[u - g | MeasurableSpace.jointInvariants T]) =ᵐ[Q]
            fun x ↦ ub x - bar x := by
          filter_upwards [condExp_sub hu_int hgint (MeasurableSpace.jointInvariants T)] with x hx
          simpa [ub, bar] using hx
        have hle_cond : eLpNorm (fun x ↦ ub x - bar x) 1 Q ≤ eLpNorm (fun x ↦ g x - u x) 1 Q := by
          calc eLpNorm (fun x ↦ ub x - bar x) 1 Q
              = eLpNorm (Q[u - g | MeasurableSpace.jointInvariants T]) 1 Q :=
                (eLpNorm_congr_ae hcond_eq).symm
            _ ≤ eLpNorm (u - g) 1 Q :=
                eLpNorm_condExp_le_eLpNorm (m := MeasurableSpace.jointInvariants T) (μ := Q)
                  (u - g) le_rfl
            _ = eLpNorm (fun x ↦ g x - u x) 1 Q := eLpNorm_sub_comm u g 1 Q
        exact hle2.trans hle_cond
      have hφ_toReal : (eLpNorm (g - u) 1 Q).toReal ≤ ε := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ.le
        rw [ENNReal.toReal_ofReal hε.le] at h
        simpa [u] using h
      have hF_toReal : (eLpNorm (Fm - ub) 1 Q).toReal ≤ ε := by
        change (eLpNorm (fun y ↦ Fm y - ub y) 1 Q).toReal ≤ ε
        have hm' : eLpNorm (fun y ↦ Fm y - ub y) 1 Q ≤ εE := by simpa [Fm, ub] using hm
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm'
        rw [ENNReal.toReal_ofReal hε.le] at h
        simpa using h
      have hκE_ne_top : κE ≠ ∞ := by simp [κE]
      have hE1_ne_top : κE * eLpNorm (g - u) 1 Q ≠ ∞ :=
        ENNReal.mul_ne_top hκE_ne_top (memLp_one_iff_integrable.2 (hgint.sub hu_int)).eLpNorm_ne_top
      have hE2_ne_top : κE * eLpNorm (Fm - ub) 1 Q ≠ ∞ :=
        ENNReal.mul_ne_top hκE_ne_top (memLp_one_iff_integrable.2 hFmub_int).eLpNorm_ne_top
      have hQ1_le : Q.real E1 ≤ κR * ε / l := by
        have hreal := toReal_mul_measure_le_of_ofReal_mul_le (μ := Q) (A := E1) (r := l)
          (a := κE * eLpNorm (g - u) 1 Q) hE1_ne_top hlpos.le (by simpa [r] using hE1_enorm)
        have hreal' : l * Q.real E1 ≤ κR * ε := by
          calc l * Q.real E1 ≤ (κE * eLpNorm (g - u) 1 Q).toReal := hreal
            _ = κR * (eLpNorm (g - u) 1 Q).toReal := by
                rw [ENNReal.toReal_mul]
                simp [κR, κE]
            _ ≤ κR * ε := mul_le_mul_of_nonneg_left hφ_toReal hκ_pos.le
        rw [le_div_iff₀ hlpos]
        linarith
      have hQ2_le : Q.real E2 ≤ κR * ε / l := by
        have hreal := toReal_mul_measure_le_of_ofReal_mul_le (μ := Q) (A := E2) (r := l)
          (a := κE * eLpNorm (Fm - ub) 1 Q) hE2_ne_top hlpos.le (by simpa [r] using hE2_enorm)
        have hreal' : l * Q.real E2 ≤ κR * ε := by
          calc l * Q.real E2 ≤ (κE * eLpNorm (Fm - ub) 1 Q).toReal := hreal
            _ = κR * (eLpNorm (Fm - ub) 1 Q).toReal := by
                rw [ENNReal.toReal_mul]
                simp [κR, κE]
            _ ≤ κR * ε := mul_le_mul_of_nonneg_left hF_toReal hκ_pos.le
        rw [le_div_iff₀ hlpos]
        linarith
      have hQ3_le : Q.real E3 ≤ ε / l := by
        have hE3_ne_top : eLpNorm (g - u) 1 Q ≠ ∞ :=
          (memLp_one_iff_integrable.2 (hgint.sub hu_int)).eLpNorm_ne_top
        have hreal := toReal_mul_measure_le_of_ofReal_mul_le (μ := Q) (A := E3) (r := l)
          (a := eLpNorm (g - u) 1 Q) hE3_ne_top hlpos.le (by simpa [r] using hE3_enorm)
        have hreal' : l * Q.real E3 ≤ ε := by
          calc l * Q.real E3 ≤ (eLpNorm (g - u) 1 Q).toReal := hreal
            _ ≤ ε := hφ_toReal
        rw [le_div_iff₀ hlpos]
        linarith
      let G : Set S := {x | ∀ n : ℕ, IntegrableOn (fun s ↦ g (T s x)) (B n)}
      have hinc : Efin ∩ G ⊆ E1 ∪ E2 ∪ E3 := by
        intro x hx
        rw [Set.mem_inter_iff] at hx
        obtain ⟨hxE, hxint⟩ := hx
        by_contra hnot
        have hn1 : x ∉ E1 := fun h ↦ hnot (Or.inl (Or.inl h))
        have hn2 : x ∉ E2 := fun h ↦ hnot (Or.inl (Or.inr h))
        have hn3 : x ∉ E3 := fun h ↦ hnot (Or.inr h)
        have htail1 : (⨆ k, ‖∫ s, (g - u) (T s x) ∂ν (n0 + k)‖ₑ) ≤ r :=
          le_of_not_gt hn1
        have htail2 : (⨆ k, ‖∫ s, (Fm - ub) (T s x) ∂ν (n0 + k)‖ₑ) ≤ r :=
          le_of_not_gt hn2
        have hc_le : ‖ub x - bar x‖ₑ ≤ r := le_of_not_gt hn3
        have hdef_tendsto : Tendsto (fun n : ℕ ↦
            (∫ s, u (T s x) ∂ν n) - (∫ s, Fm (T s x) ∂ν n)) atTop (𝓝 0) := by
          have h := tendsto_convexAverage_sub_flowAverage_conv (d := d) (T := T) (B := B)
            hT hB hν_inv (ρ m) hu_meas hC_abs x
          simpa [F, Fm, ν, E] using h
        have hdef_enorm : Tendsto (fun n : ℕ ↦
            ‖(∫ s, u (T s x) ∂ν n) - (∫ s, Fm (T s x) ∂ν n)‖ₑ) atTop (𝓝 0) :=
          tendsto_zero_iff_enorm_tendsto_zero.1 hdef_tendsto
        have hdef_small : ∀ᶠ n : ℕ in atTop,
            ‖(∫ s, u (T s x) ∂ν n) - (∫ s, Fm (T s x) ∂ν n)‖ₑ ≤ r :=
          (ENNReal.tendsto_nhds_zero.1 hdef_enorm r hr_pos).mono fun n hn ↦ hn
        have hfun_g : ∀ x : S, Measurable fun s : E ↦ g (T s x) := fun x ↦
          hg.comp (hT.measurable_uncurry.comp (measurable_const.prodMk measurable_id))
        have hfun_u : Measurable fun s : E ↦ u (T s x) :=
          hu_meas.comp (hT.measurable_uncurry.comp (measurable_const.prodMk measurable_id))
        have hfun_Fm : Measurable fun s : E ↦ Fm (T s x) :=
          (hF_meas m).comp (hT.measurable_uncurry.comp (measurable_const.prodMk measurable_id))
        have hfun_gminus : Measurable fun s : E ↦ (g - u) (T s x) :=
          (hg.sub hu_meas).comp (hT.measurable_uncurry.comp (measurable_const.prodMk measurable_id))
        have hfun_Fminus : Measurable fun s : E ↦ (Fm - ub) (T s x) :=
          ((hF_meas m).sub hub_meas).comp (hT.measurable_uncurry.comp (measurable_const.prodMk measurable_id))
        have hinv_ub : ∀ s : E, ub (T s x) = ub x := fun s ↦
          congrFun (condExp_jointInvariants_comp_eq (T := T) (Q := Q) (g := u) s) x
        have ha_le : ∀ n : ℕ, n0 ≤ n →
            ‖(∫ s, g (T s x) ∂ν n) - bar x‖ₑ ≤
              ‖∫ s, (g - u) (T s x) ∂ν n‖ₑ +
                ‖(∫ s, u (T s x) ∂ν n) - (∫ s, Fm (T s x) ∂ν n)‖ₑ +
                  ‖∫ s, (Fm - ub) (T s x) ∂ν n‖ₑ + ‖ub x - bar x‖ₑ := by
          intro n hn
          have hνn_inst : IsProbabilityMeasure (ν n) := hν_prob n
          have hvolpos : 0 < volume (B n) := by
            exact hn0.trans_le (measure_mono (hB.monotone hn))
          have hνeq : ν n = (volume (B n))⁻¹ • volume.restrict (B n) := by
            change convexAverageMeasure B n = _
            simp [convexAverageMeasure, hvolpos.ne', ProbabilityTheory.cond]
          have hg_n : Integrable (fun s : E ↦ g (T s x)) (ν n) := by
            rw [hνeq]
            exact (hxint n).smul_measure (ENNReal.inv_ne_top.2 hvolpos.ne')
          have hu_n : Integrable (fun s : E ↦ u (T s x)) (ν n) :=
            Integrable.of_bound hfun_u.aestronglyMeasurable C (.of_forall fun s ↦ hC_norm' (T s x))
          have hF_n : Integrable (fun s : E ↦ Fm (T s x)) (ν n) :=
            Integrable.of_bound hfun_Fm.aestronglyMeasurable C (.of_forall fun s ↦ hF_bound m (T s x))
          have hub_n : Integrable (fun s : E ↦ ub (T s x)) (ν n) := by
            have hconst : (fun s : E ↦ ub (T s x)) = fun _ ↦ ub x := funext hinv_ub
            rw [hconst]
            exact integrable_const (ub x)
          have hlin_gu : (∫ s, g (T s x) ∂ν n) - (∫ s, u (T s x) ∂ν n) =
              ∫ s, (g - u) (T s x) ∂ν n := by
            rw [← integral_sub hg_n hu_n]
            rfl
          have hlin_F : (∫ s, Fm (T s x) ∂ν n) - ub x =
              ∫ s, (Fm - ub) (T s x) ∂ν n := by
            have hconst_int : ∫ s, ub (T s x) ∂ν n = ub x :=
              integral_convexAverage_condExp_comp_eq (T := T) (Q := Q) (B := B) (g := u) hB n x
            rw [← hconst_int, ← integral_sub hF_n hub_n]
            rfl
          have hdecomp : (∫ s, g (T s x) ∂ν n) - bar x =
              ((∫ s, (g - u) (T s x) ∂ν n) +
                  ((∫ s, u (T s x) ∂ν n) - (∫ s, Fm (T s x) ∂ν n))) +
                (∫ s, (Fm - ub) (T s x) ∂ν n) + (ub x - bar x) := by
            rw [← hlin_gu, ← hlin_F]
            ring
          rw [hdecomp]
          calc ‖((∫ s, (g - u) (T s x) ∂ν n) +
                    ((∫ s, u (T s x) ∂ν n) - (∫ s, Fm (T s x) ∂ν n))) +
                  (∫ s, (Fm - ub) (T s x) ∂ν n) + (ub x - bar x)‖ₑ
              ≤ ‖((∫ s, (g - u) (T s x) ∂ν n) +
                    ((∫ s, u (T s x) ∂ν n) - (∫ s, Fm (T s x) ∂ν n))) +
                  (∫ s, (Fm - ub) (T s x) ∂ν n)‖ₑ + ‖ub x - bar x‖ₑ := enorm_add_le _ _
            _ ≤ (‖((∫ s, (g - u) (T s x) ∂ν n) +
                    ((∫ s, u (T s x) ∂ν n) - (∫ s, Fm (T s x) ∂ν n)))‖ₑ +
                  ‖∫ s, (Fm - ub) (T s x) ∂ν n‖ₑ) + ‖ub x - bar x‖ₑ := by
                gcongr
                exact enorm_add_le _ _
            _ ≤ ((‖∫ s, (g - u) (T s x) ∂ν n‖ₑ +
                    ‖(∫ s, u (T s x) ∂ν n) - (∫ s, Fm (T s x) ∂ν n)‖ₑ) +
                  ‖∫ s, (Fm - ub) (T s x) ∂ν n‖ₑ) + ‖ub x - bar x‖ₑ := by
                gcongr
                exact enorm_add_le _ _
            _ = ‖∫ s, (g - u) (T s x) ∂ν n‖ₑ +
                  ‖(∫ s, u (T s x) ∂ν n) - (∫ s, Fm (T s x) ∂ν n)‖ₑ +
                    ‖∫ s, (Fm - ub) (T s x) ∂ν n‖ₑ + ‖ub x - bar x‖ₑ := by
                ac_rfl
        have hr4 : r + r + r + r = ENNReal.ofReal (4 * l) := by
          have h2 : ENNReal.ofReal l + ENNReal.ofReal l = ENNReal.ofReal (2 * l) := by
            rw [← ENNReal.ofReal_add hlpos.le hlpos.le]
            ring_nf
          have h4 : ENNReal.ofReal (2 * l) + ENNReal.ofReal (2 * l) = ENNReal.ofReal (4 * l) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
          have h2r : r + r = ENNReal.ofReal (2 * l) := by simpa [r] using h2
          calc r + r + r + r = (r + r) + (r + r) := by ac_rfl
            _ = ENNReal.ofReal (2 * l) + ENNReal.ofReal (2 * l) := by rw [h2r]
            _ = ENNReal.ofReal (4 * l) := h4
        have hb_le : ∀ n : ℕ, n0 ≤ n → ‖∫ s, (g - u) (T s x) ∂ν n‖ₑ ≤ r := by
          intro n hn
          have h := le_iSup (fun k ↦ ‖∫ s, (g - u) (T s x) ∂ν (n0 + k)‖ₑ) (n - n0)
          have hn' : n0 + (n - n0) = n := Nat.add_sub_of_le hn
          simpa [hn'] using h.trans htail1
        have hh_le : ∀ n : ℕ, n0 ≤ n → ‖∫ s, (Fm - ub) (T s x) ∂ν n‖ₑ ≤ r := by
          intro n hn
          have h := le_iSup (fun k ↦ ‖∫ s, (Fm - ub) (T s x) ∂ν (n0 + k)‖ₑ) (n - n0)
          have hn' : n0 + (n - n0) = n := Nat.add_sub_of_le hn
          simpa [hn'] using h.trans htail2
        have hev : ∀ᶠ n : ℕ in atTop,
            ‖(∫ s, g (T s x) ∂ν n) - bar x‖ₑ ≤ ENNReal.ofReal (4 * l) := by
          filter_upwards [eventually_ge_atTop n0, hdef_small] with n hn0n hdn
          have hstep := ha_le n hn0n
          calc ‖(∫ s, g (T s x) ∂ν n) - bar x‖ₑ
              ≤ ‖∫ s, (g - u) (T s x) ∂ν n‖ₑ +
                    ‖(∫ s, u (T s x) ∂ν n) - (∫ s, Fm (T s x) ∂ν n)‖ₑ +
                      ‖∫ s, (Fm - ub) (T s x) ∂ν n‖ₑ + ‖ub x - bar x‖ₑ := hstep
            _ ≤ r + r + r + r := by
                exact add_le_add (add_le_add (add_le_add (hb_le n hn0n) hdn)
                  (hh_le n hn0n)) hc_le
            _ = ENNReal.ofReal (4 * l) := hr4
        have hlim_le : limsup (fun n : ℕ ↦
            ‖(∫ s, g (T s x) ∂ν n) - bar x‖ₑ) atTop ≤ ENNReal.ofReal (4 * l) :=
          limsup_le_of_le (by isBoundedDefault) hev
        have h45 : ENNReal.ofReal (4 * l) < ENNReal.ofReal (5 * l) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
        exact (lt_irrefl _) ((hxE.trans_le hlim_le).trans_le h45.le)
      have hG_null : Q {x | ¬ x ∈ G} = 0 := ae_iff.1 hint_good
      have hG_real_zero : Q.real {x | ¬ x ∈ G} = 0 := by
        simp [Measure.real, hG_null]
      have hEfin_sub : Efin ⊆ (E1 ∪ E2 ∪ E3) ∪ {x | ¬ x ∈ G} := by
        intro x hx
        by_cases hgG : x ∈ G
        · exact Or.inl (hinc ⟨hx, hgG⟩)
        · exact Or.inr hgG
      have hmeasure_le : Q.real Efin ≤ Q.real E1 + Q.real E2 + Q.real E3 := by
        calc Q.real Efin ≤ Q.real ((E1 ∪ E2 ∪ E3) ∪ {x | ¬ x ∈ G}) :=
              measureReal_mono hEfin_sub
          _ ≤ Q.real (E1 ∪ E2 ∪ E3) + Q.real {x | ¬ x ∈ G} := measureReal_union_le _ _
          _ = Q.real (E1 ∪ E2 ∪ E3) := by rw [hG_real_zero, add_zero]
          _ ≤ Q.real (E1 ∪ E2) + Q.real E3 := measureReal_union_le _ _
          _ ≤ (Q.real E1 + Q.real E2) + Q.real E3 := by
              gcongr
              exact measureReal_union_le E1 E2
          _ = Q.real E1 + Q.real E2 + Q.real E3 := by rw [add_assoc]
      calc Q.real Efin ≤ Q.real E1 + Q.real E2 + Q.real E3 := hmeasure_le
        _ ≤ κR * ε / l + κR * ε / l + ε / l := by
            exact add_le_add (add_le_add hQ1_le hQ2_le) hQ3_le
        _ = ((2 * κR + 1) * ε) / l := by
            field_simp [hlpos.ne']
            ring
    have hEfin_real_zero : Q.real Efin = 0 := by
      have hinv : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have htend : Tendsto (fun j : ℕ ↦ ((2 * κR + 1) * ((1 : ℝ) / ((j : ℝ) + 1))) / l)
          atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := (2 * κR + 1) / l)).mul hinv
        rw [mul_zero] at h
        refine h.congr fun j ↦ ?_
        field_simp [hlpos.ne']
      have hle0 : Q.real Efin ≤ 0 :=
        ge_of_tendsto' htend fun j ↦ hε_bound (1 / ((j : ℝ) + 1))
          (one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
      exact le_antisymm hle0 measureReal_nonneg
    have hEfin_zero : Q Efin = 0 :=
      (measureReal_eq_zero_iff (by finiteness)).1 hEfin_real_zero
    have hnot : ∀ᵐ x ∂Q, ¬ ENNReal.ofReal (5 * l) <
        limsup (fun n : ℕ ↦ ‖∫ s, g (T s x) ∂ν n - bar x‖ₑ) atTop := by
      apply ae_iff.2
      simpa [Efin] using hEfin_zero
    exact hnot.mono fun x hx ↦ le_of_not_gt hx
  have hL_zero : ∀ᵐ x ∂Q, limsup (fun n : ℕ ↦
      ‖∫ s, g (T s x) ∂ν n - bar x‖ₑ) atTop = 0 := by
    have hseq : ∀ᵐ x ∂Q, ∀ j : ℕ,
        limsup (fun n : ℕ ↦ ‖∫ s, g (T s x) ∂ν n - bar x‖ₑ) atTop ≤
          ENNReal.ofReal (5 * (1 / ((j : ℝ) + 1))) :=
      ae_all_iff.2 fun j ↦ hL_threshold _ (one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    have hinv : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (5 * (1 / ((j : ℝ) + 1))))
        atTop (𝓝 0) := by
      have hzero : Tendsto (fun j : ℕ ↦ 5 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := (5 : ℝ))).mul
          (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        rw [mul_zero] at h
        simpa [one_div] using h
      simpa [one_div] using ENNReal.tendsto_ofReal hzero
    filter_upwards [hseq] with x hx
    exact le_antisymm (ge_of_tendsto' hinv hx) zero_le
  filter_upwards [hL_zero, hint_good] with x hLx hxint
  have ha_enorm : Tendsto (fun n : ℕ ↦ ‖(∫ s, g (T s x) ∂ν n) - bar x‖ₑ)
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hlim_lt : limsup (fun n : ℕ ↦ ‖(∫ s, g (T s x) ∂ν n) - bar x‖ₑ) atTop < ε := by
      simpa [hLx] using hε
    exact (eventually_lt_of_limsup_lt hlim_lt).mono fun _ h ↦ h.le
  have ha_real : Tendsto (fun n : ℕ ↦ (∫ s, g (T s x) ∂ν n) - bar x) atTop (𝓝 0) :=
    tendsto_zero_iff_enorm_tendsto_zero.2 ha_enorm
  have hconv := ha_real.add_const (bar x)
  simpa [bar] using hconv

end OrbitAverages

section Pullback

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S]
  {ξ : Ω → S} {d : ℕ} {T : EuclideanSpace ℝ (Fin d) → S → S} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 25.14 (Wiener), almost sure convergence for an integrable real
function `f`, of any sign. Almost surely, the orbit integral over every set `B n` exists, and the
normalized integrals converge to the conditional expectation given the pulled-back jointly invariant
σ-field. -/
theorem ae_integrableOn_and_tendsto_inv_volume_mul_setIntegral_condExp_jointInvariants
    (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ)) (hB : IsConvexAveragingSequence B)
    {f : S → ℝ} (hf : Integrable f (P.map ξ)) :
    ∀ᵐ ω ∂P, (∀ n, IntegrableOn (fun s ↦ f (T s (ξ ω))) (B n)) ∧
      Tendsto (fun n ↦ (volume.real (B n))⁻¹ * ∫ s in B n, f (T s (ξ ω))) atTop
        (𝓝 (P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω)) := by
  have hQprob : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  let g : S → ℝ := hf.1.mk f
  have hg_meas : Measurable g := hf.1.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[P.map ξ] g := hf.1.ae_eq_mk
  have hgint : Integrable g (P.map ξ) := hf.congr hfg
  have hS := ae_tendsto_convexAverage_condExp_jointInvariants (d := d) (Q := P.map ξ) (T := T) (B := B)
    hT hTξ hB hg_meas hgint
  have hint_g := ae_forall_integrableOn_convexAverage (d := d) (Q := P.map ξ) (T := T) (B := B)
    hT hTξ hB hg_meas hgint
  have hflow := flow_ae_eq_of_ae_eq (d := d) (Q := P.map ξ) (T := T) hT hTξ hfg
  have hS_ω := ae_of_ae_map hξ.aemeasurable hS
  have hint_ω := ae_of_ae_map hξ.aemeasurable hint_g
  have hflow_ω := ae_of_ae_map hξ.aemeasurable hflow
  have hcond_comp := condExp_comp_measurePreserving (jointInvariants_le T) (hξ.measurePreserving P) hgint
  have hfg_ω := ae_of_ae_map hξ.aemeasurable hfg
  have hcond_fg : P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] =ᵐ[P]
      P[fun ω ↦ g (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] :=
    condExp_congr_ae hfg_ω
  filter_upwards [hS_ω, hint_ω, hflow_ω, hcond_comp, hcond_fg] with ω hω hωint hflowω hcomp hcompfg
  have hint_f : ∀ n : ℕ, IntegrableOn (fun s ↦ f (T s (ξ ω))) (B n) := by
    intro n
    have hfg_restrict : (fun s ↦ g (T s (ξ ω))) =ᵐ[volume.restrict (B n)]
        fun s ↦ f (T s (ξ ω)) := by
      filter_upwards [ae_restrict_of_ae hflowω] with s hs
      exact hs.symm
    exact (hωint n).congr_fun_ae hfg_restrict
  have hint_eq : ∀ n : ℕ, (∫ s in B n, f (T s (ξ ω))) =
      ∫ s in B n, g (T s (ξ ω)) := by
    intro n
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hflowω] with s hs
    exact hs
  have hset_g : Tendsto (fun n : ℕ ↦
      (volume.real (B n))⁻¹ * ∫ s in B n, g (T s (ξ ω))) atTop
      (𝓝 ((P.map ξ)[g | MeasurableSpace.jointInvariants T] (ξ ω))) := by
    refine hω.congr' ?_
    filter_upwards [integral_convexAverageMeasure_eventually hB
      (fun s : EuclideanSpace ℝ (Fin d) ↦ g (T s (ξ ω)))] with n hn
    exact hn
  have hset_f : Tendsto (fun n : ℕ ↦
      (volume.real (B n))⁻¹ * ∫ s in B n, f (T s (ξ ω))) atTop
      (𝓝 ((P.map ξ)[g | MeasurableSpace.jointInvariants T] (ξ ω))) := by
    refine hset_g.congr' (Eventually.of_forall fun n ↦ ?_)
    exact congrArg (fun x ↦ (volume.real (B n))⁻¹ * x) (hint_eq n).symm
  have hcomp_apply : ((P.map ξ)[g | MeasurableSpace.jointInvariants T]) (ξ ω) =
      P[fun ω ↦ g (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω := by
    change ((P.map ξ)[g | MeasurableSpace.jointInvariants T]) (ξ ω) =
      P[g ∘ ξ | (MeasurableSpace.jointInvariants T).comap ξ] ω
    exact hcomp.symm
  have hlim_eq : ((P.map ξ)[g | MeasurableSpace.jointInvariants T]) (ξ ω) =
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω := by
    rw [hcomp_apply]
    exact hcompfg.symm
  refine ⟨hint_f, ?_⟩
  simpa [hlim_eq] using hset_f

end Pullback

end Kallenberg.Internal.ErgodicTheory
