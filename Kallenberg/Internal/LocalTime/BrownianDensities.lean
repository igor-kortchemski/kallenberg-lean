/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.Internal.Brownian.BrownianMotion
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.Discounted.PointCompensator
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Auxiliary results: Densities and potentials of Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.BrownianFamilies`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- `brownianDensity d t` is jointly measurable in `(t, x)`. -/
theorem measurable_brownianDensity (d : ℕ) :
    Measurable (Function.uncurry (brownianDensity d)) := by
  unfold Function.uncurry brownianDensity
  have hrpow : Measurable fun x : ℝ => x ^ (-(d : ℝ) / 2) := by
    refine measurable_of_continuousOn_compl_singleton 0 ?_
    intro x hx
    exact (Real.continuousAt_rpow_const x _ (Or.inl hx)).continuousWithinAt
  have h1 : Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      (2 * Real.pi * (p.1 : ℝ)) ^ (-(d : ℝ) / 2) :=
    hrpow.comp (by fun_prop)
  have h2 : Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      Real.exp (-‖p.2‖ ^ 2 / (2 * (p.1 : ℝ))) := by fun_prop
  exact ENNReal.measurable_ofReal.comp (h1.mul h2)

/-- `brownianDensity d t` is measurable in the space variable. -/
theorem measurable_brownianDensity_right (d : ℕ) (t : ℝ≥0) :
    Measurable (brownianDensity d t) :=
  (measurable_brownianDensity d).comp (measurable_const.prodMk measurable_id)

/-- `brownianDensity d t x` is measurable in the time variable. -/
theorem measurable_brownianDensity_left (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun t : ℝ≥0 => brownianDensity d t x) :=
  (measurable_brownianDensity d).comp (measurable_id.prodMk measurable_const)

/-- `brownianDensity d t` is symmetric in the space variable. -/
theorem brownianDensity_neg (d : ℕ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    brownianDensity d t (-x) = brownianDensity d t x := by
  simp [brownianDensity]

/-- `brownianDensity d t (x - y) = brownianDensity d t (y - x)`. -/
theorem brownianDensity_sub_comm (d : ℕ) (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    brownianDensity d t (x - y) = brownianDensity d t (y - x) := by
  rw [← neg_sub y x, brownianDensity_neg]

private lemma lintegral_pi_prod_eq_prod {n : ℕ} {f : Fin n → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, (∏ i, f i (x i)) ∂(volume : Measure (Fin n → ℝ)) =
      ∏ i, ∫⁻ y, f i y ∂(volume : Measure ℝ) := by
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [lintegral_const, one_mul]
      change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) Set.univ = 1
      rw [Measure.pi_univ]
      simp
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ)))
          ((volume : Measure ℝ).prod (Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
      calc
        ∫⁻ x : Fin (n + 1) → ℝ, (∏ i, f i (x i)) ∂(volume : Measure (Fin (n + 1) → ℝ))
            = ∫⁻ x : Fin (n + 1) → ℝ, (∏ i, f i (x i))
                ∂(Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ))) := rfl
        _ = ∫⁻ p : ℝ × (Fin n → ℝ),
              (fun x : Fin (n + 1) → ℝ => ∏ i, f i (x i)) (e.symm p)
                ∂((volume : Measure ℝ).prod (Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))) := by
            rw [← (MeasurePreserving.symm e hmp).lintegral_comp_emb e.symm.measurableEmbedding]
        _ = ∫⁻ p : ℝ × (Fin n → ℝ), f 0 p.1 * (∏ i : Fin n, f i.succ (p.2 i))
                ∂((volume : Measure ℝ).prod (Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))) := by
            congr 1
            ext p
            change (∏ i, f i (e.symm p i)) = f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)
            rw [Fin.prod_univ_succ]
            congr 1
        _ = (∫⁻ x, f 0 x ∂volume) * (∏ i : Fin n, ∫⁻ y, f i.succ y ∂volume) := by
            rw [lintegral_prod_mul (μ := (volume : Measure ℝ))
              (ν := (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))))
              (f := fun x => f 0 x) (g := fun y => ∏ i : Fin n, f i.succ (y i))
              (hf 0).aemeasurable
              (Finset.measurable_prod Finset.univ
                (fun i _ => (hf i.succ).comp (measurable_pi_apply i))).aemeasurable]
            congr 1
            exact ih (fun i => hf i.succ)
        _ = ∏ i : Fin (n + 1), ∫⁻ y, f i y ∂volume := by
            rw [Fin.prod_univ_succ]

private lemma lintegral_pi_box_prod {n : ℕ} {f : Fin n → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (s : Fin n → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    ∫⁻ x in Set.univ.pi s, (∏ i, f i (x i)) ∂(volume : Measure (Fin n → ℝ)) =
      ∏ i, ∫⁻ y in s i, f i y ∂volume := by
  have hind : (Set.univ.pi s).indicator (fun x : Fin n → ℝ => ∏ i, f i (x i)) =
      fun x : Fin n → ℝ => ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Set.indicator_of_mem (hx i (Set.mem_univ i)) (f i)).symm
    · rw [Set.indicator_of_notMem hx]
      have h : ∃ i, x i ∉ s i := by
        by_contra h
        apply hx
        intro i _
        by_contra hi
        exact h ⟨i, hi⟩
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (f i))).symm
  calc
    ∫⁻ x in Set.univ.pi s, (∏ i, f i (x i)) ∂(volume : Measure (Fin n → ℝ))
        = ∫⁻ x, (Set.univ.pi s).indicator (fun x : Fin n → ℝ => ∏ i, f i (x i)) x ∂volume := by
          rw [← lintegral_indicator (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
    _ = ∫⁻ x : Fin n → ℝ, ∏ i, (s i).indicator (f i) (x i) ∂(volume : Measure (Fin n → ℝ)) := by
          rw [hind]
    _ = ∏ i, ∫⁻ y, (s i).indicator (f i) y ∂(volume : Measure ℝ) :=
          lintegral_pi_prod_eq_prod
            (f := fun i => (s i).indicator (f i)) (fun i => (hf i).indicator (hs i))
    _ = ∏ i, ∫⁻ y in s i, f i y ∂volume := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [lintegral_indicator (hs i)]

private lemma pi_gaussianReal_eq_withDensity {d : ℕ} {t : ℝ≥0} (ht : t ≠ 0) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 t) =
      (volume : Measure (Fin d → ℝ)).withDensity (fun x => ∏ i, gaussianPDF 0 t (x i)) := by
  have hpi : Measure.pi (fun _ : Fin d => gaussianReal 0 t) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ).withDensity (gaussianPDF 0 t)) := by
    simp_rw [gaussianReal_of_var_ne_zero 0 ht]
  rw [hpi]
  have : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 t)) := by
    rw [← gaussianReal_of_var_ne_zero 0 ht]
    infer_instance
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply (fun x => ∏ i, gaussianPDF 0 t (x i))
    (MeasurableSet.pi Set.countable_univ fun i _ => hs i)]
  rw [lintegral_pi_box_prod (fun _ => measurable_gaussianPDF 0 t) s hs]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i)]

private lemma prod_gaussianPDF_eq_brownianDensity {d : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (x : Fin d → ℝ) :
    (∏ i, gaussianPDF 0 t (x i)) =
      brownianDensity d t (WithLp.toLp 2 x) := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hpos : 0 < 2 * Real.pi * (t : ℝ) := by positivity
  rw [brownianDensity]
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 t (x i))]
  congr 1
  simp only [gaussianPDFReal_def, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hbase : ((√(2 * Real.pi * (t : ℝ)))⁻¹) ^ d =
      (2 * Real.pi * (t : ℝ)) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_div_two_eq_sqrt (-1) hpos.le,
      ← Real.rpow_mul_natCast hpos.le]
    congr 1
    ring
  rw [hbase]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, ← Finset.sum_div]

private lemma map_withDensity_measurableEquiv
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (hmp : MeasurePreserving e μ ν)
    {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ e)).map e = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply e.measurable hs,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  exact hmp.setLIntegral_comp_preimage hs hg

/-- Check of `brownianDensity`: it is the density of the law of `B_t`, for `t > 0`. -/
theorem map_eq_withDensity_brownianDensity_of_isBrownianVec {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) {t : ℝ≥0} (ht : 0 < t) :
    P.map (B t) = volume.withDensity (brownianDensity d t) := by
  have hlaw := Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hB t
  rw [hlaw.map_eq]
  have htoLp := Kallenberg.Internal.Brownian.hasLaw_toLp_pi_gaussianReal (d := d) t
  rw [← htoLp.map_eq]
  rw [pi_gaussianReal_eq_withDensity (d := d) (ne_of_gt ht)]
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e (volume : Measure (Fin d → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    PiLp.volume_preserving_toLp (Fin d)
  rw [← MeasurableEquiv.coe_toLp]
  have hfun : (fun x : Fin d → ℝ => ∏ i, gaussianPDF 0 t (x i)) =
      brownianDensity d t ∘ e := by
    funext x
    exact prod_gaussianPDF_eq_brownianDensity ht x
  rw [hfun]
  rw [map_withDensity_measurableEquiv e hmp (measurable_brownianDensity_right d t)]

/-- `brownianPotentialDensity d α` is measurable. -/
theorem measurable_brownianPotentialDensity (d : ℕ) (α : ℝ≥0) :
    Measurable (brownianPotentialDensity d α) := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hbd : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
      brownianDensity d p.2 p.1 :=
    (measurable_brownianDensity d).comp (measurable_snd.prodMk measurable_fst)
  have hexp : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
      ENNReal.ofReal (Real.exp (-(α * p.2))) := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
    have h : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 => -((α : ℝ) * (p.2 : ℝ)) := by
      fun_prop
    exact h.measurable
  have hG : Measurable (Function.uncurry fun (z : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) =>
      ENNReal.ofReal (Real.exp (-(α * t))) * brownianDensity d t z) := by
    change Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
      ENNReal.ofReal (Real.exp (-(α * p.2))) * brownianDensity d p.2 p.1
    exact hexp.mul hbd
  exact hG.lintegral_prod_right

/-- `brownianPotentialDensity d α` is symmetric in the space variable. -/
theorem brownianPotentialDensity_neg (d : ℕ) (α : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    brownianPotentialDensity d α (-x) = brownianPotentialDensity d α x := by
  unfold brownianPotentialDensity
  refine lintegral_congr fun t => ?_
  rw [brownianDensity_neg]

/-- `brownianPotentialDensity d α (x - y) = brownianPotentialDensity d α (y - x)`. -/
theorem brownianPotentialDensity_sub_comm (d : ℕ) (α : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    brownianPotentialDensity d α (x - y) = brownianPotentialDensity d α (y - x) := by
  rw [← neg_sub y x, brownianPotentialDensity_neg]

private lemma lintegral_brownianDensity_sub_mul_eq {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P)
    {t : ℝ≥0} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, brownianDensity d t (x - y) * f y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ ω, f (x + B t ω) ∂P := by
  have hmap := map_eq_withDensity_brownianDensity_of_isBrownianVec hB ht
  have hlaw := Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hB t
  calc
    ∫⁻ y, brownianDensity d t (x - y) * f y ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))
        = ∫⁻ y, brownianDensity d t (y - x) * f y ∂volume := by
          refine lintegral_congr fun y => ?_
          rw [brownianDensity_sub_comm d t y x]
    _ = ∫⁻ z, brownianDensity d t ((x + z) - x) * f (x + z) ∂volume :=
          (lintegral_add_left_eq_self (fun y : EuclideanSpace ℝ (Fin d) =>
            brownianDensity d t (y - x) * f y) x).symm
    _ = ∫⁻ z, brownianDensity d t z * f (x + z) ∂volume := by
          refine lintegral_congr fun z => ?_
          simp
    _ = ∫⁻ z, f (x + z) ∂(volume.withDensity (brownianDensity d t)) :=
          (lintegral_withDensity_eq_lintegral_mul (μ := volume)
            (f := brownianDensity d t) (g := fun z => f (x + z))
            (measurable_brownianDensity_right d t)
            (hf.comp (measurable_const_add x))).symm
    _ = ∫⁻ z, f (x + z) ∂(P.map (B t)) := by rw [hmap]
    _ = ∫⁻ ω, f (x + B t ω) ∂P :=
          lintegral_map' (f := fun z => f (x + z)) (g := B t)
            (hf.comp (measurable_const_add x)).aemeasurable hlaw.aemeasurable

/-- Check of `brownianPotential`: for a measure with density `f`, it is
`U^α f(x) = ∫_0^∞ e^{-α t} E f(x + B_t) dt`, in `[0, ∞]`. -/
theorem brownianPotential_withDensity_of_isBrownianVec {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) (α : ℝ≥0) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) (x : EuclideanSpace ℝ (Fin d)) :
    brownianPotential α (volume.withDensity f) x =
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ ω, f (x + B t ω) ∂P ∂lebesgueNNReal := by
  have hsf : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hpot_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) =>
      brownianPotentialDensity d α (x - y) :=
    (measurable_brownianPotentialDensity d α).comp (measurable_const.sub measurable_id)
  have h1 : brownianPotential α (volume.withDensity f) x =
      ∫⁻ y, f y * brownianPotentialDensity d α (x - y) ∂volume := by
    unfold brownianPotential
    rw [lintegral_withDensity_eq_lintegral_mul volume hf hpot_meas]
    exact lintegral_congr fun y => rfl
  rw [h1]
  have h2 : (∫⁻ y, f y * brownianPotentialDensity d α (x - y) ∂volume) =
      ∫⁻ y, brownianPotentialDensity d α (x - y) * f y ∂volume :=
    lintegral_congr fun y => mul_comm _ _
  rw [h2]
  have hexp_meas : Measurable fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-(α * t))) := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
    have h : Continuous fun t : ℝ≥0 => -((α : ℝ) * (t : ℝ)) := by fun_prop
    exact h.measurable
  have h3 : ∫⁻ y, brownianPotentialDensity d α (x - y) * f y ∂volume =
      ∫⁻ y, ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) * brownianDensity d t (x - y) * f y
        ∂lebesgueNNReal ∂volume := by
    refine lintegral_congr fun y => ?_
    unfold brownianPotentialDensity
    have hA : Measurable fun t : ℝ≥0 =>
        ENNReal.ofReal (Real.exp (-(α * t))) * brownianDensity d t (x - y) := by
      exact hexp_meas.mul (measurable_brownianDensity_left d (x - y))
    rw [← lintegral_mul_const (f y) hA]
  rw [h3]
  have h4 : ∫⁻ y, ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) * brownianDensity d t (x - y) * f y
        ∂lebesgueNNReal ∂volume =
      ∫⁻ t, ∫⁻ y, ENNReal.ofReal (Real.exp (-(α * t))) * brownianDensity d t (x - y) * f y
        ∂volume ∂lebesgueNNReal := by
    refine lintegral_lintegral_swap ?_
    have hbd : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
        brownianDensity d p.2 (x - p.1) :=
      (measurable_brownianDensity d).comp
        (measurable_snd.prodMk (measurable_const.sub measurable_fst))
    have hexp : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
        ENNReal.ofReal (Real.exp (-(α * p.2))) := by
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
      have h : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 => -((α : ℝ) * (p.2 : ℝ)) := by
        fun_prop
      exact h.measurable
    have hG : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
        ENNReal.ofReal (Real.exp (-(α * p.2))) * brownianDensity d p.2 (x - p.1) * f p.1 :=
      (hexp.mul hbd).mul (hf.comp measurable_fst)
    exact hG.aemeasurable
  rw [h4]
  have hmeas_inner (t : ℝ≥0) : Measurable fun y : EuclideanSpace ℝ (Fin d) =>
      brownianDensity d t (x - y) * f y :=
    ((measurable_brownianDensity_right d t).comp (measurable_const.sub measurable_id)).mul hf
  have h5 : ∫⁻ t, ∫⁻ y, ENNReal.ofReal (Real.exp (-(α * t))) * brownianDensity d t (x - y) * f y
        ∂volume ∂lebesgueNNReal =
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) *
        ∫⁻ y, brownianDensity d t (x - y) * f y ∂volume ∂lebesgueNNReal := by
    refine lintegral_congr fun t => ?_
    rw [← lintegral_const_mul (ENNReal.ofReal (Real.exp (-(α * t)))) (hmeas_inner t)]
    refine lintegral_congr fun y => ?_
    rw [mul_assoc]
  rw [h5]
  have hae : ∀ᵐ t ∂lebesgueNNReal, 0 < t := by
    rw [ae_iff]
    have hset : {t : ℝ≥0 | ¬ 0 < t} = {0} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, not_lt]
      constructor
      · intro h; exact le_antisymm h zero_le
      · rintro rfl; exact le_refl 0
    rw [hset, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]
  refine lintegral_congr_ae (hae.mono fun t ht => ?_)
  dsimp only
  rw [lintegral_brownianDensity_sub_mul_eq hB ht hf x]

/-- `brownianPotential α μ` is measurable when `μ` is s-finite. -/
theorem measurable_brownianPotential {d : ℕ} (α : ℝ≥0)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] :
    Measurable (brownianPotential α μ) := by
  have hG : Measurable (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin d)) =>
      brownianPotentialDensity d α (x - y)) := by
    change Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      brownianPotentialDensity d α (p.1 - p.2)
    exact (measurable_brownianPotentialDensity d α).comp (measurable_fst.sub measurable_snd)
  exact hG.lintegral_prod_right

/-- Tonelli symmetry of the Brownian potential: for a measure `μ` and a measurable `f`,
`∫ f(x) U^α μ(x) dx = ∫ U^α (f dx)(y) μ(dy)`. -/
theorem lintegral_mul_brownianPotential_eq_lintegral_brownianPotential_withDensity
    {d : ℕ} (α : ℝ≥0) (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x * brownianPotential α μ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ y, brownianPotential α (volume.withDensity f) y ∂μ := by
  have hG : Measurable (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin d)) =>
      brownianPotentialDensity d α (x - y)) := by
    change Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      brownianPotentialDensity d α (p.1 - p.2)
    exact (measurable_brownianPotentialDensity d α).comp (measurable_fst.sub measurable_snd)
  have hL : ∫⁻ x, f x * brownianPotential α μ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ x, ∫⁻ y, f x * brownianPotentialDensity d α (x - y) ∂μ ∂volume := by
    refine lintegral_congr fun x => ?_
    have hmeas_u : Measurable fun y : EuclideanSpace ℝ (Fin d) =>
        brownianPotentialDensity d α (x - y) :=
      (measurable_brownianPotentialDensity d α).comp (measurable_const.sub measurable_id)
    rw [brownianPotential, ← lintegral_const_mul (f x) hmeas_u]
  rw [hL]
  have h1 : ∫⁻ x, ∫⁻ y, f x * brownianPotentialDensity d α (x - y) ∂μ ∂volume =
      ∫⁻ y, ∫⁻ x, f x * brownianPotentialDensity d α (x - y) ∂volume ∂μ := by
    refine lintegral_lintegral_swap ?_
    exact ((hf.comp measurable_fst).mul hG).aemeasurable
  rw [h1]
  symm
  refine lintegral_congr fun y => ?_
  rw [brownianPotential]
  have hmeas_u : Measurable fun x : EuclideanSpace ℝ (Fin d) =>
      brownianPotentialDensity d α (y - x) :=
    (measurable_brownianPotentialDensity d α).comp (measurable_const.sub measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul volume hf hmeas_u]
  refine lintegral_congr fun x => ?_
  change f x * brownianPotentialDensity d α (y - x) =
    f x * brownianPotentialDensity d α (x - y)
  rw [brownianPotentialDensity_sub_comm d α y x]

private lemma measurable_exp_factor_brownianDensity (α : ℝ≥0) :
    Measurable fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-(α * t))) := by
  refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
  have h : Continuous fun t : ℝ≥0 => -((α : ℝ) * (t : ℝ)) := by fun_prop
  exact h.measurable

/-- `brownianPotentialDensity d α` decreases as `α` increases. -/
theorem brownianPotentialDensity_le_of_le {d : ℕ} {α β : ℝ≥0} (hαβ : α ≤ β)
    (z : EuclideanSpace ℝ (Fin d)) :
    brownianPotentialDensity d β z ≤ brownianPotentialDensity d α z := by
  unfold brownianPotentialDensity
  refine lintegral_mono fun t => ?_
  gcongr

/-- `brownianPotential α μ x` decreases as `α` increases. -/
theorem brownianPotential_le_of_le {d : ℕ} {α β : ℝ≥0} (hαβ : α ≤ β)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    brownianPotential β μ x ≤ brownianPotential α μ x := by
  unfold brownianPotential
  refine lintegral_mono fun y => ?_
  exact brownianPotentialDensity_le_of_le hαβ (x - y)

/-- Monotone convergence of the Brownian potential in the density of the measure. -/
theorem brownianPotential_withDensity_iSup {d : ℕ} (α : ℝ≥0)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hg : ∀ n, Measurable (g n)) (hmono : Monotone g) (x : EuclideanSpace ℝ (Fin d)) :
    brownianPotential α (μ.withDensity (fun y => ⨆ n, g n y)) x =
      ⨆ n, brownianPotential α (μ.withDensity (g n)) x := by
  have hg_sup : Measurable fun y : EuclideanSpace ℝ (Fin d) => ⨆ n, g n y :=
    Measurable.iSup hg
  have hmeas_u : Measurable fun y : EuclideanSpace ℝ (Fin d) =>
      brownianPotentialDensity d α (x - y) :=
    (measurable_brownianPotentialDensity d α).comp (measurable_const.sub measurable_id)
  have hL : brownianPotential α (μ.withDensity (fun y => ⨆ n, g n y)) x =
      ∫⁻ y, (⨆ n, g n y) * brownianPotentialDensity d α (x - y) ∂μ := by
    rw [brownianPotential, lintegral_withDensity_eq_lintegral_mul μ hg_sup hmeas_u]
    exact lintegral_congr fun y => rfl
  rw [hL]
  have hsup : (fun y : EuclideanSpace ℝ (Fin d) =>
      (⨆ n, g n y) * brownianPotentialDensity d α (x - y)) =
      fun y => ⨆ n, g n y * brownianPotentialDensity d α (x - y) := by
    funext y
    exact ENNReal.iSup_mul _ _
  rw [hsup]
  have hmeas_prod : ∀ n, Measurable fun y : EuclideanSpace ℝ (Fin d) =>
      g n y * brownianPotentialDensity d α (x - y) := fun n => (hg n).mul hmeas_u
  rw [lintegral_iSup (f := fun n y => g n y * brownianPotentialDensity d α (x - y))
    hmeas_prod ?mono]
  · refine iSup_congr fun n => ?_
    rw [brownianPotential, lintegral_withDensity_eq_lintegral_mul μ (hg n) hmeas_u]
    exact lintegral_congr fun y => rfl
  · intro m n hmn y
    dsimp only
    gcongr
    exact hmono hmn y

private lemma brownianPotentialDensity_alpha_seq_iSup {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) :
    brownianPotentialDensity d 0 z =
      ⨆ n : ℕ, brownianPotentialDensity d ((1 : ℝ≥0) / ((n : ℝ≥0) + 1)) z := by
  let a : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have ha_tendsto : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmono_a : Antitone a := Kallenberg.Internal.Discounted.antitone_one_div_natCast_add_one
  have hlim (t : ℝ≥0) :
      Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(a n * t)))) atTop (𝓝 1) := by
    have h_at : Tendsto (fun n : ℕ => (a n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.mpr ha_tendsto
    have h_mul : Tendsto (fun n : ℕ => (a n : ℝ) * (t : ℝ)) atTop (𝓝 0) := by
      simpa using h_at.mul_const (t : ℝ)
    have h_neg : Tendsto (fun n : ℕ => -((a n : ℝ) * (t : ℝ))) atTop (𝓝 0) := by
      simpa using h_mul.neg
    have h_exp : Tendsto (fun n : ℕ => Real.exp (-((a n : ℝ) * (t : ℝ)))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h_neg
    have h_of : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-((a n : ℝ) * (t : ℝ))))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp h_exp
    exact h_of
  have hmono_c (t : ℝ≥0) : Monotone fun n : ℕ => ENNReal.ofReal (Real.exp (-(a n * t))) := by
    intro m n hmn
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have ht : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
    have h : (a n : ℝ) ≤ (a m : ℝ) := NNReal.coe_le_coe.2 (hmono_a hmn)
    nlinarith
  have hsup_c (t : ℝ≥0) :
      (⨆ n : ℕ, ENNReal.ofReal (Real.exp (-(a n * t)))) = 1 := by
    apply iSup_eq_of_tendsto (hmono_c t) (hlim t)
  have hmeas_c (n : ℕ) : Measurable fun t : ℝ≥0 =>
      ENNReal.ofReal (Real.exp (-(a n * t))) * brownianDensity d t z :=
    (measurable_exp_factor_brownianDensity (a n)).mul (measurable_brownianDensity_left d z)
  calc
    brownianPotentialDensity d 0 z
        = ∫⁻ t, brownianDensity d t z ∂lebesgueNNReal := by
            unfold brownianPotentialDensity
            simp
    _ = ∫⁻ t : ℝ≥0, (⨆ n, ENNReal.ofReal (Real.exp (-(a n * t))) * brownianDensity d t z)
          ∂lebesgueNNReal := by
            refine lintegral_congr fun t => ?_
            rw [← ENNReal.iSup_mul, hsup_c t, one_mul]
    _ = ⨆ n, ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a n * t))) * brownianDensity d t z
          ∂lebesgueNNReal := by
            refine lintegral_iSup (f := fun (n : ℕ) (t : ℝ≥0) =>
              ENNReal.ofReal (Real.exp (-(a n * t))) * brownianDensity d t z) hmeas_c ?_
            intro m n hmn t
            dsimp only
            gcongr
            exact hmono_a hmn
    _ = ⨆ n, brownianPotentialDensity d (a n) z := rfl

private lemma brownianPotential_zero_eq_iSup {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    brownianPotential 0 μ x =
      ⨆ n : ℕ, brownianPotential ((1 : ℝ≥0) / ((n : ℝ≥0) + 1)) μ x := by
  let a : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have hmono_a : Antitone a := Kallenberg.Internal.Discounted.antitone_one_div_natCast_add_one
  have hmeas (n : ℕ) : Measurable fun y : EuclideanSpace ℝ (Fin d) =>
      brownianPotentialDensity d (a n) (x - y) :=
    (measurable_brownianPotentialDensity d (a n)).comp (measurable_const.sub measurable_id)
  calc
    brownianPotential 0 μ x
        = ∫⁻ y, brownianPotentialDensity d 0 (x - y) ∂μ := rfl
    _ = ∫⁻ y, (⨆ n, brownianPotentialDensity d (a n) (x - y)) ∂μ := by
          refine lintegral_congr fun y => ?_
          rw [brownianPotentialDensity_alpha_seq_iSup]
    _ = ⨆ n, ∫⁻ y, brownianPotentialDensity d (a n) (x - y) ∂μ := by
          refine lintegral_iSup (f := fun n y => brownianPotentialDensity d (a n) (x - y)) hmeas ?_
          intro m n hmn y
          dsimp only
          exact brownianPotentialDensity_le_of_le (hmono_a hmn) (x - y)
    _ = ⨆ n, brownianPotential (a n) μ x := rfl

/-- The Brownian potential `U^α μ x` tends to `U^0 μ x` as `α > 0` tends to `0`. -/
theorem tendsto_brownianPotential_nhdsGT_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun α : ℝ≥0 => brownianPotential α μ x) (𝓝[>] 0) (𝓝 (brownianPotential 0 μ x)) := by
  rw [tendsto_order]
  constructor
  · intro a' ha'
    rw [brownianPotential_zero_eq_iSup μ x] at ha'
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp ha'
    let δ : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
    have hδ : 0 < δ := by positivity
    have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ≥0), α < δ := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds hδ] with α hα _
      exact hα
    refine hev.mono fun α hα => ?_
    exact lt_of_lt_of_le hn (brownianPotential_le_of_le (le_of_lt hα) μ x)
  · intro a' ha'
    refine Eventually.of_forall fun α => ?_
    exact lt_of_le_of_lt (brownianPotential_le_of_le zero_le μ x) ha'

end Kallenberg.Internal.LocalTime
