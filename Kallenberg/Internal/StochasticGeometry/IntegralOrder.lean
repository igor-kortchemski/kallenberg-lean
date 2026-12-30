/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus

/-! # Auxiliary results: Positivity by continuous approximation

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticGeometry.IntegralOrder

open Kallenberg.Internal.StochasticCalculus

attribute [local instance] isLocallyFiniteMeasure_pathVariationMeasure

private lemma continuous_finsetSum_pathIntegral {ι : Type*} (S : Finset ι)
    {A f : ι → ℝ≥0 → ℝ} (ha : ∀ i, Continuous (A i))
    (hv : ∀ i, LocallyBoundedVariationOn (A i) Set.univ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun s ↦ ∑ i ∈ S, pathIntegral (f i) (A i) s) := by
  exact continuous_finsetSum S fun i _ ↦
    continuous_pathIntegral (hv i) (ha i)
      fun t ↦ (hf i).integrableOn_Ioc

private lemma locallyBoundedVariationOn_finsetSum_pathIntegral {ι : Type*} (S : Finset ι)
    {A f : ι → ℝ≥0 → ℝ} (ha : ∀ i, Continuous (A i))
    (hv : ∀ i, LocallyBoundedVariationOn (A i) Set.univ) (hf : ∀ i, Continuous (f i)) :
    LocallyBoundedVariationOn (fun s ↦ ∑ i ∈ S, pathIntegral (f i) (A i) s) Set.univ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (locallyBoundedVariationOn_zero (α := ℝ≥0) (s := Set.univ))
  | @insert i S hi ih =>
    have h₁ := locallyBoundedVariationOn_pathIntegral (hv i) (ha i).isRightContinuous
      fun t ↦ (hf i).integrableOn_Ioc
    simpa only [Finset.sum_insert hi] using locallyBoundedVariationOn_add h₁ ih

private lemma abs_pathIntegral_sub_le {x v : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (hv : Continuous v)
    {ε : ℝ} {a b : ℝ≥0} (hab : a ≤ b)
    (hbound : ∀ s ∈ Set.Ioc a b, |v s| ≤ ε) :
    |pathIntegral v x b - pathIntegral v x a| ≤ ε * (pathVariation x b - pathVariation x a) := by
  obtain ⟨σ, hσmeas, hσsign, hσ⟩ := exists_sign_density hx hrc
  have hσnorm (s : ℝ≥0) : ‖σ s‖ ≤ (1 : ℝ) := by
    rcases hσsign s with hs | hs <;> simp [hs]
  have hint (t : ℝ≥0) : IntegrableOn (fun s ↦ v s * σ s) (Set.Ioc 0 t) (pathVariationMeasure x) :=
    (hv.integrableOn_Ioc).mul_bdd hσmeas.aestronglyMeasurable (.of_forall hσnorm)
  have habint : IntegrableOn (fun s ↦ v s * σ s) (Set.Ioc a b) (pathVariationMeasure x) :=
    (hint b).mono_set (Set.Ioc_subset_Ioc (zero_le) le_rfl)
  have hunion := setIntegral_union (Set.Ioc_disjoint_Ioc.2 (by simp [hab])) measurableSet_Ioc
    (hint a) habint
  rw [Set.Ioc_union_Ioc_eq_Ioc (zero_le) hab] at hunion
  have heq (t : ℝ≥0) := hσ v t (hv.integrableOn_Ioc)
  have hdiff : pathIntegral v x b - pathIntegral v x a =
      ∫ s in Set.Ioc a b, v s * σ s ∂pathVariationMeasure x := by
    rw [heq a, heq b, hunion]
    ring
  rw [hdiff, ← Real.norm_eq_abs]
  calc
    ‖∫ s in Set.Ioc a b, v s * σ s ∂pathVariationMeasure x‖ ≤
        ε * (pathVariationMeasure x).real (Set.Ioc a b) := by
      refine norm_setIntegral_le_of_norm_le_const ?_ fun s hs ↦ ?_
      · exact (measure_mono (Set.Ioc_subset_Ioc (zero_le) le_rfl)).trans_lt
          (pathVariationMeasure_Ioc_lt_top hx hrc b)
      · rw [norm_mul, Real.norm_eq_abs]
        rcases hσsign s with hσs | hσs <;> simpa [hσs] using hbound s hs
    _ = ε * (pathVariation x b - pathVariation x a) := by
      rw [measureReal_def, pathVariationMeasure,
        (Kallenberg.Internal.Compensator.pathMeasure_spec (monotone_pathVariation hx)
          (isRightContinuous_pathVariation hx hrc)).1,
        ENNReal.toReal_ofReal (sub_nonneg.2 (monotone_pathVariation hx hab))]

private lemma exists_open_perturbation {ι : Type*} [Fintype ι] (A f g : ι → ℝ≥0 → ℝ)
    (ha : ∀ i, Continuous (A i)) (hv : ∀ i, LocallyBoundedVariationOn (A i) Set.univ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hmono : Monotone (fun u ↦ ∑ i, pathIntegral (g i) (A i) u))
    {ε : ℝ} {q : ℝ≥0} (hq : ∀ i, |f i q - g i q| < ε) :
    ∃ U : Set ℝ≥0, IsOpen U ∧ q ∈ U ∧ ∀ {a b : ℝ≥0}, a ≤ b → Set.Icc a b ⊆ U →
      (∑ i, pathIntegral (f i) (A i) a) + ε * ∑ i, pathVariation (A i) a ≤
        (∑ i, pathIntegral (f i) (A i) b) + ε * ∑ i, pathVariation (A i) b := by
  let U : Set ℝ≥0 := ⋂ i, {u | |f i u - g i u| < ε}
  have hUopen : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_lt (((hf i).sub (hg i)).abs) continuous_const
  have hqU : q ∈ U := Set.mem_iInter.2 hq
  refine ⟨U, hUopen, hqU, fun {a b} hab hseg ↦ ?_⟩
  have hbound (i : ι) (s : ℝ≥0) (hs : s ∈ Set.Ioc a b) : |f i s - g i s| ≤ ε := by
    have hsU : s ∈ U := hseg ⟨hs.1.le, hs.2⟩
    exact (Set.mem_iInter.1 hsU i).le
  have hi (i : ι) :
      |(pathIntegral (f i) (A i) b - pathIntegral (f i) (A i) a) -
        (pathIntegral (g i) (A i) b - pathIntegral (g i) (A i) a)| ≤
          ε * (pathVariation (A i) b - pathVariation (A i) a) := by
    have h := abs_pathIntegral_sub_le (x := A i) (v := fun s ↦ f i s - g i s)
      (hv i) (ha i).isRightContinuous ((hf i).sub (hg i)) hab (hbound i)
    rw [pathIntegral_sub (hv i) (ha i).isRightContinuous
      ((hf i).integrableOn_Ioc)
      ((hg i).integrableOn_Ioc),
      pathIntegral_sub (hv i) (ha i).isRightContinuous
      ((hf i).integrableOn_Ioc)
      ((hg i).integrableOn_Ioc)] at h
    convert h using 1
    ring_nf
  have hi' (i : ι) :
      (pathIntegral (f i) (A i) a + ε * pathVariation (A i) a) +
        (pathIntegral (g i) (A i) b - pathIntegral (g i) (A i) a) ≤
          pathIntegral (f i) (A i) b + ε * pathVariation (A i) b := by
    have h := (abs_le.1 (hi i)).1
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hi' i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hg := hmono hab
  linarith

private lemma monotone_perturbation_of_approx {ι : Type*} [Fintype ι]
    (A f : ι → ℝ≥0 → ℝ) (ha : ∀ i, Continuous (A i))
    (hv : ∀ i, LocallyBoundedVariationOn (A i) Set.univ) (hf : ∀ i, Continuous (f i))
    {ε : ℝ}
    (h : ∀ q : ℝ≥0, ∃ g : ι → ℝ≥0 → ℝ, (∀ i, Continuous (g i)) ∧
      (∀ i, |f i q - g i q| < ε) ∧ Monotone (fun u ↦ ∑ i, pathIntegral (g i) (A i) u))
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∑ i, pathIntegral (f i) (A i) s) + ε * ∑ i, pathVariation (A i) s ≤
      (∑ i, pathIntegral (f i) (A i) t) + ε * ∑ i, pathVariation (A i) t := by
  classical
  choose g hg hfg hgm using h
  choose U hUopen hqU hUmono using fun q ↦
    exists_open_perturbation A f (g q) ha hv hf (hg q) (hgm q) (hfg q)
  let c (q : ℝ≥0) : Set (Set.Icc (s : ℝ) (t : ℝ)) :=
    (fun x : Set.Icc (s : ℝ) (t : ℝ) ↦ Real.toNNReal (x : ℝ)) ⁻¹' U q
  have hcopen (q : ℝ≥0) : IsOpen (c q) :=
    (hUopen q).preimage (continuous_real_toNNReal.comp continuous_subtype_val)
  have hcover : Set.univ ⊆ ⋃ q, c q := by
    intro x _
    exact Set.mem_iUnion.2 ⟨Real.toNNReal (x : ℝ), hqU _⟩
  have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  obtain ⟨r, hr0, hrmono, ⟨m, hm⟩, hseg⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hst' hcopen hcover
  let a : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (r n : ℝ)
  have ha0 : a 0 = s := by simp [a, hr0]
  have ham : a m = t := by simp [a, hm m le_rfl]
  have hamono : Monotone a := fun _ _ hnk ↦ Real.toNNReal_monotone (hrmono hnk)
  have hstep (n : ℕ) :
      (∑ i, pathIntegral (f i) (A i) (a n)) + ε * ∑ i, pathVariation (A i) (a n) ≤
        (∑ i, pathIntegral (f i) (A i) (a (n + 1))) +
          ε * ∑ i, pathVariation (A i) (a (n + 1)) := by
    obtain ⟨q, hq⟩ := hseg n
    refine hUmono q (hamono (Nat.le_succ n)) fun u hu ↦ ?_
    have hrnu : (r n : ℝ) ≤ (u : ℝ) := by
      rw [← Real.toNNReal_le_toNNReal_iff (u.coe_nonneg),
        Real.toNNReal_coe]
      exact hu.1
    have hrun : (u : ℝ) ≤ (r (n + 1) : ℝ) := by
      have hrnonneg : (0 : ℝ) ≤ (r (n + 1) : ℝ) :=
        (s.coe_nonneg).trans (r (n + 1)).property.1
      rw [← Real.toNNReal_le_toNNReal_iff hrnonneg, Real.toNNReal_coe]
      exact hu.2
    have hus : (s : ℝ) ≤ (u : ℝ) := (r n).property.1.trans hrnu
    have hut : (u : ℝ) ≤ (t : ℝ) := hrun.trans (r (n + 1)).property.2
    let x : Set.Icc (s : ℝ) (t : ℝ) := ⟨(u : ℝ), hus, hut⟩
    have hx : x ∈ Set.Icc (r n) (r (n + 1)) := by
      constructor
      · exact hrnu
      · exact hrun
    have hxU := hq hx
    simpa [c, x, a] using hxU
  have hchain (n : ℕ) :
      (∑ i, pathIntegral (f i) (A i) (a 0)) + ε * ∑ i, pathVariation (A i) (a 0) ≤
        (∑ i, pathIntegral (f i) (A i) (a n)) + ε * ∑ i, pathVariation (A i) (a n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hstep n)
  simpa only [ha0, ham] using hchain m

/-- Monotonicity transfers from continuous approximants when the finite-sum Stieltjes primitives
have continuous locally finite-variation drivers. -/
theorem transfer {ι : Type*} [Fintype ι] (A : ι → ℝ≥0 → ℝ) (ha : ∀ i, Continuous (A i))
    (hv : ∀ i, LocallyBoundedVariationOn (A i) Set.univ) (f : ι → ℝ≥0 → ℝ)
    (hf : ∀ i, Continuous (f i)) (h : ∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ g : ι → ℝ≥0 → ℝ,
      (∀ i, Continuous (g i)) ∧ (∀ i, |f i t - g i t| < ε) ∧
        Monotone (fun u ↦ ∑ i, pathIntegral (g i) (A i) u)) :
    Monotone (fun u ↦ ∑ i, pathIntegral (f i) (A i) u) := by
  intro s t hst
  let C : ℝ := (∑ i, pathVariation (A i) t) - ∑ i, pathVariation (A i) s
  have hC : 0 ≤ C := by
    refine sub_nonneg.2 ((Monotone.finsetSum fun i _ ↦ monotone_pathVariation (hv i)) hst)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hden : 0 < C + 1 := by linarith
  have hε : 0 < δ / (C + 1) := div_pos hδ hden
  have hpert := monotone_perturbation_of_approx A f ha hv hf (ε := δ / (C + 1))
    (fun q ↦ h q (δ / (C + 1)) hε) hst
  have hmul : (δ / (C + 1)) * C ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  have hineq : (∑ i, pathIntegral (f i) (A i) s) ≤
      (∑ i, pathIntegral (f i) (A i) t) + (δ / (C + 1)) * C := by
    dsimp [C]
    linarith
  exact hineq.trans (by linarith)

/-- Integration against a finite sum of Stieltjes primitives is the sum of the integrals with
weighted integrands. -/
theorem weightedSum {ι : Type*} [Fintype ι] (A f : ι → ℝ≥0 → ℝ) (g : ℝ≥0 → ℝ)
    (ha : ∀ i, Continuous (A i)) (hv : ∀ i, LocallyBoundedVariationOn (A i) Set.univ)
    (hf : ∀ i, Continuous (f i)) (hg : Continuous g) (t : ℝ≥0) :
    pathIntegral g (fun s ↦ ∑ i, pathIntegral (f i) (A i) s) t =
      ∑ i, pathIntegral (fun s ↦ g s * f i s) (A i) t := by
  classical
  have key (S : Finset ι) :
      pathIntegral g (fun s ↦ ∑ i ∈ S, pathIntegral (f i) (A i) s) t =
        ∑ i ∈ S, pathIntegral (fun s ↦ g s * f i s) (A i) t := by
    induction S using Finset.induction_on with
    | empty =>
        have hzero : LocallyBoundedVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) Set.univ :=
          locallyBoundedVariationOn_zero
        simpa using pathIntegral_const_mul_integrator (x := fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 g hzero
          continuous_const.isRightContinuous t
    | @insert i S hi ih =>
        have hxi : LocallyBoundedVariationOn (pathIntegral (f i) (A i)) Set.univ :=
          locallyBoundedVariationOn_pathIntegral (hv i) (ha i).isRightContinuous
            fun t ↦ (hf i).integrableOn_Ioc
        have hxs : LocallyBoundedVariationOn
            (fun s ↦ ∑ j ∈ S, pathIntegral (f j) (A j) s) Set.univ :=
          locallyBoundedVariationOn_finsetSum_pathIntegral S ha hv hf
        have hci : Continuous (pathIntegral (f i) (A i)) :=
          continuous_pathIntegral (hv i) (ha i)
            fun t ↦ (hf i).integrableOn_Ioc
        have hcs : Continuous (fun s ↦ ∑ j ∈ S, pathIntegral (f j) (A j) s) :=
          continuous_finsetSum_pathIntegral S ha hv hf
        rw [show (fun s ↦ ∑ j ∈ insert i S, pathIntegral (f j) (A j) s) =
            fun s ↦ pathIntegral (f i) (A i) s + ∑ j ∈ S, pathIntegral (f j) (A j) s by
          funext s; rw [Finset.sum_insert hi]]
        rw [pathIntegral_add_integrator hxi hci.isRightContinuous hxs hcs.isRightContinuous
          (hg.integrableOn_Ioc)
          (hg.integrableOn_Ioc), ih]
        rw [pathIntegral_pathIntegral (hv i) (ha i).isRightContinuous
          (fun t ↦ (hf i).integrableOn_Ioc)
          ((hg.mul (hf i)).integrableOn_Ioc)]
        rw [Finset.sum_insert hi]
  exact key Finset.univ

end Kallenberg.Internal.StochasticGeometry.IntegralOrder
