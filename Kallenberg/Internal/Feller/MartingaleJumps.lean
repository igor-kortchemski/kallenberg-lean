/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.GoodPath
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.CanonicalFellerProcess
public import Kallenberg.Internal.Feller.CompactifiedSemigroup
public import Kallenberg.Internal.Feller.TransitionKernels
public import Kallenberg.Internal.Feller.SemigroupContinuityEquations
public import Kallenberg.Internal.Feller.PathMeasurability
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Auxiliary results ([kallenberg2021], 17.20: martingales jump only when the process jumps)

Lemmas for the proofs of the statements of `Kallenberg.Feller.StrongMarkov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

section CompactifiedSemigroup

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

private lemma compactifiedSemigroup_joint_continuous (hT : IsFellerSemigroup T)
    (h : C₀(OnePoint S, ℝ)) :
    Continuous fun p : ℝ≥0 × OnePoint S => compactifiedSemigroup T p.1 h p.2 := by
  have _ : PolishSpace (OnePoint S) := polishSpace_onePoint S
  have hcont := ((continuous_and_sub_eq_integral (isFellerSemigroup_compactifiedSemigroup hT).1).1 h).comp
    (continuous_fst (X := ℝ≥0) (Y := OnePoint S))
  exact continuous_eval_zeroAtInfty.comp (hcont.prodMk continuous_snd)

end CompactifiedSemigroup

section Cylinder

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

private noncomputable def cylinderHead (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) :
    List (ℝ≥0 × C₀(OnePoint S, ℝ)) → C₀(OnePoint S, ℝ)
  | [] => compactifiedOne S
  | (r, f) :: rest =>
      match rest with
      | [] => f
      | (r₂, _) :: _ => f * compactifiedSemigroup T (r₂ - r) (cylinderHead T rest)

private noncomputable def cylinderGoodVersion (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (x : FellerPath S) : List (ℝ≥0 × C₀(OnePoint S, ℝ)) → ℝ≥0 → ℝ
  | [], _ => 1
  | (r, f) :: rest, t =>
      if t < r then
        compactifiedSemigroup T (r - t) (cylinderHead T ((r, f) :: rest)) (x.1 t)
      else
        f (x.1 r) * cylinderGoodVersion T x rest t

private noncomputable def cylinderVariable
    (L : List (ℝ≥0 × C₀(OnePoint S, ℝ))) (x : FellerPath S) : ℝ :=
  (L.map fun p => p.2 (x.1 p.1)).prod

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma isCadlag_cylinderGoodVersion (hT : IsFellerSemigroup T)
    (x : FellerPath S) : ∀ L, IsCadlag (cylinderGoodVersion T x L)
  | [] => IsCadlag.const
  | (r, f) :: rest => by
      have hbranch : IsCadlag fun t : ℝ≥0 =>
          compactifiedSemigroup T (r - t) (cylinderHead T ((r, f) :: rest)) (x.1 t) := by
        have htime : IsCadlag fun t : ℝ≥0 => r - t :=
          (continuous_const.sub continuous_id).isCadlag
        have hjoint := compactifiedSemigroup_joint_continuous (T := T) hT (cylinderHead T ((r, f) :: rest))
        exact IsCadlag.continuous_comp₂ (f := fun t : ℝ≥0 => r - t) (g := fun t : ℝ≥0 => x.1 t)
          (φ := fun a z => compactifiedSemigroup T a (cylinderHead T ((r, f) :: rest)) z)
          htime x.2.isCadlag hjoint
      have hA : IsCadlag fun t : ℝ≥0 => f (x.1 r) * cylinderGoodVersion T x rest t :=
        IsCadlag.const.mul (isCadlag_cylinderGoodVersion hT x rest)
      have hpatch : IsCadlag fun t : ℝ≥0 =>
          if t < r then compactifiedSemigroup T (r - t) (cylinderHead T ((r, f) :: rest)) (x.1 t)
          else f (x.1 r) * cylinderGoodVersion T x rest t :=
        isCadlag_ite_of_lt r hbranch hA
      simpa only [cylinderGoodVersion] using hpatch

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma isGoodPath_cylinderGoodVersion (hT : IsFellerSemigroup T)
    (x : FellerPath S) :
    ∀ L, L.Pairwise (fun a b : ℝ≥0 × C₀(OnePoint S, ℝ) => a.1 < b.1) →
      IsGoodPath x.1 (cylinderGoodVersion T x L)
  | [], _ => isGoodPath_const x.1 1
  | (r, f) :: rest, hsort => by
      have hcad := isCadlag_cylinderGoodVersion hT x ((r, f) :: rest)
      have hsplit := List.pairwise_cons.mp hsort
      have hrlt : ∀ p ∈ rest, r < p.1 := hsplit.1
      have htail : rest.Pairwise (fun a b : ℝ≥0 × C₀(OnePoint S, ℝ) => a.1 < b.1) := hsplit.2
      have htailGood := isGoodPath_cylinderGoodVersion hT x rest htail
      let h : C₀(OnePoint S, ℝ) := cylinderHead T ((r, f) :: rest)
      let M : ℝ≥0 → ℝ := cylinderGoodVersion T x ((r, f) :: rest)
      let B : ℝ≥0 → ℝ := fun t => compactifiedSemigroup T (r - t) h (x.1 t)
      have hjoint := compactifiedSemigroup_joint_continuous (T := T) hT h
      have hBcont : ∀ {t : ℝ≥0}, ContinuousAt (fun s => x.1 s) t →
          ContinuousAt (fun s : ℝ≥0 =>
            compactifiedSemigroup T (r - s) (cylinderHead T ((r, f) :: rest)) (x.1 s)) t := by
        intro t hxcont
        have hs : ContinuousAt (fun s : ℝ≥0 => r - s) t :=
          continuousAt_const.sub continuousAt_id
        exact hjoint.continuousAt.comp (f := fun s => (r - s, x.1 s)) (hs.prodMk hxcont)
      refine IsGoodPath.of_forall_continuousAt_leftLim hcad fun t hX => ?_
      apply pathJump_eq_zero_of_continuousAt
      have hxcont : ContinuousAt (fun s : ℝ≥0 => x.1 s) t :=
        continuousAt_of_isCadlag_leftLim_eq x.2.isCadlag hX
      rcases lt_trichotomy t r with htr | hteq | hrt
      · have hMeq : M =ᶠ[𝓝 t] B := by
          filter_upwards [Iio_mem_nhds htr] with s hs
          change cylinderGoodVersion T x ((r, f) :: rest) s = B s
          simp only [cylinderGoodVersion, B, h]
          exact ite_eq_left hs
        have hBc : ContinuousAt B t := hBcont hxcont
        exact hBc.congr hMeq.symm
      · -- boundary `t = r`
        subst t
        rcases eq_or_ne r 0 with rfl | hr0
        · have hleft : Function.leftLim M 0 = M 0 :=
            leftLim_eq_of_isBot (f := M) (fun _ => zero_le)
          exact continuousAt_of_isCadlag_leftLim_eq hcad hleft
        · have hrpos : 0 < r := pos_iff_ne_zero.mpr hr0
          have hBeq : M =ᶠ[𝓝[<] r] B := by
            refine eventually_nhdsWithin_of_forall fun s hs => ?_
            change cylinderGoodVersion T x ((r, f) :: rest) s = B s
            simp only [cylinderGoodVersion, B, h]
            exact ite_eq_left (show s < r from hs)
          have hBc : ContinuousAt B r := hBcont hxcont
          have hB_tend : Tendsto B (𝓝[<] r) (𝓝 (B r)) :=
            hBc.tendsto.mono_left nhdsWithin_le_nhds
          have hM_tend : Tendsto M (𝓝[<] r) (𝓝 (B r)) := hB_tend.congr' hBeq.symm
          have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hrpos⟩
          have hleftB : Function.leftLim M r = B r := leftLim_eq_of_tendsto hM_tend
          have hBr : B r = h (x.1 r) := by
            simp only [B]
            rw [tsub_self, (isFellerSemigroup_compactifiedSemigroup hT).1.zero, ContinuousLinearMap.id_apply]
          have hMr : M r = f (x.1 r) * cylinderGoodVersion T x rest r := by
            simp only [M, cylinderGoodVersion]
            exact ite_eq_right (lt_irrefl r)
          have hBM : B r = M r := by
            rw [hBr, hMr]
            cases rest with
            | nil =>
                simp only [h, cylinderHead, cylinderGoodVersion]
                rw [mul_one]
            | cons p rest' =>
                rcases p with ⟨r₂, f₂⟩
                have hr₂ : r < r₂ := hrlt (r₂, f₂) (by simp)
                simp only [h, cylinderHead, cylinderGoodVersion, ite_eq_left hr₂]
                rfl
          exact continuousAt_of_isCadlag_leftLim_eq hcad (hleftB.trans hBM)
      · have hMeq : M =ᶠ[𝓝 t] (fun s => f (x.1 r) * cylinderGoodVersion T x rest s) := by
          filter_upwards [Ioi_mem_nhds hrt] with s hs
          change cylinderGoodVersion T x ((r, f) :: rest) s = _
          simp only [cylinderGoodVersion]
          exact ite_eq_right (not_lt.mpr (show r < s from hs).le)
        have hAc : ContinuousAt (fun s => f (x.1 r) * cylinderGoodVersion T x rest s) t :=
          continuousAt_const.mul (htailGood.continuousAt hX)
        exact hAc.congr hMeq.symm

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
private lemma stronglyAdapted_cylinderGoodVersion (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) :
    ∀ L, StronglyAdapted (fellerFiltration S) (fun t (x : FellerPath S) =>
      cylinderGoodVersion T x L t)
  | [] =>
      fun _ => stronglyMeasurable_const
  | (r, f) :: rest => by
      intro t
      dsimp only
      have ih := stronglyAdapted_cylinderGoodVersion T rest t
      by_cases ht : t < r
      · have hfun : (fun x : FellerPath S => cylinderGoodVersion T x ((r, f) :: rest) t) =
            fun x => compactifiedSemigroup T (r - t) (cylinderHead T ((r, f) :: rest)) (x.1 t) := by
          funext x
          simp only [cylinderGoodVersion]
          exact ite_eq_left ht
        rw [hfun]
        exact ((compactifiedSemigroup T (r - t) (cylinderHead T ((r, f) :: rest))).toContinuousMap.continuous.measurable.comp
          (adapted_eval (S := S) t)).stronglyMeasurable
      · have hfun : (fun x : FellerPath S => cylinderGoodVersion T x ((r, f) :: rest) t) =
            fun x => f (x.1 r) * cylinderGoodVersion T x rest t := by
          funext x
          simp only [cylinderGoodVersion]
          exact ite_eq_right ht
        rw [hfun]
        have hrt : r ≤ t := le_of_not_gt ht
        have hf : StronglyMeasurable[fellerFiltration S t] (fun x : FellerPath S => f (x.1 r)) :=
          ((f.continuous.measurable.comp ((adapted_eval (S := S) r).mono ((fellerFiltration S).mono hrt) le_rfl))).stronglyMeasurable
        exact hf.mul ih

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma compactifiedSemigroup_norm_le (hT : IsFellerSemigroup T) (h : C₀(OnePoint S, ℝ))
    (t : ℝ≥0) : ‖compactifiedSemigroup T t h‖ ≤ ‖h‖ :=
  norm_semigroup_le (isFellerSemigroup_compactifiedSemigroup hT).1 h t

private noncomputable def cylinderBound (L : List (ℝ≥0 × C₀(OnePoint S, ℝ))) : ℝ :=
  (L.map fun p => ‖p.2‖).prod

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] in
private lemma abs_cylinderVariable_le (L : List (ℝ≥0 × C₀(OnePoint S, ℝ))) (x : FellerPath S) :
    |cylinderVariable L x| ≤ cylinderBound L := by
  induction L with
  | nil => simp [cylinderVariable, cylinderBound]
  | cons p rest ih =>
      rcases p with ⟨r, f⟩
      simp only [cylinderVariable, cylinderBound, List.map_cons, List.prod_cons]
      calc
        |f (x.1 r) * (rest.map fun p => p.2 (x.1 p.1)).prod|
            = |f (x.1 r)| * |(rest.map fun p => p.2 (x.1 p.1)).prod| := abs_mul _ _
        _ ≤ ‖f‖ * cylinderBound rest := by
          refine mul_le_mul (norm_apply_le_norm_zeroAtInfty f _) ih (abs_nonneg _) (norm_nonneg _)

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma norm_cylinderHead_le (hT : IsFellerSemigroup T) :
    ∀ L, ‖cylinderHead T L‖ ≤ cylinderBound L
  | [] => by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)).2 fun z => ?_
      rw [Real.norm_eq_abs]
      change |compactifiedOne S z| ≤ 1
      rw [compactifiedOne_apply, abs_one]
  | [(r, f)] => by
      simp [cylinderHead, cylinderBound]
  | (r, f) :: (r₂, f₂) :: rest => by
      have ih := norm_cylinderHead_le hT ((r₂, f₂) :: rest)
      simp only [cylinderHead, cylinderBound, List.map_cons, List.prod_cons]
      calc
        ‖f * compactifiedSemigroup T (r₂ - r) (cylinderHead T ((r₂, f₂) :: rest))‖
            ≤ ‖f‖ * ‖compactifiedSemigroup T (r₂ - r) (cylinderHead T ((r₂, f₂) :: rest))‖ :=
          norm_mul_le _ _
        _ ≤ ‖f‖ * ‖cylinderHead T ((r₂, f₂) :: rest)‖ := by
          gcongr
          exact compactifiedSemigroup_norm_le hT _ _
        _ ≤ ‖f‖ * cylinderBound ((r₂, f₂) :: rest) := by gcongr

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma abs_cylinderGoodVersion_le (hT : IsFellerSemigroup T) (x : FellerPath S) :
    ∀ L (t : ℝ≥0), |cylinderGoodVersion T x L t| ≤ cylinderBound L
  | [], _ => by simp [cylinderGoodVersion, cylinderBound]
  | (r, f) :: rest, t => by
      have ih := abs_cylinderGoodVersion_le hT x rest t
      by_cases ht : t < r
      · simp only [cylinderGoodVersion]
        rw [ite_eq_left ht]
        calc
          |compactifiedSemigroup T (r - t) (cylinderHead T ((r, f) :: rest)) (x.1 t)|
              ≤ ‖compactifiedSemigroup T (r - t) (cylinderHead T ((r, f) :: rest))‖ :=
            norm_apply_le_norm_zeroAtInfty _ _
          _ ≤ ‖cylinderHead T ((r, f) :: rest)‖ :=
            compactifiedSemigroup_norm_le hT _ _
          _ ≤ cylinderBound ((r, f) :: rest) := norm_cylinderHead_le hT _
      · simp only [cylinderGoodVersion]
        rw [ite_eq_right ht]
        simp only [cylinderBound, List.map_cons, List.prod_cons]
        calc
          |f (x.1 r) * cylinderGoodVersion T x rest t|
              = |f (x.1 r)| * |cylinderGoodVersion T x rest t| := abs_mul _ _
          _ ≤ ‖f‖ * cylinderBound rest := by
            refine mul_le_mul (norm_apply_le_norm_zeroAtInfty f _) ih (abs_nonneg _) (norm_nonneg _)

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] in
private lemma cylinderVariable_sort (J : Finset ℝ≥0) (g : ℝ≥0 → C₀(OnePoint S, ℝ)) (x : FellerPath S) :
    cylinderVariable (J.sort.map fun t => (t, g t)) x = ∏ t ∈ J, g t (x.1 t) := by
  simp only [cylinderVariable, List.map_map]
  rw [← Finset.sort_toFinset J (· ≤ ·), List.prod_toFinset _ (Finset.sort_nodup J (· ≤ ·)),
    Finset.sort_toFinset]
  rfl

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
private lemma integrable_cylinderVariable {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    (L : List (ℝ≥0 × C₀(OnePoint S, ℝ))) : Integrable (cylinderVariable L) P := by
  have hmeas : Measurable (cylinderVariable L) := by
    induction L with
    | nil =>
        change Measurable (fun _ : FellerPath S => (1 : ℝ))
        exact measurable_const
    | cons p rest ih =>
        rcases p with ⟨r, f⟩
        have hf : Measurable (fun x : FellerPath S => f (x.1 r)) :=
          f.continuous.measurable.comp (measurable_fellerPath_eval r)
        have h := hf.mul ih
        have hfun : cylinderVariable ((r, f) :: rest) =
            fun x : FellerPath S => f (x.1 r) * cylinderVariable rest x := by
          funext x
          simp [cylinderVariable, List.map_cons, List.prod_cons]
        rw [hfun]
        exact h
  refine Integrable.of_bound hmeas.aestronglyMeasurable (cylinderBound L) (ae_of_all _ fun x => ?_)
  simpa only [Real.norm_eq_abs] using abs_cylinderVariable_le L x

private lemma condExp_cylinderVariable_ae_eq (hQ : IsFellerFamily T Q)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν] :
    ∀ L, L.Pairwise (fun a b : ℝ≥0 × C₀(OnePoint S, ℝ) => a.1 < b.1) →
      ∀ t : ℝ≥0,
        (ν.bind Q)[cylinderVariable L | fellerFiltration S t] =ᵐ[ν.bind Q]
          fun x : FellerPath S => cylinderGoodVersion T x L t := by
  let _ : IsProbabilityMeasure (ν.bind Q) := (isFellerProcess_canonical hQ ν).1
  obtain ⟨-, -, hXproc⟩ := isFellerProcess_canonical hQ ν
  obtain ⟨μ, hμ, hXμ⟩ := hXproc.exists_kernels
  have hT : IsFellerSemigroup T := hQ.isFellerSemigroup
  intro L
  induction L with
  | nil =>
      intro _ t
      have hvar : cylinderVariable ([] : List (ℝ≥0 × C₀(OnePoint S, ℝ))) =
          fun _ : FellerPath S => (1 : ℝ) := by
        funext x
        simp [cylinderVariable]
      rw [hvar]
      simpa [cylinderGoodVersion] using
        EventuallyEq.of_eq (condExp_const ((fellerFiltration S).le t) (μ := ν.bind Q) (1 : ℝ))
  | cons p rest ih =>
      rcases p with ⟨r, f⟩
      intro hsort t
      have hsplit := List.pairwise_cons.mp hsort
      have htail := hsplit.2
      have ihr := ih htail
      have hvar : cylinderVariable ((r, f) :: rest) =
          fun x : FellerPath S => f (x.1 r) * cylinderVariable rest x := by
        funext x
        simp [cylinderVariable, List.map_cons, List.prod_cons]
      have hξint : Integrable (fun x : FellerPath S =>
          f (x.1 r) * cylinderVariable rest x) (ν.bind Q) := by
        rw [← hvar]
        exact integrable_cylinderVariable ((r, f) :: rest)
      have hrestint : Integrable (cylinderVariable rest) (ν.bind Q) :=
        integrable_cylinderVariable rest
      have hf_r : StronglyMeasurable[fellerFiltration S r]
          (fun x : FellerPath S => f (x.1 r)) :=
        ((f.continuous.measurable.comp (adapted_eval (S := S) r))).stronglyMeasurable
      by_cases htr : t < r
      · -- `t < r`
        have htoweq : (ν.bind Q)[(fun x : FellerPath S =>
              f (x.1 r) * cylinderVariable rest x) | fellerFiltration S t] =ᵐ[ν.bind Q]
            (ν.bind Q)[(ν.bind Q)[(fun x : FellerPath S =>
              f (x.1 r) * cylinderVariable rest x) | fellerFiltration S r] | fellerFiltration S t] :=
          (condExp_condExp_of_le (μ := ν.bind Q) (m₁ := fellerFiltration S t)
            (m₂ := fellerFiltration S r) (m₀ := inferInstance)
            ((fellerFiltration S).mono htr.le) ((fellerFiltration S).le r)).symm
        have hpull := condExp_mul_of_stronglyMeasurable_left (μ := ν.bind Q)
          (m := fellerFiltration S r) hf_r hξint hrestint
        have hhead_eval : (fun x : FellerPath S =>
              f (x.1 r) * cylinderGoodVersion T x rest r) =
            fun x : FellerPath S => cylinderHead T ((r, f) :: rest) (x.1 r) := by
          cases rest with
          | nil =>
              funext x
              simp [cylinderHead, cylinderGoodVersion]
          | cons q rest' =>
              rcases q with ⟨r₂, f₂⟩
              have hr₂ : r < r₂ := hsplit.1 (r₂, f₂) (by simp)
              funext x
              simp [cylinderHead, cylinderGoodVersion, ite_eq_left hr₂]
        have hcond_r : (ν.bind Q)[(fun x : FellerPath S =>
              f (x.1 r) * cylinderVariable rest x) | fellerFiltration S r] =ᵐ[ν.bind Q]
            fun x : FellerPath S => cylinderHead T ((r, f) :: rest) (x.1 r) := by
          refine hpull.trans ?_
          filter_upwards [ihr r] with x hx
          simp only [Pi.mul_apply]
          rw [hx]
          exact congrFun hhead_eval x
        have hinner : (ν.bind Q)[(fun x : FellerPath S =>
              cylinderHead T ((r, f) :: rest) (x.1 r)) | fellerFiltration S t] =ᵐ[ν.bind Q]
            fun x : FellerPath S =>
              compactifiedSemigroup T (r - t) (cylinderHead T ((r, f) :: rest)) (x.1 t) := by
          have hce := condExp_comp_ae_eq (P := ν.bind Q) (𝓕 := fellerFiltration S)
            (X := fun t (x : FellerPath S) => x.1 t) hXμ htr.le
            (g := ⇑(cylinderHead T ((r, f) :: rest)))
            (cylinderHead T ((r, f) :: rest)).continuous.measurable
            ⟨‖cylinderHead T ((r, f) :: rest)‖, fun y => norm_apply_le_norm_zeroAtInfty _ _⟩
          refine hce.trans ?_
          filter_upwards with x
          exact (compactifiedSemigroup_eq_transitionOp hμ (r - t)
            (cylinderHead T ((r, f) :: rest)) (x.1 t)).symm
        have hcongr := condExp_congr_ae (μ := ν.bind Q)
          (m := fellerFiltration S t) hcond_r
        have hchain := htoweq.trans (hcongr.trans hinner)
        have hrhs : (fun x : FellerPath S =>
              compactifiedSemigroup T (r - t) (cylinderHead T ((r, f) :: rest)) (x.1 t)) =
            fun x : FellerPath S => cylinderGoodVersion T x ((r, f) :: rest) t := by
          funext x
          simp only [cylinderGoodVersion]
          exact (ite_eq_left htr).symm
        rw [hvar]
        simpa only [hrhs] using hchain
      · -- `r ≤ t`
        have hrt : r ≤ t := le_of_not_gt htr
        have hf_t : StronglyMeasurable[fellerFiltration S t]
            (fun x : FellerPath S => f (x.1 r)) :=
          hf_r.mono ((fellerFiltration S).mono hrt)
        have hpull := condExp_mul_of_stronglyMeasurable_left (μ := ν.bind Q)
          (m := fellerFiltration S t) hf_t hξint hrestint
        have hchain : (ν.bind Q)[(fun x : FellerPath S =>
              f (x.1 r) * cylinderVariable rest x) | fellerFiltration S t] =ᵐ[ν.bind Q]
            fun x : FellerPath S => f (x.1 r) * cylinderGoodVersion T x rest t := by
          refine hpull.trans ?_
          filter_upwards [ihr t] with x hx
          simp only [Pi.mul_apply]
          rw [hx]
        have hrhs : (fun x : FellerPath S => f (x.1 r) * cylinderGoodVersion T x rest t) =
            fun x : FellerPath S => cylinderGoodVersion T x ((r, f) :: rest) t := by
          funext x
          simp only [cylinderGoodVersion]
          exact (ite_eq_right htr).symm
        rw [hvar]
        simpa only [hrhs] using hchain

/-- Step for [kallenberg2021], Theorem 17.20: for a cylinder variable `ξ = ∏ f_s(X_s)`, with
finitely many times `s` and continuous functions `f_s` on the compactified space, the martingale
`E[ξ | 𝓕_t]` has an adapted version whose paths are all càdlàg and jump only when the canonical
process jumps. -/
theorem exists_isGoodPath_condExp_prod_eval (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    (J : Finset ℝ≥0) (f : ℝ≥0 → C(OnePoint S, ℝ)) :
    ∃ N : ℝ≥0 → FellerPath S → ℝ, StronglyAdapted (fellerFiltration S) N ∧
      (∀ t, (ν.bind Q)[fun x : FellerPath S ↦ ∏ s ∈ J, f s (x.1 s) | fellerFiltration S t] =ᵐ[ν.bind Q] N t) ∧
      ∀ x : FellerPath S, IsGoodPath x.1 fun t ↦ N t x := by
  let g : ℝ≥0 → C₀(OnePoint S, ℝ) := fun s => ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (f s)
  let L : List (ℝ≥0 × C₀(OnePoint S, ℝ)) := J.sort.map fun s => (s, g s)
  have hL : L.Pairwise fun a b => a.1 < b.1 := List.pairwise_map.2 (Finset.sortedLT_sort J).pairwise
  have he : (fun x : FellerPath S => ∏ s ∈ J, f s (x.1 s)) = cylinderVariable L :=
    funext fun x => (cylinderVariable_sort J g x).symm
  refine ⟨fun t x => cylinderGoodVersion T x L t, stronglyAdapted_cylinderGoodVersion T L, fun t => ?_,
    fun x => isGoodPath_cylinderGoodVersion hQ.isFellerSemigroup x L hL⟩
  rw [he]
  exact condExp_cylinderVariable_ae_eq hQ ν L hL t

end Cylinder

section Completion

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace (OnePoint S)]

private lemma measurePreserving_completion_identity (P : Measure (FellerPath S)) :
    MeasurePreserving (α := NullMeasurableSpace (FellerPath S) P) (β := FellerPath S)
      (fun x => x) P.completion P := by
  have hmeas : Measurable (α := NullMeasurableSpace (FellerPath S) P) (β := FellerPath S)
      (fun x => x) := fun A hA => MeasurableSet.nullMeasurableSet hA
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hmeas hs]
  exact Measure.completion_apply P s

private lemma integrable_completion_of_integrable {P : Measure (FellerPath S)} {f : FellerPath S → ℝ}
    (hf : Integrable f P) : Integrable (α := NullMeasurableSpace (FellerPath S) P) f P.completion :=
  (measurePreserving_completion_identity P).integrable_comp_of_integrable hf

private lemma setIntegral_completion_of_ae {P : Measure (FellerPath S)} {f : FellerPath S → ℝ}
    (hf : Integrable f P) {A B : Set (FellerPath S)} (hB : MeasurableSet B) (hAB : A =ᵐ[P] B) :
    ∫ x in A, f x ∂P.completion = ∫ x in B, f x ∂P := by
  have hp := measurePreserving_completion_identity P
  have h := setIntegral_map (X := NullMeasurableSpace (FellerPath S) P) (Y := FellerPath S)
    (μ := P.completion) (g := fun x => x) (f := f) hB
    (by rw [hp.map_eq]; exact hf.aestronglyMeasurable) hp.measurable.aemeasurable
  rw [hp.map_eq] at h
  exact (setIntegral_congr_set (μ := P.completion) hAB).trans h.symm

private lemma condExp_completed_ae_eq_of_uncompleted {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    {ξ g : FellerPath S → ℝ} {t : ℝ≥0}
    (hg_mono : StronglyMeasurable[fellerFiltration S t] g)
    (hg_int : Integrable g P) (hξ_int : Integrable ξ P)
    (h : g =ᵐ[P] P[ξ | fellerFiltration S t]) :
    g =ᵐ[P.completion]
      P.completion[ξ | (fellerFiltration S).completed P t] := by
  let _ : IsProbabilityMeasure P.completion := ⟨by
    change P Set.univ = 1
    exact measure_univ⟩
  have hξ_int' : Integrable (α := NullMeasurableSpace (FellerPath S) P) ξ P.completion :=
    integrable_completion_of_integrable hξ_int
  have hg_int' : Integrable (α := NullMeasurableSpace (FellerPath S) P) g P.completion :=
    integrable_completion_of_integrable hg_int
  have hFle : (fellerFiltration S).completed P t ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace (FellerPath S) P)) :=
    ((fellerFiltration S).completed P).le t
  have hFmono : fellerFiltration S t ≤ (fellerFiltration S).completed P t :=
    P.le_completionWithin (fellerFiltration S t) ((fellerFiltration S).le t)
  have hgm : AEStronglyMeasurable[(fellerFiltration S).completed P t] g P.completion :=
    (hg_mono.mono hFmono).aestronglyMeasurable
  refine ae_eq_condExp_of_forall_setIntegral_eq hFle hξ_int' (fun s _ _ => hg_int'.integrableOn)
    (fun s hs _ => ?_) hgm
  obtain ⟨B, hB, hsB⟩ :=
    (show EventuallyMeasurableSet (fellerFiltration S t) (ae P) s from hs)
  have hBm : MeasurableSet B := ((fellerFiltration S).le t) B hB
  rw [setIntegral_completion_of_ae hg_int hBm hsB,
    setIntegral_completion_of_ae hξ_int hBm hsB]
  rw [setIntegral_congr_ae hBm (h.mono fun x hx _ => hx)]
  exact setIntegral_condExp ((fellerFiltration S).le t) hξ_int hB

/-- A real random variable on the canonical path space has a good conditional-expectation
version for the completed Feller filtration. -/
private def HasGoodVersion (P : Measure (FellerPath S)) (ξ : FellerPath S → ℝ) : Prop :=
  Integrable ξ P ∧ ∃ N : ℝ≥0 → FellerPath S → ℝ,
    StronglyAdapted ((fellerFiltration S).completed P) N ∧
      (∀ t : ℝ≥0, N t =ᵐ[P.completion]
        P.completion[ξ | (fellerFiltration S).completed P t]) ∧
      ∀ᵐ x ∂P, IsGoodPath x.1 (fun t => N t x)

end Completion

section CylinderVersion

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

private lemma integrable_cylinderGoodVersion (hT : IsFellerSemigroup T)
    (L : List (ℝ≥0 × C₀(OnePoint S, ℝ))) {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    (t : ℝ≥0) : Integrable (fun x : FellerPath S => cylinderGoodVersion T x L t) P := by
  have hsa := stronglyAdapted_cylinderGoodVersion T L t
  refine Integrable.of_bound ((hsa.mono ((fellerFiltration S).le t)).aestronglyMeasurable)
    (cylinderBound L) (ae_of_all _ fun x => ?_)
  simpa only [Real.norm_eq_abs] using abs_cylinderGoodVersion_le hT x L t

private lemma cylinder_hasGoodVersion (hQ : IsFellerFamily T Q)
    (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν] :
    ∀ L, (List.Pairwise (fun a b : ℝ≥0 × C₀(OnePoint S, ℝ) => a.1 < b.1) L) →
      HasGoodVersion (ν.bind Q) (cylinderVariable L) := by
  intro L hsort
  let _ : IsProbabilityMeasure (ν.bind Q) := (isFellerProcess_canonical hQ ν).1
  have hT : IsFellerSemigroup T := hQ.isFellerSemigroup
  have hsa := stronglyAdapted_cylinderGoodVersion (S := S) T L
  have hp : ∀ᵐ x ∂ν.bind Q, IsGoodPath x.1 (fun t => cylinderGoodVersion T x L t) :=
    ae_of_all _ fun x => isGoodPath_cylinderGoodVersion hT x L hsort
  refine ⟨integrable_cylinderVariable L, fun t x => cylinderGoodVersion T x L t, ?_, ?_, hp⟩
  · intro t
    exact (hsa t).mono ((ν.bind Q).le_completionWithin (fellerFiltration S t)
      ((fellerFiltration S).le t))
  · intro t
    exact condExp_completed_ae_eq_of_uncompleted
      (P := ν.bind Q) (ξ := cylinderVariable L)
      (g := fun x => cylinderGoodVersion T x L t) (hsa t)
      (integrable_cylinderGoodVersion hT L t)
      (integrable_cylinderVariable L)
      (condExp_cylinderVariable_ae_eq hQ ν L hsort t).symm

end CylinderVersion

section GoodVersion

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace (OnePoint S)]

private lemma HasGoodVersion.const {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    (c : ℝ) : HasGoodVersion P (fun _ : FellerPath S => c) := by
  let _ : IsProbabilityMeasure P.completion := ⟨by
    change P Set.univ = 1
    exact measure_univ⟩
  refine ⟨integrable_const c, fun _ _ => c, ?_, ?_, ae_of_all _ fun x => isGoodPath_const x.1 c⟩
  · intro t
    exact stronglyMeasurable_const
  · intro t
    exact (EventuallyEq.of_eq
      (condExp_const (((fellerFiltration S).completed P).le t) (μ := P.completion) c)).symm

private lemma HasGoodVersion.add {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    {ξ η : FellerPath S → ℝ} (hξ : HasGoodVersion P ξ) (hη : HasGoodVersion P η) :
    HasGoodVersion P (fun x => ξ x + η x) := by
  let _ : IsProbabilityMeasure P.completion := ⟨by change P Set.univ = 1; exact measure_univ⟩
  rcases hξ with ⟨hξint, N, hNsa, hNce, hNgood⟩
  rcases hη with ⟨hηint, M, hMsa, hMce, hMgood⟩
  refine ⟨hξint.add hηint, fun t x => N t x + M t x, ?_, ?_, ?_⟩
  · intro t
    exact (hNsa t).add (hMsa t)
  · intro t
    let ξ' : NullMeasurableSpace (FellerPath S) P → ℝ := ξ
    let η' : NullMeasurableSpace (FellerPath S) P → ℝ := η
    have hξ' : Integrable ξ' P.completion := integrable_completion_of_integrable hξint
    have hη' : Integrable η' P.completion := integrable_completion_of_integrable hηint
    filter_upwards [hNce t, hMce t,
      condExp_add (μ := P.completion) (m := (fellerFiltration S).completed P t) hξ' hη'] with x hNx hMx hsum
    calc
      N t x + M t x = P.completion[ξ' | (fellerFiltration S).completed P t] x +
          P.completion[η' | (fellerFiltration S).completed P t] x := by rw [hNx, hMx]
      _ = P.completion[fun x => ξ' x + η' x | (fellerFiltration S).completed P t] x := by
        change _ = P.completion[ξ' + η' | (fellerFiltration S).completed P t] x
        simpa only [Pi.add_apply] using hsum.symm
  · filter_upwards [hNgood, hMgood] with x hNx hMx
    exact IsGoodPath.add hNx hMx

private lemma HasGoodVersion.smul {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    (c : ℝ) {ξ : FellerPath S → ℝ} (hξ : HasGoodVersion P ξ) :
    HasGoodVersion P (fun x => c * ξ x) := by
  let _ : IsProbabilityMeasure P.completion := ⟨by change P Set.univ = 1; exact measure_univ⟩
  rcases hξ with ⟨hξint, N, hNsa, hNce, hNgood⟩
  refine ⟨hξint.const_mul c, fun t x => c * N t x, ?_, ?_, ?_⟩
  · intro t
    exact (hNsa t).const_mul c
  · intro t
    let ξ' : NullMeasurableSpace (FellerPath S) P → ℝ := ξ
    have hξ' : Integrable ξ' P.completion := integrable_completion_of_integrable hξint
    filter_upwards [hNce t,
      condExp_smul (μ := P.completion) (m := (fellerFiltration S).completed P t) c ξ'] with x hNx hxs
    calc
      c * N t x = c * P.completion[ξ' | (fellerFiltration S).completed P t] x := by rw [hNx]
      _ = P.completion[fun x => c * ξ' x | (fellerFiltration S).completed P t] x := by
        change _ = P.completion[c • ξ' | (fellerFiltration S).completed P t] x
        simpa only [Pi.smul_apply, smul_eq_mul] using hxs.symm
  · filter_upwards [hNgood] with x hx
    exact hx.const_mul c

private lemma HasGoodVersion.neg {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    {ξ : FellerPath S → ℝ} (hξ : HasGoodVersion P ξ) : HasGoodVersion P (-ξ) := by
  have h := hξ.smul (-1)
  convert h using 2
  simp

private lemma HasGoodVersion.sub {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    {ξ η : FellerPath S → ℝ} (hξ : HasGoodVersion P ξ) (hη : HasGoodVersion P η) :
    HasGoodVersion P (ξ - η) := by
  have h := hξ.add hη.neg
  convert h using 2

private lemma martingale_of_hasGoodVersion {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    {ξ : FellerPath S → ℝ} (hξ : HasGoodVersion P ξ)
    {N : ℝ≥0 → FellerPath S → ℝ}
    (hNsa : StronglyAdapted ((fellerFiltration S).completed P) N)
    (hNce : ∀ t : ℝ≥0, N t =ᵐ[P.completion]
      P.completion[ξ | (fellerFiltration S).completed P t]) :
    Martingale N ((fellerFiltration S).completed P) P.completion := by
  let _ : IsProbabilityMeasure P.completion := ⟨by change P Set.univ = 1; exact measure_univ⟩
  let _ : IsFiniteMeasure P.completion := ⟨by change P Set.univ < ∞; simp⟩
  let _ : SigmaFinite P.completion := inferInstance
  refine ⟨hNsa, fun s t hst => ?_⟩
  have hξint' : Integrable (α := NullMeasurableSpace (FellerPath S) P) ξ P.completion :=
    integrable_completion_of_integrable hξ.1
  have hle : (fellerFiltration S).completed P s ≤ (fellerFiltration S).completed P t :=
    ((fellerFiltration S).completed P).mono hst
  have hle_t : (fellerFiltration S).completed P t ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace (FellerPath S) P)) :=
    ((fellerFiltration S).completed P).le t
  have htower := @condExp_condExp_of_le (NullMeasurableSpace (FellerPath S) P) ℝ
    (ξ : NullMeasurableSpace (FellerPath S) P → ℝ) _ _ _
    ((fellerFiltration S).completed P s)
    ((fellerFiltration S).completed P t)
    (inferInstance : MeasurableSpace (NullMeasurableSpace (FellerPath S) P))
    P.completion hle hle_t (by
      let _ : IsFiniteMeasure (P.completion.trim hle_t) := isFiniteMeasure_trim hle_t
      infer_instance)
  have h1 : P.completion[N t | (fellerFiltration S).completed P s]
      =ᵐ[P.completion]
        P.completion[P.completion[(ξ : NullMeasurableSpace (FellerPath S) P → ℝ) |
          (fellerFiltration S).completed P t] | (fellerFiltration S).completed P s] :=
    condExp_congr_ae (by simpa only using hNce t)
  have h2 : P.completion[(ξ : NullMeasurableSpace (FellerPath S) P → ℝ) |
      (fellerFiltration S).completed P s] =ᵐ[P.completion] N s := by
    simpa only using (hNce s).symm
  exact h1.trans (htower.trans h2)

private lemma measure_iSup_rational_diff_le {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    {ξ η : FellerPath S → ℝ} (hξ : HasGoodVersion P ξ) (hη : HasGoodVersion P η)
    {N M : ℝ≥0 → FellerPath S → ℝ}
    (hNsa : StronglyAdapted ((fellerFiltration S).completed P) N)
    (hNce : ∀ t : ℝ≥0, N t =ᵐ[P.completion]
      P.completion[ξ | (fellerFiltration S).completed P t])
    (hMsa : StronglyAdapted ((fellerFiltration S).completed P) M)
    (hMce : ∀ t : ℝ≥0, M t =ᵐ[P.completion]
      P.completion[η | (fellerFiltration S).completed P t])
    (r : ℝ≥0) :
    (r : ℝ≥0∞) * P.completion {x : NullMeasurableSpace (FellerPath S) P |
        (r : ℝ≥0∞) ≤ ⨆ q : ℚ≥0, ‖N (q : ℝ≥0) x - M (q : ℝ≥0) x‖ₑ} ≤
      3 * eLpNorm (fun x : FellerPath S => ξ x - η x) 1 P := by
  let _ : IsProbabilityMeasure P.completion := ⟨by change P Set.univ = 1; exact measure_univ⟩
  let _ : IsFiniteMeasure P.completion := ⟨by change P Set.univ < ∞; simp⟩
  let 𝓖 : Filtration ℚ≥0
      (inferInstance : MeasurableSpace (NullMeasurableSpace (FellerPath S) P)) :=
    { seq := fun q => (fellerFiltration S).completed P (q : ℝ≥0)
      mono' := fun a b hab => ((fellerFiltration S).completed P).mono (by exact_mod_cast hab)
      le' := fun q => ((fellerFiltration S).completed P).le (q : ℝ≥0) }
  have hNrat : Martingale (fun (q : ℚ≥0) (x : NullMeasurableSpace (FellerPath S) P) =>
      N (q : ℝ≥0) x) 𝓖 P.completion := by
    refine ⟨fun q => hNsa (q : ℝ≥0), fun q r hqr => ?_⟩
    exact (martingale_of_hasGoodVersion hξ hNsa hNce).2 (q : ℝ≥0) (r : ℝ≥0) (by exact_mod_cast hqr)
  have hMrat : Martingale (fun (q : ℚ≥0) (x : NullMeasurableSpace (FellerPath S) P) =>
      M (q : ℝ≥0) x) 𝓖 P.completion := by
    refine ⟨fun q => hMsa (q : ℝ≥0), fun q r hqr => ?_⟩
    exact (martingale_of_hasGoodVersion hη hMsa hMce).2 (q : ℝ≥0) (r : ℝ≥0) (by exact_mod_cast hqr)
  let D : ℚ≥0 → NullMeasurableSpace (FellerPath S) P → ℝ :=
    (fun (q : ℚ≥0) (x : NullMeasurableSpace (FellerPath S) P) => N (q : ℝ≥0) x) -
      (fun (q : ℚ≥0) (x : NullMeasurableSpace (FellerPath S) P) => M (q : ℝ≥0) x)
  have hD : Martingale D 𝓖 P.completion := hNrat.sub hMrat
  have hmax := Kallenberg.mul_measure_iSup_enorm_ge_le (P := P.completion) (𝓕 := 𝓖)
    hD.submartingale r
  have hbound : ∀ q : ℚ≥0, ∫⁻ x, ‖D q x‖ₑ ∂P.completion ≤
      eLpNorm (fun x : FellerPath S => ξ x - η x) 1 P := by
    intro q
    let ξ' : NullMeasurableSpace (FellerPath S) P → ℝ := ξ
    let η' : NullMeasurableSpace (FellerPath S) P → ℝ := η
    have hξint' : Integrable ξ' P.completion :=
      integrable_completion_of_integrable hξ.1
    have hηint' : Integrable η' P.completion :=
      integrable_completion_of_integrable hη.1
    have hsub_fun : P.completion[ξ' - η' | 𝓖 q] =ᵐ[P.completion]
        P.completion[ξ' | 𝓖 q] - P.completion[η' | 𝓖 q] :=
      condExp_sub (μ := P.completion) (m := 𝓖 q) hξint' hηint'
    have hDae : D q =ᵐ[P.completion]
        P.completion[ξ' - η' | 𝓖 q] := by
      filter_upwards [hNce (q : ℝ≥0), hMce (q : ℝ≥0), hsub_fun] with x hNx hMx hsubx
      change N (q : ℝ≥0) x - M (q : ℝ≥0) x = _
      rw [hNx, hMx]
      change P.completion[(ξ : NullMeasurableSpace (FellerPath S) P → ℝ) | 𝓖 q] x -
          P.completion[(η : NullMeasurableSpace (FellerPath S) P → ℝ) | 𝓖 q] x =
        P.completion[ξ' - η' | 𝓖 q] x
      simpa only [Pi.sub_apply] using hsubx.symm
    have hae : AEStronglyMeasurable (D q) P.completion :=
      ((hD.1 q).mono (𝓖.le q)).aestronglyMeasurable
    rw [← eLpNorm_one_eq_lintegral_enorm (μ := P.completion) hae]
    calc
      eLpNorm (D q) 1 P.completion =
          eLpNorm (P.completion[ξ' - η' | 𝓖 q]) 1 P.completion :=
        eLpNorm_congr_ae hDae
      _ ≤ eLpNorm (ξ' - η') 1 P.completion :=
        eLpNorm_condExp_le_eLpNorm _ le_rfl
      _ = eLpNorm (fun x : FellerPath S => ξ x - η x) 1 P := by
        have hg : AEStronglyMeasurable (fun x : FellerPath S => ξ x - η x) P :=
          (hξ.1.aestronglyMeasurable.sub hη.1.aestronglyMeasurable)
        have hp := measurePreserving_completion_identity P
        have hcomp : (fun x : NullMeasurableSpace (FellerPath S) P => ξ' x - η' x) =
            (fun x : FellerPath S => ξ x - η x) ∘ (fun x => x) := by
          funext x
          rfl
        change eLpNorm (fun x : NullMeasurableSpace (FellerPath S) P => ξ' x - η' x) 1 P.completion =
          eLpNorm (fun x : FellerPath S => ξ x - η x) 1 P
        rw [hcomp]
        exact eLpNorm_comp_measurePreserving hg hp
  calc
    (r : ℝ≥0∞) * P.completion {x : NullMeasurableSpace (FellerPath S) P |
        (r : ℝ≥0∞) ≤ ⨆ q : ℚ≥0, ‖D q x‖ₑ}
        ≤ 3 * ⨆ q : ℚ≥0, ∫⁻ x, ‖D q x‖ₑ ∂P.completion := hmax
    _ ≤ 3 * eLpNorm (fun x : FellerPath S => ξ x - η x) 1 P := by
      gcongr
      exact iSup_le hbound

private lemma geom_div_bound (k : ℕ) (a : ℝ≥0∞)
    (h : (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) * a ≤
      3 * (((4 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞)) :
    a ≤ 3 * (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by
  have h2 : ((2 : ℝ≥0) ^ k : ℝ≥0∞) * (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) = 1 := by
    push_cast
    rw [← mul_pow]
    rw [show (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 from ENNReal.mul_inv_cancel (by norm_num) (by simp)]
    simp
  have hbaseNN : (2 : ℝ≥0) * (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ := by
    field_simp
    norm_num
  have hbase : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have hc := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hbaseNN
    simpa only [ENNReal.coe_mul, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using hc
  have hpow : ((2 : ℝ≥0) ^ k : ℝ≥0∞) * (((4 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) =
      (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    rw [← mul_pow, hbase]
  calc
    a = 1 * a := (one_mul _).symm
    _ = (((2 : ℝ≥0) ^ k : ℝ≥0∞) * (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞)) * a := by rw [h2]
    _ = ((2 : ℝ≥0) ^ k : ℝ≥0∞) * ((((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) * a) := by
      rw [mul_assoc]
    _ ≤ ((2 : ℝ≥0) ^ k : ℝ≥0∞) * (3 * (((4 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞)) := by
      gcongr
    _ = 3 * (((2 : ℝ≥0) ^ k : ℝ≥0∞) * (((4 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞)) := by ac_rfl
    _ = 3 * (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by rw [hpow]

private lemma eventually_rat_diff_bound {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    {ξ : ℕ → FellerPath S → ℝ} (hξ : ∀ k, HasGoodVersion P (ξ k))
    (hfast : ∀ k, eLpNorm (fun x : FellerPath S => ξ (k + 1) x - ξ k x) 1 P ≤
      (((4 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞))
    {N : ℕ → ℝ≥0 → FellerPath S → ℝ}
    (hNsa : ∀ k, StronglyAdapted ((fellerFiltration S).completed P) (N k))
    (hNce : ∀ k (t : ℝ≥0), N k t =ᵐ[P.completion]
      P.completion[ξ k | (fellerFiltration S).completed P t]) :
    ∀ᵐ x ∂P, ∃ K : ℕ, ∀ k ≥ K, ∀ q : ℚ≥0,
      ‖N (k + 1) (q : ℝ≥0) x - N k (q : ℝ≥0) x‖ₑ ≤
        (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by
  let _ : IsProbabilityMeasure P.completion := ⟨by change P Set.univ = 1; exact measure_univ⟩
  let _ : IsFiniteMeasure P.completion := ⟨by change P Set.univ < ∞; simp⟩
  let Sset : ℕ → Set (FellerPath S) := fun k =>
    {x | (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) ≤
      ⨆ q : ℚ≥0, ‖N (k + 1) (q : ℝ≥0) x - N k (q : ℝ≥0) x‖ₑ}
  have hSmeasure : ∀ k, P (Sset k) ≤
      3 * (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by
    intro k
    have hbound := measure_iSup_rational_diff_le (P := P) (ξ := ξ (k + 1)) (η := ξ k)
      (hξ (k + 1)) (hξ k) (N := N (k + 1)) (M := N k)
      (hNsa (k + 1)) (hNce (k + 1)) (hNsa k) (hNce k) ((2 : ℝ≥0)⁻¹ ^ k)
    have hbound' : (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) * P (Sset k) ≤
        3 * (((4 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by
      have hb := hbound
      change (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) * P.completion (Sset k) ≤
        3 * eLpNorm (fun x : FellerPath S => ξ (k + 1) x - ξ k x) 1 P at hb
      rw [Measure.completion_apply] at hb
      refine hb.trans ?_
      gcongr
      exact hfast k
    exact geom_div_bound k (P (Sset k)) hbound'
  have hsum : ∑' k, P (Sset k) ≠ ∞ := by
    have hle : ∑' k, P (Sset k) ≤
        ∑' k, 3 * (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := ENNReal.tsum_le_tsum hSmeasure
    have hgeom : ∑' k : ℕ, (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) = 2 := by
      have hcoe : (fun k : ℕ => (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞)) =
          fun k : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ k := by
        funext k
        push_cast
        rfl
      rw [hcoe]
      exact ENNReal.tsum_geometric_two
    have hfin_ne : (∑' k : ℕ, 3 * (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := by
      rw [ENNReal.tsum_mul_left, hgeom]
      norm_num
    exact ne_top_of_le_ne_top hfin_ne hle
  have hBC := measure_limsup_atTop_eq_zero (μ := P) (s := Sset) hsum
  have hae : ∀ᵐ x ∂P, x ∉ Filter.limsup Sset atTop := by
    rw [ae_iff]
    simpa using hBC
  filter_upwards [hae] with x hx
  have hx' : ¬ (∃ᶠ k in atTop, x ∈ Sset k) := by
    rwa [mem_limsup_iff_frequently_mem] at hx
  rw [not_frequently, eventually_atTop] at hx'
  obtain ⟨K, hK⟩ := hx'
  refine ⟨K, fun k hk q => ?_⟩
  have hnot : ¬ (((2 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) ≤
      ⨆ q : ℚ≥0, ‖N (k + 1) (q : ℝ≥0) x - N k (q : ℝ≥0) x‖ₑ := hK k hk
  exact le_trans (le_iSup (fun q : ℚ≥0 =>
    ‖N (k + 1) (q : ℝ≥0) x - N k (q : ℝ≥0) x‖ₑ) q) (lt_of_not_ge hnot).le

private lemma isProbabilityMeasure_completion (P : Measure (FellerPath S)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure P.completion :=
  ⟨by change P Set.univ = 1; exact measure_univ⟩

/-- Conditioning on the completed σ-field contracts the `L¹` distance. -/
private lemma eLpNorm_condExp_completed_sub_le {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    {ξ η : FellerPath S → ℝ} (hξ : Integrable ξ P) (hη : Integrable η P) (t : ℝ≥0) :
    eLpNorm (P.completion[(ξ : NullMeasurableSpace (FellerPath S) P → ℝ) | (fellerFiltration S).completed P t] -
      P.completion[(η : NullMeasurableSpace (FellerPath S) P → ℝ) | (fellerFiltration S).completed P t]) 1 P.completion ≤
      eLpNorm (ξ - η) 1 P := by
  have hP := isProbabilityMeasure_completion P
  let ξ' : NullMeasurableSpace (FellerPath S) P → ℝ := ξ
  let η' : NullMeasurableSpace (FellerPath S) P → ℝ := η
  have h1 : eLpNorm (ξ' - η') 1 P.completion = eLpNorm (ξ - η) 1 P :=
    eLpNorm_comp_measurePreserving (hξ.sub hη).aestronglyMeasurable (measurePreserving_completion_identity P)
  rw [← h1, ← eLpNorm_congr_ae (condExp_sub (μ := P.completion) (m := (fellerFiltration S).completed P t)
    (integrable_completion_of_integrable hξ) (integrable_completion_of_integrable hη))]
  exact eLpNorm_condExp_le_eLpNorm _ le_rfl

/-- The class of variables with a good version is closed under almost sure equality. -/
private lemma HasGoodVersion.congr {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    {ξ η : FellerPath S → ℝ} (hξ : HasGoodVersion P ξ) (h : ξ =ᵐ[P] η) : HasGoodVersion P η := by
  obtain ⟨hint, N, hN, hNce, hgood⟩ := hξ
  refine ⟨hint.congr h, N, hN, fun t => (hNce t).trans ?_, hgood⟩
  exact condExp_congr_ae (μ := P.completion) h

/-- The class of variables with a good version is closed in `L¹`. -/
private lemma HasGoodVersion.of_tendsto {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    {ξ : ℕ → FellerPath S → ℝ} {η : FellerPath S → ℝ} (hξ : ∀ k, HasGoodVersion P (ξ k)) (hη : Integrable η P)
    (hlim : Tendsto (fun k => eLpNorm (ξ k - η) 1 P) atTop (𝓝 0)) : HasGoodVersion P η := by
  have hP := isProbabilityMeasure_completion P
  have hpos : ∀ k : ℕ, (0 : ℝ≥0∞) < (((4 : ℝ≥0)⁻¹ ^ k / 2 : ℝ≥0) : ℝ≥0∞) := fun k => by
    exact_mod_cast (by positivity : (0 : ℝ≥0) < (4 : ℝ≥0)⁻¹ ^ k / 2)
  choose φ hφ using fun k => (hlim.eventually (gt_mem_nhds (hpos k))).exists
  have hξφ : ∀ k, HasGoodVersion P (ξ (φ k)) := fun k => hξ (φ k)
  have hfast : ∀ k, eLpNorm (fun x : FellerPath S => ξ (φ (k + 1)) x - ξ (φ k) x) 1 P ≤
      (((4 : ℝ≥0)⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) := by
    intro k
    have he : (fun x : FellerPath S => ξ (φ (k + 1)) x - ξ (φ k) x) = (ξ (φ (k + 1)) - η) - (ξ (φ k) - η) := by
      funext x
      simp
    rw [he]
    refine (eLpNorm_sub_le le_rfl).trans ?_
    refine (add_le_add (hφ (k + 1)).le (hφ k).le).trans ?_
    rw [← ENNReal.coe_add]
    refine ENNReal.coe_le_coe.2 ?_
    have h4 : (4 : ℝ≥0)⁻¹ ^ (k + 1) ≤ (4 : ℝ≥0)⁻¹ ^ k :=
      pow_le_pow_of_le_one zero_le (inv_le_one_of_one_le₀ (by norm_num)) (Nat.le_succ k)
    calc (4 : ℝ≥0)⁻¹ ^ (k + 1) / 2 + (4 : ℝ≥0)⁻¹ ^ k / 2 ≤ (4 : ℝ≥0)⁻¹ ^ k / 2 + (4 : ℝ≥0)⁻¹ ^ k / 2 := by gcongr
      _ = (4 : ℝ≥0)⁻¹ ^ k := add_halves _
  choose hint N hNsa hNce hgood using hξφ
  have hrat := eventually_rat_diff_bound (ξ := fun k => ξ (φ k)) (fun k => hξ (φ k)) hfast hNsa hNce
  have hpath : ∀ᵐ x ∂P, (∀ t, Tendsto (fun k => N k t x) atTop (𝓝 (limUnder atTop fun k => N k t x))) ∧
      IsGoodPath x.1 (fun t => limUnder atTop fun k => N k t x) := by
    filter_upwards [hrat, ae_all_iff.2 hgood] with x ⟨K, hK⟩ hx
    refine isGoodPath_limUnder (f := fun k t => N k t x) hx (K := K) fun k hk q => ?_
    have h1 := hK k hk q
    rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, Real.norm_eq_abs] at h1
    simpa using h1
  refine ⟨hη, fun t x => limUnder atTop fun k => N k t x, fun t => ?_, fun t => ?_, hpath.mono fun x hx => hx.2⟩
  · exact @StronglyMeasurable.limUnder ℕ (FellerPath S) ℝ ((fellerFiltration S).completed P t) _ _ atTop _
      (fun k => N k t) _ _ fun k => hNsa k t
  · have h1 : TendstoInMeasure P.completion (fun k => N k t) atTop fun x => limUnder atTop fun k => N k t x :=
      tendstoInMeasure_of_tendsto_ae
        (fun k => ((hNsa k t).mono (((fellerFiltration S).completed P).le t)).aestronglyMeasurable)
        (hpath.mono fun x hx => hx.1 t)
    have h2 : TendstoInMeasure P.completion (fun k => N k t) atTop
        (P.completion[(η : NullMeasurableSpace (FellerPath S) P → ℝ) | (fellerFiltration S).completed P t]) := by
      refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
      have hz : Tendsto (fun k : ℕ => (((4 : ℝ≥0)⁻¹ ^ k / 2 : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
        rw [← ENNReal.coe_zero, ENNReal.tendsto_coe]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ≥0)⁻¹) zero_le
          (inv_lt_one_of_one_lt₀ (by norm_num))).div_const 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le) fun k => ?_
      rw [eLpNorm_congr_ae ((hNce k t).sub EventuallyEq.rfl)]
      exact (eLpNorm_condExp_completed_sub_le (hint k) hη t).trans (hφ k).le
    exact tendstoInMeasure_ae_unique h1 h2

/-- A bounded almost sure limit of variables with good versions has a good version. -/
private lemma HasGoodVersion.of_tendsto_bounded {P : Measure (FellerPath S)} [IsProbabilityMeasure P]
    {ξ : ℕ → FellerPath S → ℝ} {η : FellerPath S → ℝ} (hξ : ∀ k, HasGoodVersion P (ξ k)) {C : ℝ}
    (hC : ∀ k x, |ξ k x| ≤ C) (hlim : ∀ x, Tendsto (fun k => ξ k x) atTop (𝓝 (η x))) : HasGoodVersion P η := by
  have hmeas : AEStronglyMeasurable η P :=
    aestronglyMeasurable_of_tendsto_ae _ (fun k => (hξ k).1.aestronglyMeasurable) (ae_of_all _ hlim)
  have hη : Integrable η P := by
    refine Integrable.of_bound hmeas C (ae_of_all _ fun x => ?_)
    exact le_of_tendsto ((continuous_abs.tendsto _).comp (hlim x)) (Eventually.of_forall fun k => hC k x)
  refine HasGoodVersion.of_tendsto hξ hη ?_
  have h := tendsto_lintegral_norm_of_dominated_convergence (μ := P) (F := ξ) (f := η) (bound := fun _ => C)
    (fun k => (hξ k).1.aestronglyMeasurable) (integrable_const C).hasFiniteIntegral
    (fun k => ae_of_all _ (hC k)) (ae_of_all _ hlim)
  refine h.congr fun k => ?_
  rw [eLpNorm_one_eq_lintegral_enorm ((hξ k).1.sub hη).aestronglyMeasurable]
  simp only [ofReal_norm, Pi.sub_apply]

/-- A martingale for the filtration of the canonical process is a martingale for the completed
filtration. -/
private lemma martingale_completed {P : Measure (FellerPath S)} [IsProbabilityMeasure P] {N : ℝ≥0 → FellerPath S → ℝ}
    (hN : Martingale N (fellerFiltration S) P) :
    Martingale (m0 := (inferInstance : MeasurableSpace (NullMeasurableSpace (FellerPath S) P)))
      N (completedFellerFiltration P) P.completion := by
  refine ⟨fun t => (hN.1 t).mono (P.le_completionWithin (fellerFiltration S t) ((fellerFiltration S).le t)), fun s t hst => ?_⟩
  exact (condExp_completed_ae_eq_of_uncompleted (hN.1 s) (hN.integrable s) (hN.integrable t) (hN.2 s t hst).symm).symm

end GoodVersion

section Jumps

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The indicator of a closed set of the compactified space is a bounded limit of continuous
functions. -/
private lemma exists_seq_tendsto_indicator {F : Set (OnePoint S)} (hF : IsClosed F) :
    ∃ g : ℕ → C₀(OnePoint S, ℝ), (∀ n z, |g n z| ≤ 1) ∧
      ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (F.indicator (fun _ => (1 : ℝ)) z)) := by
  have hpol : PolishSpace (OnePoint S) := polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  refine ⟨fun n => ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
    ⟨fun z => ((hF.apprSeq n z : ℝ≥0) : ℝ), NNReal.continuous_coe.comp (hF.apprSeq n).continuous⟩, fun n z => ?_, fun z => ?_⟩
  · change |((hF.apprSeq n z : ℝ≥0) : ℝ)| ≤ 1
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n z
  · have h := (NNReal.continuous_coe.tendsto _).comp (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hF) z)
    have he : F.indicator (fun _ => (1 : ℝ)) z = ((F.indicator (fun _ => (1 : ℝ≥0)) z : ℝ≥0) : ℝ) := by
      by_cases hz : z ∈ F <;> simp [hz]
    rw [he]
    exact h

/-- The indicator of a cylinder box with closed sides has a good version. -/
private lemma hasGoodVersion_indicator_box (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    (J : Finset ℝ≥0) {F : ℝ≥0 → Set (OnePoint S)} (hF : ∀ t, IsClosed (F t)) :
    HasGoodVersion (ν.bind Q)
      ({x : FellerPath S | ∀ t ∈ J, x.1 t ∈ F t}.indicator fun _ => (1 : ℝ)) := by
  have hprob : IsProbabilityMeasure (ν.bind Q) := (isFellerProcess_canonical hQ ν).1
  choose g hg1 hglim using fun t => exists_seq_tendsto_indicator (hF t)
  let L : ℕ → List (ℝ≥0 × C₀(OnePoint S, ℝ)) := fun n => J.sort.map fun t => (t, g t n)
  have hL : ∀ n x, cylinderVariable (L n) x = ∏ t ∈ J, g t n (x.1 t) := fun n x =>
    cylinderVariable_sort J (fun t => g t n) x
  refine HasGoodVersion.of_tendsto_bounded (ξ := fun n => cylinderVariable (L n)) (C := 1) (fun n => ?_)
    (fun n x => ?_) fun x => ?_
  · refine cylinder_hasGoodVersion hQ ν (L n) ?_
    exact List.pairwise_map.2 (Finset.sortedLT_sort J).pairwise
  · rw [hL, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun t _ => hg1 t n _
  · simp only [hL]
    have h := tendsto_finsetProd J fun t _ => hglim t (x.1 t)
    convert h using 2
    by_cases hx : ∀ t ∈ J, x.1 t ∈ F t
    · rw [Set.indicator_of_mem (show x ∈ {x : FellerPath S | ∀ t ∈ J, x.1 t ∈ F t} from hx)]
      exact (Finset.prod_eq_one fun t ht => Set.indicator_of_mem (hx t ht) _).symm
    · rw [Set.indicator_of_notMem (show x ∉ {x : FellerPath S | ∀ t ∈ J, x.1 t ∈ F t} from hx)]
      push Not at hx
      obtain ⟨t, ht, hxt⟩ := hx
      exact (Finset.prod_eq_zero ht (Set.indicator_of_notMem hxt _)).symm

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- The σ-field of the canonical space is generated by the cylinder boxes with closed sides. -/
private lemma measurableSpace_eq_generateFrom_box :
    (inferInstance : MeasurableSpace (FellerPath S)) = MeasurableSpace.generateFrom
      {A | ∃ (J : Finset ℝ≥0) (F : ℝ≥0 → Set (OnePoint S)), (∀ t, IsClosed (F t)) ∧
        A = {x : FellerPath S | ∀ t ∈ J, x.1 t ∈ F t}} := by
  apply le_antisymm
  · change MeasurableSpace.comap Subtype.val (MeasurableSpace.pi) ≤ _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun t => ?_
    rw [MeasurableSpace.comap_comp, BorelSpace.measurable_eq (α := OnePoint S), borel_eq_generateFrom_isClosed,
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨F, hF, rfl⟩
    refine ⟨{t}, fun _ => F, fun _ => hF, ?_⟩
    ext x
    simp
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨J, F, hF, rfl⟩
    have he : {x : FellerPath S | ∀ t ∈ J, x.1 t ∈ F t} = ⋂ t ∈ J, (fun x : FellerPath S => x.1 t) ⁻¹' F t := by
      ext x
      simp
    rw [he]
    exact Finset.measurableSet_biInter J fun t _ => measurable_fellerPath_eval t (hF t).measurableSet

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] in
private lemma isPiSystem_box : IsPiSystem
    {A | ∃ (J : Finset ℝ≥0) (F : ℝ≥0 → Set (OnePoint S)), (∀ t, IsClosed (F t)) ∧
      A = {x : FellerPath S | ∀ t ∈ J, x.1 t ∈ F t}} := by
  classical
  rintro _ ⟨J, F, hF, rfl⟩ _ ⟨J', F', hF', rfl⟩ -
  refine ⟨J ∪ J', fun t => (if t ∈ J then F t else Set.univ) ∩ (if t ∈ J' then F' t else Set.univ), fun t => ?_, ?_⟩
  · refine IsClosed.inter ?_ ?_
    · split_ifs
      exacts [hF t, isClosed_univ]
    · split_ifs
      exacts [hF' t, isClosed_univ]
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ t -
      constructor
      · split_ifs with h
        exacts [h1 t h, Set.mem_univ _]
      · split_ifs with h
        exacts [h2 t h, Set.mem_univ _]
    · intro h
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · simpa [ht] using (h t (.inl ht)).1
      · simpa [ht] using (h t (.inr ht)).2

/-- The indicator of every event of the canonical space has a good version. -/
private lemma hasGoodVersion_indicator (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {A : Set (FellerPath S)} (hA : MeasurableSet A) :
    HasGoodVersion (ν.bind Q) (A.indicator fun _ => (1 : ℝ)) := by
  have hprob : IsProbabilityMeasure (ν.bind Q) := (isFellerProcess_canonical hQ ν).1
  refine MeasurableSpace.induction_on_inter (C := fun A _ => HasGoodVersion (ν.bind Q) (A.indicator fun _ => (1 : ℝ)))
    measurableSpace_eq_generateFrom_box isPiSystem_box ?_ ?_ ?_ ?_ A hA
  · simpa using HasGoodVersion.const (P := ν.bind Q) 0
  · rintro _ ⟨J, F, hF, rfl⟩
    exact hasGoodVersion_indicator_box hQ ν J hF
  · intro A _ ih
    have h := (HasGoodVersion.const (P := ν.bind Q) 1).sub ih
    convert h using 1
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  · intro f hdisj _ ih
    have hsum : ∀ n : ℕ, HasGoodVersion (ν.bind Q) ((⋃ i ∈ Finset.range n, f i).indicator fun _ => (1 : ℝ)) := by
      intro n
      induction n with
      | zero => simpa using HasGoodVersion.const (P := ν.bind Q) 0
      | succ n ihn =>
        have h := ihn.add (ih n)
        convert h using 1
        funext x
        have hd : Disjoint (⋃ i ∈ Finset.range n, f i) (f n) := by
          simp only [Set.disjoint_iUnion_left]
          exact fun i hi => hdisj (Finset.mem_range.1 hi).ne
        have hu : (⋃ i ∈ Finset.range (n + 1), f i) = (⋃ i ∈ Finset.range n, f i) ∪ f n := by
          rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm]
        rw [hu, Set.indicator_union_of_disjoint hd]
    refine HasGoodVersion.of_tendsto_bounded hsum (C := 1) (fun n x => ?_) fun x => ?_
    · by_cases hx : x ∈ ⋃ i ∈ Finset.range n, f i
      · rw [Set.indicator_of_mem hx, abs_one]
      · rw [Set.indicator_of_notMem hx, abs_zero]
        exact zero_le_one
    · exact ((tendsto_indicator_biUnion_finset _ _ x).comp tendsto_finset_range).mono_right (pure_le_nhds _)

/-- For every integrable variable `ξ` on the canonical space, the martingale `E[ξ | 𝓕_t]` has a
version with càdlàg paths which jump only when the canonical process jumps. -/
private lemma hasGoodVersion_of_integrable (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {ξ : FellerPath S → ℝ} (hξ : Integrable ξ (ν.bind Q)) : HasGoodVersion (ν.bind Q) ξ := by
  have hprob : IsProbabilityMeasure (ν.bind Q) := (isFellerProcess_canonical hQ ν).1
  refine Integrable.induction (HasGoodVersion (ν.bind Q)) (fun c A hA _ => ?_) (fun f g _ _ _ hf hg => hf.add hg) ?_
    (fun f g hfg _ hf => hf.congr hfg) hξ
  · convert (hasGoodVersion_indicator hQ ν hA).smul c using 1
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  · refine IsSeqClosed.isClosed fun f g hf hfg => ?_
    exact HasGoodVersion.of_tendsto hf (L1.integrable_coeFn g) ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hfg)

/-- Step for [kallenberg2021], Theorem 17.20: for every integrable variable `ξ` on the canonical
space, the martingale `E[ξ | 𝓕_t]`, for the completed filtration, has an adapted version whose paths
are almost surely càdlàg and jump only when the canonical process jumps. -/
theorem exists_ae_isGoodPath_condExp (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {ξ : FellerPath S → ℝ} (hξ : Integrable ξ (ν.bind Q)) :
    ∃ N : ℝ≥0 → FellerPath S → ℝ, StronglyAdapted (completedFellerFiltration (ν.bind Q)) N ∧
      (∀ t, N t =ᵐ[(ν.bind Q).completion] (ν.bind Q).completion[ξ | completedFellerFiltration (ν.bind Q) t]) ∧
      ∀ᵐ x ∂ν.bind Q, IsGoodPath x.1 fun t ↦ N t x :=
  (hasGoodVersion_of_integrable hQ ν hξ).2

/-- An almost surely right-continuous martingale for the completed filtration of the canonical
process is good. -/
private lemma ae_isGoodPath_of_martingale (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {N : ℝ≥0 → FellerPath S → ℝ}
    (hN : Martingale (m0 := (inferInstance : MeasurableSpace (NullMeasurableSpace (FellerPath S) (ν.bind Q))))
      N (completedFellerFiltration (ν.bind Q)) (ν.bind Q).completion)
    (hrc : ∀ᵐ x ∂ν.bind Q, IsRightContinuous fun t => N t x) :
    ∀ᵐ x ∂ν.bind Q, IsGoodPath x.1 fun t => N t x := by
  have hprob : IsProbabilityMeasure (ν.bind Q) := (isFellerProcess_canonical hQ ν).1
  have hint : ∀ n : ℕ, Integrable (N n) (ν.bind Q) := by
    intro n
    have h1 : AEMeasurable (N n) (ν.bind Q) :=
      NullMeasurable.aemeasurable (((hN.1 n).mono ((completedFellerFiltration (ν.bind Q)).le n)).measurable)
    exact ((measurePreserving_completion_identity (ν.bind Q)).integrable_comp h1.aestronglyMeasurable).1 (hN.integrable n)
  choose _ M hMsa hMce hMgood using fun n : ℕ => hasGoodVersion_of_integrable hQ ν (hint n)
  have hall : ∀ᵐ x ∂ν.bind Q, ∀ (n : ℕ) (q : ℚ≥0), (q : ℝ≥0) ≤ n → N q x = M n q x := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ≥0) ≤ n
    · filter_upwards [hMce n q, hN.2 q n hq] with x h1 h2 _
      exact h2.symm.trans h1.symm
    · exact ae_of_all _ fun x h => absurd h hq
  filter_upwards [hall, hrc, ae_all_iff.2 hMgood] with x hx hxrc hxgood
  refine isGoodPath_of_forall_eventuallyEq fun t => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt t
  refine ⟨fun s => M n s x, hxgood n, ?_⟩
  filter_upwards [Iio_mem_nhds hn] with s hs
  exact eq_of_forall_rat_lt hxrc (hxgood n).1.isRightContinuous (hx n) hs

/-- [kallenberg2021], Theorem 17.20: almost surely, a right-continuous local martingale for the
completed filtration of the canonical Feller process has left limits, and it jumps only when the
process jumps. -/
theorem ae_leftLim_ne_of_pathJump_ne_zero (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {M : ℝ≥0 → FellerPath S → ℝ}
    (hM : IsLocalMartingale (Ω := NullMeasurableSpace (FellerPath S) (ν.bind Q)) (completedFellerFiltration (ν.bind Q))
      (ν.bind Q).completion M)
    (hrc : ∀ᵐ x ∂ν.bind Q, IsRightContinuous fun t ↦ M t x) :
    ∀ᵐ x ∂ν.bind Q, (IsCadlag fun t ↦ M t x) ∧
      ∀ t, pathJump (fun s ↦ M s x) t ≠ 0 → Function.leftLim x.1 t ≠ x.1 t := by
  obtain ⟨-, τ, hτ, hmart⟩ := hM
  have hgood : ∀ n, ∀ᵐ x ∂ν.bind Q, IsGoodPath x.1 fun t => stoppedProcess M (τ n) t x - M 0 x := fun n =>
    ae_isGoodPath_of_martingale hQ ν (hmart n) (hrc.mono fun x hx =>
      (Internal.StochasticCalculus.isRightContinuous_stoppedProcess hx (τ n)).sub IsRightContinuous.const)
  have htop : ∀ᵐ x ∂ν.bind Q, Tendsto (fun n => τ n x) atTop (𝓝 ⊤) := hτ.tendsto_top
  filter_upwards [ae_all_iff.2 hgood, htop] with x hx hxtop
  refine isGoodPath_of_forall_eventuallyEq (X := x.1) (f := fun t => M t x) fun t => ?_
  obtain ⟨n, hn⟩ := (hxtop.eventually (lt_mem_nhds (WithTop.coe_lt_top (t + 1)))).exists
  refine ⟨fun s => (stoppedProcess M (τ n) s x - M 0 x) + M 0 x, (hx n).add (isGoodPath_const x.1 (M 0 x)), ?_⟩
  filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs
  rw [sub_add_cancel]
  have hs' : (s : WithTop ℝ≥0) ≤ ((t + 1 : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_le_coe.2 (le_of_lt hs)
  exact (stoppedProcess_eq_of_le (hs'.trans hn.le)).symm

/-- [kallenberg2021], Theorem 17.20, for a local martingale with respect to the uncompleted,
right-continuous filtration. -/
theorem ae_leftLim_ne_of_pathJump_ne_zero_of_uncompleted (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S))
    [IsProbabilityMeasure ν] {M : ℝ≥0 → FellerPath S → ℝ} (hM : IsLocalMartingale (fellerFiltration S) (ν.bind Q) M)
    (hrc : ∀ᵐ x ∂ν.bind Q, IsRightContinuous fun t ↦ M t x) :
    ∀ᵐ x ∂ν.bind Q, (IsCadlag fun t ↦ M t x) ∧
      ∀ t, pathJump (fun s ↦ M s x) t ≠ 0 → Function.leftLim x.1 t ≠ x.1 t := by
  have hprob : IsProbabilityMeasure (ν.bind Q) := (isFellerProcess_canonical hQ ν).1
  obtain ⟨hsa, τ, hτ, hmart⟩ := hM
  have hle : ∀ t, fellerFiltration S t ≤ completedFellerFiltration (ν.bind Q) t := fun t =>
    (ν.bind Q).le_completionWithin (fellerFiltration S t) ((fellerFiltration S).le t)
  refine ae_leftLim_ne_of_pathJump_ne_zero hQ ν ⟨fun t => (hsa t).mono (hle t), τ, ?_, fun n => martingale_completed (hmart n)⟩ hrc
  exact { isStoppingTime := fun n t => hle t _ (hτ.isStoppingTime n t)
          tendsto_top := hτ.tendsto_top
          mono := hτ.mono }

end Jumps

end Kallenberg.Internal.Feller
