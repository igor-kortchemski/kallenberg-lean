/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.CanonicalFellerProcess
public import Kallenberg.Internal.Feller.PathMeasurability
public import Kallenberg.Internal.Feller.TransitionKernels
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Markov.StrongMarkov
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.MeasureTheory.Constructions.Projective

/-! # Auxiliary results ([kallenberg2021], 17.17: the strong Markov property)

Lemmas for the proofs of the statements of `Kallenberg.Feller.StrongMarkov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-! ### Continuity in the initial state -/

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- The kernels of a Feller semigroup map continuous functions on `S ∪ {∞}` to continuous functions.
-/
private lemma continuous_integral_kernel {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} (hμ : HasFellerKernels T μ) (h : ℝ≥0)
    (f : C(OnePoint S, ℝ)) : Continuous fun z ↦ ∫ w, f w ∂μ h z := by
  refine (map_continuous (compactifiedSemigroup T h (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f))).congr fun z ↦ ?_
  exact compactifiedSemigroup_eq_transitionOp hμ h _ z

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- A finite product of continuous functions of the path at fixed times is measurable for the
filtration at a later time. -/
private lemma measurable_prod_eval {s : Finset ℝ≥0} {b : ℝ≥0} (hb : ∀ t ∈ s, t ≤ b) (f : ℝ≥0 → C(OnePoint S, ℝ)) :
    Measurable[fellerFiltration S b] fun y : FellerPath S ↦ ∏ t ∈ s, f t (y.1 t) :=
  Finset.measurable_fun_prod s fun t ht ↦
    (f t).continuous.measurable.comp ((adapted_eval t).mono ((fellerFiltration S).mono (hb t ht)) le_rfl)

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- A finite product of continuous functions on `S ∪ {∞}` is bounded by the product of the norms. -/
private lemma norm_prod_apply_le_prod_norm {ι : Type*} (s : Finset ι) (f : ι → C(OnePoint S, ℝ)) (y : ι → OnePoint S) :
    ‖∏ t ∈ s, f t (y t)‖ ≤ ∏ t ∈ s, ‖f t‖ := by
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ (f t).norm_coe_le_norm (y t)

/-- One step of the Markov property: the factor at the last time `a` is replaced by its transition
from the time `b`. -/
private lemma integral_prod_mul_eq (hQ : IsFellerFamily T Q) {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    (hμ : HasFellerKernels T μ) {s : Finset ℝ≥0} {a b : ℝ≥0} (hb : ∀ t ∈ s, t ≤ b) (hba : b ≤ a) (f : ℝ≥0 → C(OnePoint S, ℝ))
    (g : C(OnePoint S, ℝ)) (z : OnePoint S) :
    ∫ y, (∏ t ∈ s, f t (y.1 t)) * g (y.1 a) ∂Q z =
      ∫ y, (∏ t ∈ s, f t (y.1 t)) * ∫ w, g w ∂μ (a - b) (y.1 b) ∂Q z := by
  obtain ⟨hP, -, hX⟩ := isFellerProcess_canonical hQ (Measure.dirac z)
  rw [Measure.dirac_bind Q.measurable] at hP hX
  obtain ⟨μ', hμ', hk⟩ := hX.exists_kernels
  obtain rfl := (existsUnique_hasFellerKernels hQ.isFellerSemigroup).unique hμ hμ'
  have hgm : Measurable (g ∘ fun y : FellerPath S ↦ y.1 a) := g.continuous.measurable.comp (measurable_fellerPath_eval a)
  have hgi : Integrable (g ∘ fun y : FellerPath S ↦ y.1 a) (Q z) :=
    Integrable.of_bound hgm.aestronglyMeasurable ‖g‖ (ae_of_all _ fun y ↦ g.norm_coe_le_norm _)
  have h1 := condExp_stronglyMeasurable_mul_of_bound ((fellerFiltration S).le b) (measurable_prod_eval hb f).stronglyMeasurable hgi
    _ (ae_of_all _ fun y ↦ norm_prod_apply_le_prod_norm s f y.1)
  have h2 := condExp_comp_ae_eq hk hba g.continuous.measurable ⟨‖g‖, fun y ↦ g.norm_coe_le_norm y⟩
  change ∫ y, ((fun y : FellerPath S ↦ ∏ t ∈ s, f t (y.1 t)) * (g ∘ fun y : FellerPath S ↦ y.1 a)) y ∂Q z = _
  rw [← integral_condExp ((fellerFiltration S).le b)]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with y hy1 hy2
  rw [hy1, Pi.mul_apply, hy2]

/-- The expectation of a product of continuous functions of the path at the times of a finite set is
continuous in the initial state. -/
private lemma continuous_integral_prod_finset (hQ : IsFellerFamily T Q) (s : Finset ℝ≥0) :
    ∀ f : ℝ≥0 → C(OnePoint S, ℝ), Continuous fun z ↦ ∫ y, ∏ t ∈ s, f t (y.1 t) ∂Q z := by
  obtain ⟨μ, hμ, -⟩ := hQ.exists_kernels
  have hM : IsMarkovKernel Q := (isMarkovKernel_of_isFellerFamily hQ).1
  induction s using Finset.induction_on_max with
  | empty => exact fun f ↦ by simpa using continuous_const
  | insert a s hs ih =>
    intro f
    have ha : a ∉ s := fun h ↦ lt_irrefl a (hs a h)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine (continuous_integral_kernel hμ a (f a)).congr fun z ↦ ?_
      rw [← map_eval_eq_kernel hQ hμ z a, integral_map (measurable_fellerPath_eval a).aemeasurable
        (f a).continuous.measurable.aestronglyMeasurable]
      simp
    · let b := s.max' hne
      have hbs : b ∈ s := s.max'_mem hne
      let g : C(OnePoint S, ℝ) := ⟨_, continuous_integral_kernel hμ (a - b) (f a)⟩
      refine (ih (Function.update f b (f b * g))).congr fun z ↦ ?_
      have h := integral_prod_mul_eq hQ hμ (fun t ht ↦ s.le_max' t ht) (hs b hbs).le f (f a) z
      simp only [Finset.prod_insert ha]
      simp only [mul_comm (f a _)]
      rw [h]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      change ∏ t ∈ s, Function.update f b (f b * g) t (y.1 t) = (∏ t ∈ s, f t (y.1 t)) * g (y.1 b)
      rw [← Finset.mul_prod_erase s _ hbs, ← Finset.mul_prod_erase s (fun t ↦ f t (y.1 t)) hbs, Function.update_self,
        Finset.prod_congr rfl fun t ht ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)], ContinuousMap.mul_apply]
      ring

/-- Step for [kallenberg2021], Theorem 17.17: for finitely many times `t i`, in any order, and
continuous functions `f i` on `S ∪ {∞}`, the expectation of `∏ i, f i (X (t i))` under the canonical
law `P_z` is a continuous function of the initial state `z`. -/
theorem continuous_integral_prod_eval (hQ : IsFellerFamily T Q) {ι : Type*} [Fintype ι] (t : ι → ℝ≥0)
    (f : ι → C(OnePoint S, ℝ)) : Continuous fun z ↦ ∫ y, ∏ i, f i (y.1 (t i)) ∂Q z := by
  classical
  refine (continuous_integral_prod_finset hQ (Finset.univ.image t) fun u ↦ ∏ i with t i = u, f i).congr fun z ↦ ?_
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change ∏ u ∈ Finset.univ.image t, (∏ i with t i = u, f i) (y.1 u) = ∏ i, f i (y.1 (t i))
  rw [← Finset.prod_fiberwise_of_maps_to (g := t) (t := Finset.univ.image t) fun i _ ↦ Finset.mem_image_of_mem t (Finset.mem_univ i)]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [ContinuousMap.coe_prod, Finset.prod_apply]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]

/-! ### Finite measures on the space of paths -/

/-- Two finite measures on a finite power of a space are equal if they give the same integrals to
all products of bounded continuous functions of the coordinates. -/
private lemma ext_of_integral_prod {ι X : Type*} [Fintype ι] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {μ ν : Measure (ι → X)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : ι → C(X, ℝ), ∫ y, ∏ i, f i (y i) ∂μ = ∫ y, ∏ i, f i (y i) ∂ν) : μ = ν := by
  have he : Measurable fun y : ι → X ↦ (y, ()) := measurable_id.prodMk measurable_const
  have h1 : μ.map (fun y ↦ (y, ())) = ν.map fun y ↦ (y, ()) := by
    refine Measure.ext_of_integral_prod_mul_boundedContinuousFunction fun f g ↦ ?_
    have hm : Measurable fun p : (ι → X) × Unit ↦ (∏ i, f i (p.1 i)) * g p.2 :=
      (Finset.measurable_fun_prod _ fun i _ ↦
        (f i).continuous.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).mul (g.continuous.measurable.comp measurable_snd)
    rw [integral_map he.aemeasurable hm.aestronglyMeasurable, integral_map he.aemeasurable hm.aestronglyMeasurable]
    dsimp only
    rw [integral_mul_const, integral_mul_const]
    exact congrArg (· * g ()) (h fun i ↦ (f i).toContinuousMap)
  have h2 := congrArg (Measure.map Prod.fst) h1
  rw [Measure.map_map measurable_fst he, Measure.map_map measurable_fst he] at h2
  simpa [Function.comp_def] using h2

/-- Two finite measures on the space of all paths in `S ∪ {∞}` are equal if they give the same
integrals to all products of continuous functions of the path at finitely many times. -/
private lemma ext_of_integral_prod_eval {μ ν : Measure (ℝ≥0 → OnePoint S)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (I : Finset ℝ≥0) (f : I → C(OnePoint S, ℝ)), ∫ y, ∏ i, f i (y i) ∂μ = ∫ y, ∏ i, f i (y i) ∂ν) : μ = ν := by
  have hPol : PolishSpace (OnePoint S) := polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  refine IsProjectiveLimit.unique (P := fun I ↦ ν.map I.restrict) (fun I ↦ ?_) fun _ ↦ rfl
  refine ext_of_integral_prod fun f ↦ ?_
  have hm : Measurable fun y : I → OnePoint S ↦ ∏ i, f i (y i) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (f i).continuous.measurable.comp (measurable_pi_apply i)
  rw [integral_map (Finset.measurable_restrict I).aemeasurable hm.aestronglyMeasurable,
    integral_map (Finset.measurable_restrict I).aemeasurable hm.aestronglyMeasurable]
  exact h I f

/-! ### Measurability at an optional time -/

/-- The finite values of a time with values in `[0, ∞]`. -/
private lemma coe_untopD_zero {r : WithTop ℝ≥0} (hr : r ≠ ⊤) : ((r.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = r := by
  obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.1 hr
  rfl

/-- A right-continuous process with values in a metric space, measurable at each time, is jointly
measurable up to each fixed time, with respect to the σ-field at that time. -/
private lemma measurable_uncurry_of_isRightContinuous {Ω E : Type*} {m : MeasurableSpace Ω} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {f : ℝ≥0 → Ω → E} {t : ℝ≥0} (hm : ∀ s ≤ t, Measurable (f s))
    (hrc : ∀ ω, IsRightContinuous fun s ↦ f s ω) :
    Measurable fun p : Set.Iic t × Ω ↦ f p.1 p.2 := by
  have hr (ω : Ω) : IsRightContinuous fun s ↦ f (min s t) ω := fun s ↦ by
    have h1 : ContinuousWithinAt (fun s ↦ f s ω) (Set.Ici (min s t)) (min s t) := continuousWithinAt_Ioi_iff_Ici.1 (hrc ω _)
    exact ContinuousWithinAt.comp (g := fun s ↦ f s ω) (f := fun s ↦ min s t) h1
      (continuous_id.min continuous_const).continuousWithinAt fun r hr ↦ min_le_min_right t (Set.mem_Ioi.1 hr).le
  have h := Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
    (Y := fun s (p : Set.Iic t × Ω) ↦ f (min s t) p.2) (fun s ↦ (hm _ (min_le_right s t)).comp measurable_snd)
    (fun p ↦ hr p.2) (ρ := fun p ↦ (p.1 : ℝ≥0)) (measurable_subtype_coe.comp measurable_fst)
  convert h using 2 with p
  exact congrArg (f · p.2) (min_eq_left (show (p.1 : ℝ≥0) ≤ t from p.1.2)).symm

/-- The canonical process is progressive for its right-continuous filtration. -/
private lemma isProgressive_eval : IsProgressive (fellerFiltration S) fun t (x : FellerPath S) ↦ x.1 t := by
  have hPol : PolishSpace (OnePoint S) := polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  exact fun t ↦ measurable_uncurry_of_isRightContinuous (m := fellerFiltration S t)
    (fun s hs ↦ (adapted_eval s).mono ((fellerFiltration S).mono hs) le_rfl) fun x ↦ x.2.isCadlag.isRightContinuous

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace (OnePoint S)] in
/-- The event that an optional time is finite belongs to its σ-field. -/
private lemma measurableSet_ne_top {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ) :
    MeasurableSet[hτ.ambientSpace] {x | τ x ≠ ⊤} :=
  measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl

/-- For an optional time `τ`, a function of `X_τ`, taken as `0` where `τ = ∞`, is `𝓕_τ`-measurable.
-/
private lemma measurable_indicator_eval {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ)
    {q : OnePoint S → ℝ} (hq : Measurable q) :
    Measurable[hτ.ambientSpace] ({x | τ x ≠ ⊤}.indicator fun x ↦ q (x.1 ((τ x).untopD 0))) := by
  let ρ : ℕ → FellerPath S → ℝ≥0 := fun n x ↦ (min (τ x) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0
  have hρ (n : ℕ) : (fun x ↦ (ρ n x : WithTop ℝ≥0)) = fun x ↦ min (τ x) ((n : ℝ≥0) : WithTop ℝ≥0) := by
    funext x
    exact coe_untopD_zero (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))
  have hs (n : ℕ) : IsStoppingTime (fellerFiltration S) fun x ↦ (ρ n x : WithTop ℝ≥0) := by
    rw [hρ n]
    exact hτ.min (isStoppingTime_const _ _)
  have hm (n : ℕ) : Measurable[hτ.ambientSpace] fun x ↦ q (x.1 (ρ n x)) :=
    hq.comp ((measurable_eval_of_isProgressive isProgressive_eval (hs n)).mono
      (Kallenberg.Internal.Martingale.ambientSpace_mono (hs n) hτ fun x ↦ (congrFun (hρ n) x).trans_le (min_le_left _ _)) le_rfl)
  refine @measurable_of_tendsto_metrizable _ _ hτ.ambientSpace _ _ _ _ _ _
    (fun n ↦ (hm n).indicator (measurableSet_ne_top hτ)) (tendsto_pi_nhds.2 fun x ↦ ?_)
  by_cases hx : τ x = ⊤
  · simp [Set.indicator, hx]
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hx
  obtain ⟨N, hN⟩ := exists_nat_ge r
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : min (τ x) ((n : ℝ≥0) : WithTop ℝ≥0) = τ x := by
    rw [← hr]
    exact min_eq_left (WithTop.coe_le_coe.2 (hN.trans (Nat.cast_le.2 hn)))
  simp only [ρ, h1, Set.indicator]

/-! ### Limits along a decreasing sequence of random times -/

/-- Let the random times `ρ n` decrease to `τ`. For a bounded process `Φ`, right-continuous in the
time, the integral of `Φ` at the time `ρ n` over `A ∩ {ρ n < ∞}` tends to the integral of `Φ` at the
time `τ` over `A ∩ {τ < ∞}`. -/
private lemma tendsto_setIntegral_eval {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {τ : Ω → WithTop ℝ≥0}
    (hτ : Measurable τ) {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : ∀ n, Measurable (ρ n))
    (hlim : ∀ ω, Antitone (fun n ↦ ρ n ω) ∧ Tendsto (fun n ↦ ρ n ω) atTop (𝓝 (τ ω))) {A : Set Ω} (hA : MeasurableSet A)
    {Φ : ℝ≥0 → Ω → ℝ} (hΦm : ∀ n, Measurable fun ω ↦ Φ ((ρ n ω).untopD 0) ω)
    (hΦ : ∀ ω s, ContinuousWithinAt (fun s ↦ Φ s ω) (Set.Ici s) s) {C : ℝ} (hC : ∀ s ω, |Φ s ω| ≤ C) :
    Tendsto (fun n ↦ ∫ ω in A ∩ {ω | ρ n ω ≠ ⊤}, Φ ((ρ n ω).untopD 0) ω ∂P) atTop
      (𝓝 (∫ ω in A ∩ {ω | τ ω ≠ ⊤}, Φ ((τ ω).untopD 0) ω ∂P)) := by
  have hle (n : ℕ) (ω : Ω) : τ ω ≤ ρ n ω := (hlim ω).1.le_of_tendsto (hlim ω).2 n
  have hAn (n : ℕ) : MeasurableSet (A ∩ {ω | ρ n ω ≠ ⊤}) := hA.inter (hρ n (measurableSet_singleton ⊤).compl)
  have hA' : MeasurableSet (A ∩ {ω | τ ω ≠ ⊤}) := hA.inter (hτ (measurableSet_singleton ⊤).compl)
  simp only [← integral_indicator (hAn _), ← integral_indicator hA']
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ ((hΦm n).indicator (hAn n)).aestronglyMeasurable)
    (integrable_const C) (fun n ↦ ae_of_all _ fun ω ↦ (norm_indicator_le_norm_self _ _).trans (hC _ ω)) (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : τ ω = ⊤
  · have h (n : ℕ) : ρ n ω = ⊤ := top_le_iff.1 (hω ▸ hle n ω)
    simp [Set.indicator, hω, h]
  by_cases hωA : ω ∈ A
  · have hev : ∀ᶠ n in atTop, ρ n ω ≠ ⊤ := (hlim ω).2.eventually_ne hω
    have h1 : Tendsto (fun n ↦ (ρ n ω).untopD 0) atTop (𝓝[≥] ((τ ω).untopD 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(WithTop.tendsto_untopD 0 hω).comp (hlim ω).2, ?_⟩
      filter_upwards [hev] with n hn
      rw [Set.mem_Ici, ← WithTop.coe_le_coe, coe_untopD_zero hn, coe_untopD_zero hω]
      exact hle n ω
    rw [Set.indicator_of_mem (show ω ∈ A ∩ {ω | τ ω ≠ ⊤} from ⟨hωA, hω⟩)]
    refine ((hΦ ω _).tendsto.comp h1).congr' ?_
    filter_upwards [hev] with n hn
    exact (Set.indicator_of_mem (show ω ∈ A ∩ {ω | ρ n ω ≠ ⊤} from ⟨hωA, hn⟩) _).symm
  · simp [Set.indicator, hωA]

/-! ### The strong Markov property -/

/-- The mixture of a probability kernel by a finite measure is finite, and the integral of a bounded
measurable function for it is the iterated integral. -/
private lemma isFiniteMeasure_bind_and_integral_bind {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (κ : Kernel E F)
    [IsMarkovKernel κ] (m : Measure E) [IsFiniteMeasure m] :
    IsFiniteMeasure (m.bind κ) ∧ ∀ g : F → ℝ, Measurable g → ∀ C, (∀ y, ‖g y‖ ≤ C) →
      ∫ y, g y ∂m.bind κ = ∫ z, ∫ y, g y ∂κ z ∂m := by
  have hfin : IsFiniteMeasure (m.bind κ) := inferInstance
  refine ⟨hfin, fun g hg C hC ↦ ?_⟩
  have hfin' : IsFiniteMeasure ((κ ∘ₖ Kernel.const Unit m) ()) := hfin
  have hint : Integrable g ((κ ∘ₖ Kernel.const Unit m) ()) := Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  simpa only [Kernel.comp_apply, Kernel.const_apply] using Kernel.integral_comp hint

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- The canonical laws, seen on the space of all paths, form a probability kernel. -/
private lemma isMarkovKernel_map_val (hQ : IsFellerFamily T Q) : IsMarkovKernel (Q.map Subtype.val) := by
  have hM : IsMarkovKernel Q := (isMarkovKernel_of_isFellerFamily hQ).1
  exact Kernel.IsMarkovKernel.map Q measurable_subtype_coe

/-- For a measurable random time, the shifted path is a measurable map into the space of all paths.
-/
private lemma measurable_shiftPath_untopD {τ : FellerPath S → WithTop ℝ≥0} (hτ : Measurable τ) :
    Measurable fun x : FellerPath S ↦ shiftPath ((τ x).untopD 0) x.1 :=
  measurable_subtype_coe.comp (measurable_fellerPath_shift_comp (hτ.untopD 0))

/-- The events `{θ_τ X ∈ B, τ < ∞}` are measurable, for any function `σ` which names the finite
values of `τ`. -/
private lemma measurableSet_shiftPath_mem {τ : FellerPath S → WithTop ℝ≥0} (hτ : Measurable τ) {σ : FellerPath S → ℝ≥0}
    (hσ : ∀ x, τ x ≠ ⊤ → τ x = σ x) {B : Set (ℝ≥0 → OnePoint S)} (hB : MeasurableSet B) :
    MeasurableSet {x : FellerPath S | shiftPath (σ x) (fun t ↦ x.1 t) ∈ B ∧ τ x ≠ ⊤} := by
  have h : {x : FellerPath S | shiftPath (σ x) (fun t ↦ x.1 t) ∈ B ∧ τ x ≠ ⊤} =
      (fun x : FellerPath S ↦ shiftPath ((τ x).untopD 0) x.1) ⁻¹' B ∩ {x | τ x ≠ ⊤} := by
    ext x
    refine and_congr_left fun hx ↦ ?_
    rw [Set.mem_preimage, hσ x hx]
    rfl
  rw [h]
  exact (measurable_shiftPath_untopD hτ hB).inter (hτ (measurableSet_singleton ⊤).compl)

/-- The strong Markov property integrated over an event `A` of `𝓕_τ`, for a product of continuous
functions of the path at finitely many times. -/
private lemma setIntegral_prod_eval_eq (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ) {A : Set (FellerPath S)}
    (hA : MeasurableSet[hτ.ambientSpace] A) {ι : Type*} [Fintype ι] (t : ι → ℝ≥0) (f : ι → C(OnePoint S, ℝ)) :
    ∫ x in A ∩ {x | τ x ≠ ⊤}, ∏ i, f i (x.1 (t i + (τ x).untopD 0)) ∂ν.bind Q =
      ∫ x in A ∩ {x | τ x ≠ ⊤}, ∫ y, ∏ i, f i (y.1 (t i)) ∂Q (x.1 ((τ x).untopD 0)) ∂ν.bind Q := by
  obtain ⟨hP, -, hX⟩ := isFellerProcess_canonical hQ ν
  obtain ⟨μ, hμ, hk⟩ := hX.exists_kernels
  have hM : IsMarkovKernel Q := (isMarkovKernel_of_isFellerFamily hQ).1
  have hMQ := isMarkovKernel_map_val hQ
  obtain ⟨ρ, hρ, hc, hlim⟩ := exists_isStoppingTime_antitone (𝓕 := fellerFiltration S) (τ := τ) fun t _ ↦ hτ.measurableSet_lt t
  have hle (n : ℕ) (x : FellerPath S) : τ x ≤ ρ n x := (hlim x).1.le_of_tendsto (hlim x).2 n
  have hF := continuous_integral_prod_eval hQ t f
  set F : OnePoint S → ℝ := fun z ↦ ∫ y, ∏ i, f i (y.1 (t i)) ∂Q z with hFdef
  let ξ : (ℝ≥0 → OnePoint S) → ℝ := fun y ↦ ∏ i, f i (y (t i))
  have hξ : Measurable ξ :=
    Finset.measurable_fun_prod _ fun i _ ↦ (f i).continuous.measurable.comp (measurable_pi_apply (t i))
  have hξC (y : ℝ≥0 → OnePoint S) : |ξ y| ≤ ∏ i, ‖f i‖ := norm_prod_apply_le_prod_norm Finset.univ f fun i ↦ y (t i)
  have hFC (z : OnePoint S) : |F z| ≤ ∏ i, ‖f i‖ := by
    have h := norm_integral_le_of_norm_le_const (μ := Q z) (f := fun y : FellerPath S ↦ ξ y.1) (C := ∏ i, ‖f i‖)
      (ae_of_all _ fun y ↦ hξC y.1)
    rwa [probReal_univ, mul_one] at h
  have hθ (n : ℕ) := measurable_shiftPath_untopD (hρ n).measurable'
  have hn (n : ℕ) : ∫ x in A ∩ {x | ρ n x ≠ ⊤}, ξ (shiftPath ((ρ n x).untopD 0) x.1) ∂ν.bind Q =
      ∫ x in A ∩ {x | ρ n x ≠ ⊤}, F (x.1 ((ρ n x).untopD 0)) ∂ν.bind Q := by
    have hG : (hρ n).ambientSpace ≤ (inferInstance : MeasurableSpace (FellerPath S)) := fun _ h ↦ h.1
    have hs : MeasurableSet[(hρ n).ambientSpace] (A ∩ {x | ρ n x ≠ ⊤}) :=
      MeasurableSet.inter (Kallenberg.Internal.Martingale.ambientSpace_mono hτ (hρ n) (hle n) A hA) (measurableSet_ne_top (hρ n))
    have hsm := hasStrongMarkovAt_of_countable_range (Q := Q.map Subtype.val) hk (fun x ↦ by
      rw [Kernel.map_apply _ measurable_subtype_coe]
      exact isPathLaw_map_val hQ hμ x) (hρ n) (hc n)
    have hσ (x : FellerPath S) (hx : ρ n x ≠ ⊤) : ρ n x = ((ρ n x).untopD 0 : ℝ≥0) := (coe_untopD_zero hx).symm
    have h := (hsm.condExp_ae_eq hG hσ fun B hB ↦ measurableSet_shiftPath_mem (hρ n).measurable' hσ hB).1 ξ hξ ⟨_, hξC⟩
    have hint : Integrable ({x | ρ n x ≠ ⊤}.indicator fun x : FellerPath S ↦ ξ (shiftPath ((ρ n x).untopD 0) fun t ↦ x.1 t))
        (ν.bind Q) :=
      (Integrable.of_bound (hξ.comp (hθ n)).aestronglyMeasurable _ (ae_of_all _ fun x ↦ hξC _)).indicator
        (hG _ (measurableSet_ne_top (hρ n)))
    calc ∫ x in A ∩ {x | ρ n x ≠ ⊤}, ξ (shiftPath ((ρ n x).untopD 0) x.1) ∂ν.bind Q
        = ∫ x in A ∩ {x | ρ n x ≠ ⊤}, ({x | ρ n x ≠ ⊤}.indicator fun x : FellerPath S ↦
            ξ (shiftPath ((ρ n x).untopD 0) fun t ↦ x.1 t)) x ∂ν.bind Q :=
          setIntegral_congr_fun (hG _ hs) fun x hx ↦ by
            rw [Set.indicator_of_mem (show x ∈ {x | ρ n x ≠ ⊤} from hx.2)]
      _ = _ := (setIntegral_condExp hG hint hs).symm
      _ = _ := setIntegral_congr_ae (hG _ hs) (h.mono fun x hx hxA ↦ (hx hxA.2).trans (by
          rw [Kernel.map_apply _ measurable_subtype_coe,
            integral_map measurable_subtype_coe.aemeasurable hξ.aestronglyMeasurable]))
  have hrc (x : FellerPath S) (r : ℝ≥0) : ContinuousWithinAt x.1 (Set.Ici r) r :=
    continuousWithinAt_Ioi_iff_Ici.1 (x.2.isCadlag.isRightContinuous r)
  have h1 := tendsto_setIntegral_eval (P := ν.bind Q) (Φ := fun s x ↦ ∏ i, f i (x.1 (t i + s))) hτ.measurable'
    (fun n ↦ (hρ n).measurable') hlim hA.1 (fun n ↦ hξ.comp (hθ n)) (fun x s ↦ by
      refine tendsto_finsetProd _ fun i _ ↦ ((f i).continuous.tendsto _).comp ?_
      exact ContinuousWithinAt.comp (g := x.1) (f := fun s ↦ t i + s) (hrc x (t i + s))
        (continuous_const.add continuous_id).continuousWithinAt fun r hr ↦ add_le_add_right (Set.mem_Ici.1 hr) (t i))
    (fun s x ↦ norm_prod_apply_le_prod_norm Finset.univ f fun i ↦ x.1 (t i + s))
  have h2 := tendsto_setIntegral_eval (P := ν.bind Q) (Φ := fun s x ↦ F (x.1 s)) hτ.measurable'
    (fun n ↦ (hρ n).measurable') hlim hA.1
    (fun n ↦ hF.measurable.comp (measurable_fellerPath_eval_comp ((hρ n).measurable'.untopD 0)))
    (fun x s ↦ (hF.tendsto _).comp (hrc x s)) (fun s x ↦ hFC _)
  exact tendsto_nhds_unique (h1.congr hn) h2

/-- The strong Markov property on an event `A` of `𝓕_τ`, as an equality of laws on the space of all
paths: on `A ∩ {τ < ∞}`, the law of `θ_τ X` is the mixture of the canonical laws by the law of
`X_τ`. -/
private lemma map_shiftPath_eq_bind (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ) {A : Set (FellerPath S)}
    (hA : MeasurableSet[hτ.ambientSpace] A) :
    ((ν.bind Q).restrict (A ∩ {x | τ x ≠ ⊤})).map (fun x ↦ shiftPath ((τ x).untopD 0) x.1) =
      (((ν.bind Q).restrict (A ∩ {x | τ x ≠ ⊤})).map fun x ↦ x.1 ((τ x).untopD 0)).bind (Q.map Subtype.val) := by
  have hP := (isFellerProcess_canonical hQ ν).1
  have hMQ := isMarkovKernel_map_val hQ
  have hθ := measurable_shiftPath_untopD hτ.measurable'
  have hV : Measurable fun x : FellerPath S ↦ x.1 ((τ x).untopD 0) := measurable_fellerPath_eval_comp (hτ.measurable'.untopD 0)
  obtain ⟨hfin, hbind⟩ := isFiniteMeasure_bind_and_integral_bind (Q.map Subtype.val)
    (((ν.bind Q).restrict (A ∩ {x | τ x ≠ ⊤})).map fun x ↦ x.1 ((τ x).untopD 0))
  refine ext_of_integral_prod_eval fun I f ↦ ?_
  have hξ : Measurable fun y : ℝ≥0 → OnePoint S ↦ ∏ i : I, f i (y i) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (f i).continuous.measurable.comp (measurable_pi_apply (i : ℝ≥0))
  have hcomp := hbind (fun y ↦ ∏ i : I, f i (y i)) hξ (∏ i, ‖f i‖) fun y ↦ norm_prod_apply_le_prod_norm Finset.univ f fun i ↦ y i
  have hz (z : OnePoint S) : ∫ y, ∏ i : I, f i (y i) ∂(Q.map Subtype.val) z = ∫ y, ∏ i : I, f i (y.1 i) ∂Q z := by
    rw [Kernel.map_apply _ measurable_subtype_coe, integral_map measurable_subtype_coe.aemeasurable hξ.aestronglyMeasurable]
  simp only [hz] at hcomp
  rw [hcomp, integral_map hθ.aemeasurable hξ.aestronglyMeasurable, integral_map hV.aemeasurable
    (continuous_integral_prod_eval hQ (fun i : I ↦ (i : ℝ≥0)) f).measurable.aestronglyMeasurable]
  exact setIntegral_prod_eval_eq hQ ν hτ hA (fun i : I ↦ (i : ℝ≥0)) f

/-- Step for [kallenberg2021], Theorem 17.17: the canonical Feller process with initial law `ν` has
the strong Markov property at every optional time `τ` of its right-continuous, uncompleted
filtration, for the σ-field `𝓕_τ` and the canonical laws `Q`, seen on the space of all paths. -/
theorem hasStrongMarkovAt_canonical (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ) :
    HasStrongMarkovAt (fun t (x : FellerPath S) ↦ x.1 t) (Q.map Subtype.val) τ hτ.ambientSpace (ν.bind Q) := by
  intro σ B hB hσ
  have hP := (isFellerProcess_canonical hQ ν).1
  have hMQ := isMarkovKernel_map_val hQ
  have hG : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (FellerPath S)) := fun _ h ↦ h.1
  have hE := measurableSet_ne_top hτ
  have hBm := measurableSet_shiftPath_mem hτ.measurable' hσ hB
  have hV : Measurable fun x : FellerPath S ↦ x.1 ((τ x).untopD 0) := measurable_fellerPath_eval_comp (hτ.measurable'.untopD 0)
  have hq : Measurable fun z ↦ (Q.map Subtype.val z).real B := ((Q.map Subtype.val).measurable_coe hB).ennreal_toReal
  have hg := measurable_indicator_eval hτ hq
  have hgi : Integrable ({x | τ x ≠ ⊤}.indicator fun x ↦ (Q.map Subtype.val (x.1 ((τ x).untopD 0))).real B) (ν.bind Q) :=
    (Integrable.of_bound (hq.comp hV).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Function.comp_apply, Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)).indicator (hG _ hE)
  have hσ' (x : FellerPath S) (hx : τ x ≠ ⊤) : σ x = (τ x).untopD 0 := by
    rw [hσ x hx]
    rfl
  have key := ae_eq_condExp_of_forall_setIntegral_eq (μ := ν.bind Q) hG
    (f := {x : FellerPath S | shiftPath (σ x) (fun t ↦ x.1 t) ∈ B ∧ τ x ≠ ⊤}.indicator fun _ ↦ (1 : ℝ))
    (g := {x | τ x ≠ ⊤}.indicator fun x ↦ (Q.map Subtype.val (x.1 ((τ x).untopD 0))).real B)
    ((integrable_const (1 : ℝ)).indicator hBm) (fun _ _ _ ↦ hgi.integrableOn) (fun A hA _ ↦ ?_)
    hg.stronglyMeasurable.aestronglyMeasurable
  · filter_upwards [key] with x hx hne
    rw [← hx, Set.indicator_of_mem (show x ∈ {x | τ x ≠ ⊤} from hne), hσ' x hne]
  · have h := congrArg (fun m ↦ m.real B) (map_shiftPath_eq_bind hQ ν hτ hA)
    have hset : (fun x : FellerPath S ↦ shiftPath ((τ x).untopD 0) x.1) ⁻¹' B ∩ (A ∩ {x | τ x ≠ ⊤}) =
        {x : FellerPath S | shiftPath (σ x) (fun t ↦ x.1 t) ∈ B ∧ τ x ≠ ⊤} ∩ A := by
      ext x
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨?_, h3⟩, h2⟩
        rw [hσ' x h3]
        exact h1
      · rintro ⟨⟨h1, h3⟩, h2⟩
        rw [hσ' x h3] at h1
        exact ⟨h1, h2, h3⟩
    have hθ := measurable_shiftPath_untopD hτ.measurable'
    simp only [measureReal_def] at h
    rw [Measure.map_apply hθ hB, Measure.restrict_apply (hθ hB), hset, Measure.bind_apply hB (Kernel.aemeasurable _),
      lintegral_map ((Q.map Subtype.val).measurable_coe hB) hV] at h
    rw [setIntegral_indicator (hG _ hE), integral_indicator_const _ hBm, measureReal_restrict_apply hBm, smul_eq_mul, mul_one,
      measureReal_def, h]
    exact integral_toReal ((Q.map Subtype.val).measurable_coe hB |>.comp hV).aemeasurable
      (ae_of_all _ fun x ↦ measure_lt_top _ _)

/-- [kallenberg2021], Theorem 17.17 (Dynkin and Yushkevich, Blumenthal): let `X` be the canonical
Feller process with initial law `ν`, `τ` an optional time for the right-continuous, uncompleted
filtration `𝓕`, and `ξ` a random variable on the canonical space with values in `[0, ∞]`. Then
`E_ν(ξ ∘ θ_τ | 𝓕_τ) = E_{X_τ} ξ` almost surely on `{τ < ∞}`. Both sides may be infinite. The
function `σ` names the finite values of `τ`, and `ξ ∘ θ_τ` is replaced by `0` where `τ = ∞`. -/
theorem condLExp_comp_fellerShift_ae_eq (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ) {σ : FellerPath S → ℝ≥0}
    (hσ : ∀ x, τ x ≠ ⊤ → τ x = σ x) {ξ : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ) :
    ∀ᵐ x ∂ν.bind Q, τ x ≠ ⊤ →
      ((ν.bind Q)⁻[{x | τ x ≠ ⊤}.indicator fun x ↦ ξ (x.shift (σ x)) | hτ.ambientSpace]) x = ∫⁻ y, ξ y ∂Q (x.1 (σ x)) := by
  have hP := (isFellerProcess_canonical hQ ν).1
  have hMQ := isMarkovKernel_map_val hQ
  have hG : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (FellerPath S)) := fun _ h ↦ h.1
  obtain ⟨ξ', hξ', rfl⟩ := Measurable.exists_eq_measurable_comp (f := Subtype.val) hξ
  have h := ((hasStrongMarkovAt_canonical hQ ν hτ).condExp_ae_eq hG hσ
    fun B hB ↦ measurableSet_shiftPath_mem hτ.measurable' hσ hB).2 ξ' hξ'
  filter_upwards [h] with x hx hne
  refine (hx hne).trans ?_
  rw [Kernel.map_apply _ measurable_subtype_coe, lintegral_map hξ' measurable_subtype_coe]
  rfl

/-- [kallenberg2021], Theorem 17.17, for a bounded real random variable `ξ`, with the usual
conditional expectation. -/
theorem condExp_comp_fellerShift_ae_eq (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ) {σ : FellerPath S → ℝ≥0}
    (hσ : ∀ x, τ x ≠ ⊤ → τ x = σ x) {ξ : FellerPath S → ℝ} (hξ : Measurable ξ) (hbdd : ∃ C, ∀ x, |ξ x| ≤ C) :
    ∀ᵐ x ∂ν.bind Q, τ x ≠ ⊤ →
      ((ν.bind Q)[{x | τ x ≠ ⊤}.indicator fun x ↦ ξ (x.shift (σ x)) | hτ.ambientSpace]) x = ∫ y, ξ y ∂Q (x.1 (σ x)) := by
  have hP := (isFellerProcess_canonical hQ ν).1
  have hMQ := isMarkovKernel_map_val hQ
  have hG : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (FellerPath S)) := fun _ h ↦ h.1
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨ξ₀, hξ₀, hξξ₀⟩ := Measurable.exists_eq_measurable_comp (f := Subtype.val) hξ
  obtain ⟨ξ', hξ', hC', rfl⟩ : ∃ ξ' : (ℝ≥0 → OnePoint S) → ℝ, Measurable ξ' ∧ (∀ y, |ξ' y| ≤ |C|) ∧ ξ = ξ' ∘ Subtype.val := by
    refine ⟨fun y ↦ max (-|C|) (min |C| (ξ₀ y)), measurable_const.max (measurable_const.min hξ₀), fun y ↦ ?_, ?_⟩
    · exact abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg C)) (min_le_left _ _)⟩
    · funext x
      have h := abs_le.1 ((hC x).trans (le_abs_self C))
      have h0 : ξ₀ x.1 = ξ x := (congrFun hξξ₀ x).symm
      simp only [Function.comp_apply, h0, min_eq_right h.2, max_eq_right h.1]
  have h := ((hasStrongMarkovAt_canonical hQ ν hτ).condExp_ae_eq hG hσ
    fun B hB ↦ measurableSet_shiftPath_mem hτ.measurable' hσ hB).1 ξ' hξ' ⟨_, hC'⟩
  filter_upwards [h] with x hx hne
  refine (hx hne).trans ?_
  rw [Kernel.map_apply _ measurable_subtype_coe, integral_map measurable_subtype_coe.aemeasurable hξ'.aestronglyMeasurable]
  rfl

end Kallenberg.Internal.Feller
