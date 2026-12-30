/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.SmallBallApproximation
public import Kallenberg.Internal.PotentialTheory.SuperharmonicLaplacian
public import Kallenberg.Internal.PotentialTheory.ExcessiveLowerSemicontinuity
public import Kallenberg.Internal.PotentialTheory.KilledDensitySymmetry
public import Kallenberg.Internal.PotentialTheory.UniformSphereExit
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Martingale.ContinuousTime
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Auxiliary results: Doob's theorem: excessive means super-harmonic and lower semicontinuous

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.SuperharmonicFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The inner domains are antitone in the parameter. -/
private lemma innerDomain_anti {E : Type*} [PseudoMetricSpace E] {D : Set E} {a b : ℝ} (hab : a ≤ b) :
    innerDomain D b ⊆ innerDomain D a := by
  intro x hx
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hx

/-- For `d ≥ 1` and `x ∈ D`, the killed transition of a bounded truncation of a super-harmonic lower
semicontinuous function at an inner domain is at most the truncation. -/
private lemma killedTransitionENNReal_innerDomain_le {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsSuperharmonicOn f D)
    (hlsc : LowerSemicontinuousOn f D)
    (k m : ℕ) {t : ℝ≥0} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ innerDomain D (1 / ((m : ℝ) + 1))) :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
        (domainExitTime (innerDomain D (1 / ((m : ℝ) + 1)))) t (truncatedENNReal D f k) x ≤
      truncatedENNReal D f k x := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : ℝ := 1 / ((m : ℝ) + 1)
  have hc : 0 < c := by positivity
  let Dm : Set E := innerDomain D c
  have hDm : IsOpen Dm := isOpen_innerDomain D c
  have hDm_sub : Dm ⊆ D := fun y hy ↦ mem_of_mem_innerDomain hc hy
  -- the small-ball spherical mean inequality
  have hmean : ∀ y r, 0 < r → r < (1 : ℝ) → Metric.closedBall y r ⊆ D →
      ∫⁻ z, f z ∂sphereUniform y r ≤ f y := fun y r hr _ hball ↦ hf.lintegral_le y r hr hball
  have hmg : ∀ y, 0 < y → y < (1 : ℝ) → ∀ {z : E}, z ∈ innerDomain D y →
      Laplacian.laplacian (mollify (truncatedReal D f k) y) z ≤ 0 := by
    intro y hy _ z hz
    exact laplacian_mollify_truncatedReal_nonpos hQ hD hlsc one_pos hmean k hy hz
  have hc_le_one : c ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg m)
  let a : ℕ → ℝ := fun n ↦ (c / 2) * (1 / ((n : ℝ) + 1))
  have ha : ∀ n, 0 < a n := fun n ↦ mul_pos (half_pos hc) (by positivity)
  have hac : ∀ n, a n < c := by
    intro n
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    calc a n = (c / 2) * (1 / ((n : ℝ) + 1)) := rfl
      _ ≤ (c / 2) * 1 := by gcongr
      _ = c / 2 := mul_one _
      _ < c := half_lt_self hc
  have hac_le : ∀ n, a n ≤ c := fun n ↦ (hac n).le
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (c / 2)
    simpa only [a, mul_zero] using ht
  have hinner : ∀ n, Dm ⊆ innerDomain D (a n) := fun n ↦ innerDomain_anti (hac_le n)
  have hgInt : LocallyIntegrable (truncatedReal D f k) volume :=
    locallyIntegrable_of_measurable_abs_bound (measurable_truncatedReal hD hlsc k) abs_truncatedReal_le
  -- each mollification satisfies the required semigroup bound
  have hstep (n : ℕ) : ∀ y ∈ Dm,
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime Dm) t
          (fun z ↦ ENNReal.ofReal (mollify (truncatedReal D f k) (a n) z)) y ≤
        ENNReal.ofReal (mollify (truncatedReal D f k) (a n) y) := by
    intro y hy
    have hsmooth : ContDiffOn ℝ 2 (mollify (truncatedReal D f k) (a n)) Dm :=
      ((contDiff_mollify hgInt (ha n)).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffOn
    have hΔ : ∀ z ∈ Dm, Laplacian.laplacian (mollify (truncatedReal D f k) (a n)) z ≤ 0 :=
      fun z hz ↦ hmg (a n) (ha n) ((hac n).trans_le hc_le_one) (hinner n hz)
    exact killedTransitionENNReal_ofReal_le_of_laplacian_nonpos hQ hDm hsmooth
      (fun z _ ↦ mollify_nonneg truncatedReal_nonneg (ha n) z) hΔ t y hy
  -- replace `truncatedENNReal` by `ENNReal.ofReal ∘ truncatedReal` on the event `t < ζ_{Dm}`
  have hS : MeasurableSet {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime Dm ω} :=
    (measurable_domainExitTime hDm) measurableSet_Ioi
  have hcongr : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime Dm) t
        (truncatedENNReal D f k) x =
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime Dm) t
        (fun z ↦ ENNReal.ofReal (truncatedReal D f k z)) x := by
    apply lintegral_congr
    intro ω
    exact (ENNReal.ofReal_toReal (truncatedENNReal_ne_top (ω.1 t))).symm
  -- Fatou for `h → 0`
  have hlim : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime Dm) t
        (fun z ↦ ENNReal.ofReal (truncatedReal D f k z)) x ≤
      truncatedENNReal D f k x := by
    have hpoint : ∀ᵐ ω ∂((Q x).restrict {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime Dm ω}),
        ENNReal.ofReal (truncatedReal D f k (ω.1 t)) ≤
          liminf (fun n ↦ ENNReal.ofReal (mollify (truncatedReal D f k) (a n) (ω.1 t))) atTop := by
      filter_upwards [ae_restrict_mem hS,
        ae_restrict_of_ae ((Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x)] with ω hω hω0
      have hmem : ω.1 t ∈ Dm := domainExitTime_mem_of_lt ω ht hω
      exact ofReal_truncatedReal_le_liminf_mollify hD hlsc k (hDm_sub hmem) ha ha0
    have hFatou := lintegral_liminf_le (μ := (Q x).restrict {ω : ContinuousPath E |
        (t : WithTop ℝ≥0) < domainExitTime Dm ω}) (u := atTop)
      (f := fun (n : ℕ) (ω : ContinuousPath E) ↦
        ENNReal.ofReal (mollify (truncatedReal D f k) (a n) (ω.1 t)))
      (fun n ↦ (((contDiff_mollify hgInt (ha n)).continuous.measurable.comp
        (Internal.LocalTime.measurable_continuousPath_eval t)).ennreal_ofReal))
    have hbound (n : ℕ) : ∫⁻ ω in {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime Dm ω},
        ENNReal.ofReal (mollify (truncatedReal D f k) (a n) (ω.1 t)) ∂Q x ≤ truncatedENNReal D f k x := by
      have h1 := hstep n x hx
      have h2 : ENNReal.ofReal (mollify (truncatedReal D f k) (a n) x) ≤ truncatedENNReal D f k x := by
        have hm := mollify_truncatedReal_le hD hlsc hmean k (ha n) (by linarith [hac n]) (hinner n hx)
        rw [← ENNReal.ofReal_toReal (truncatedENNReal_ne_top x)]
        exact ENNReal.ofReal_le_ofReal hm
      exact h1.trans h2
    calc ∫⁻ ω in {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime Dm ω},
          ENNReal.ofReal (truncatedReal D f k (ω.1 t)) ∂Q x
        ≤ ∫⁻ ω in {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime Dm ω},
            liminf (fun n ↦ ENNReal.ofReal (mollify (truncatedReal D f k) (a n) (ω.1 t))) atTop ∂Q x :=
          lintegral_mono_ae hpoint
      _ ≤ liminf (fun n ↦ ∫⁻ ω in {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime Dm ω},
              ENNReal.ofReal (mollify (truncatedReal D f k) (a n) (ω.1 t)) ∂Q x) atTop := hFatou
      _ ≤ truncatedENNReal D f k x :=
          liminf_le_of_frequently_le (Filter.Eventually.of_forall hbound).frequently
  exact hcongr.le.trans hlim

/-- For `d ≥ 1`, a super-harmonic lower semicontinuous function is bounded by its value under the
killed transition on the open set. -/
private lemma killedTransitionENNReal_le_of_isSuperharmonicOn {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsSuperharmonicOn f D)
    (hlsc : LowerSemicontinuousOn f D)
    {t : ℝ≥0} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x ≤ f x := by
  let E := EuclideanSpace ℝ (Fin d)
  let Dm : ℕ → Set E := fun m ↦ innerDomain D (1 / ((m : ℝ) + 1))
  have hDm_open : ∀ m, IsOpen (Dm m) := fun m ↦ isOpen_innerDomain D _
  have hDm_sub : ∀ m, Dm m ⊆ D := fun m ↦
    fun y hy ↦ mem_of_mem_innerDomain (by positivity) hy
  have hDm_mono : ∀ m, Dm m ⊆ Dm (m + 1) := by
    intro m
    apply innerDomain_anti
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (1 : ℝ) / ((m : ℝ) + 1 + 1) ≤ 1 / ((m : ℝ) + 1) := by
      apply one_div_le_one_div_of_le h1
      linarith
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h2
  have hDm_mono_le : ∀ {m m' : ℕ}, m ≤ m' → Dm m ⊆ Dm m' := by
    intro m m' hmm
    induction hmm with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans (hDm_mono _)
  have hDm_union : (⋃ m, Dm m) = D := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset hDm_sub
    · intro y hy
      have hyc : y ∉ closure Dᶜ := by
        rw [hD.isClosed_compl.closure_eq]
        exact Set.notMem_compl_iff.2 hy
      obtain ⟨ε, hε, hεy⟩ := Metric.exists_real_pos_lt_infEDist_of_notMem_closure hyc
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      refine Set.mem_iUnion.2 ⟨m, ?_⟩
      rw [div_lt_iff₀ hε] at hm
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlt : 1 / ((m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hpos]
        nlinarith
      exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hε).2 hlt) hεy
  obtain ⟨M, hxM⟩ := Set.mem_iUnion.1 (by rw [hDm_union]; exact hx)
  -- fix `k` and pass `m → ∞`
  have hk : ∀ k : ℕ, killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
      (truncatedENNReal D f k) x ≤ f x := by
    intro k
    have hstep (m : ℕ) : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime (Dm m)) t
        (truncatedENNReal D f k) x ≤ truncatedENNReal D f k x := by
      by_cases hmM : M ≤ m
      · exact killedTransitionENNReal_innerDomain_le hQ hD hf hlsc k m ht (hDm_mono_le hmM hxM)
      · have hmM' : m ≤ M := le_of_not_ge hmM
        have h1 := killedTransitionENNReal_innerDomain_le hQ hD hf hlsc k M ht hxM
        refine le_trans ?_ h1
        apply lintegral_mono_set
        intro ω hω
        exact lt_of_lt_of_le hω (domainExitTime_le_of_subset (hDm_mono_le hmM') ω)
    have hcongr : ({ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime D ω} : Set _)
        =ᵐ[Q x] (⋃ m, {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime (Dm m) ω}) := by
      filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω0
      have hω0' : ω.1 0 ∈ D := by rw [hω0]; exact hx
      ext
      simp only [Set.mem_iUnion]
      exact lt_domainExitTime_iff_exists_of_increasing hD hDm_open hDm_mono hDm_union hω0' t
    have hmeas : ∀ m, MeasurableSet {ω : ContinuousPath E |
        (t : WithTop ℝ≥0) < domainExitTime (Dm m) ω} := fun m ↦
      (measurable_domainExitTime (hDm_open m)) measurableSet_Ioi
    have hdir : Directed (· ⊆ ·) fun m ↦ {ω : ContinuousPath E |
        (t : WithTop ℝ≥0) < domainExitTime (Dm m) ω} := by
      intro i j
      refine ⟨max i j, ?_, ?_⟩
      · intro ω hω
        exact lt_of_lt_of_le hω (domainExitTime_le_of_subset (hDm_mono_le (le_max_left i j)) ω)
      · intro ω hω
        exact lt_of_lt_of_le hω (domainExitTime_le_of_subset (hDm_mono_le (le_max_right i j)) ω)
    calc killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
          (truncatedENNReal D f k) x
        = ∫⁻ ω in ({ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime D ω} : Set _),
            truncatedENNReal D f k (ω.1 t) ∂Q x := rfl
      _ = ∫⁻ ω in (⋃ m, {ω : ContinuousPath E |
              (t : WithTop ℝ≥0) < domainExitTime (Dm m) ω}),
            truncatedENNReal D f k (ω.1 t) ∂Q x := by
          rw [Measure.restrict_congr_set hcongr]
      _ = ⨆ m, ∫⁻ ω in ({ω : ContinuousPath E |
              (t : WithTop ℝ≥0) < domainExitTime (Dm m) ω}),
            truncatedENNReal D f k (ω.1 t) ∂Q x :=
          setLIntegral_iUnion_of_directed (fun ω ↦ truncatedENNReal D f k (ω.1 t)) hdir
      _ ≤ truncatedENNReal D f k x := iSup_le hstep
      _ ≤ f x := by
          rw [truncatedENNReal_of_mem hx]
          exact min_le_left _ _
  -- pass `k → ∞` by monotone convergence
  have hSm : MeasurableSet {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
    (measurable_domainExitTime hD) measurableSet_Ioi
  have hf_ae : ∀ᵐ ω ∂((Q x).restrict {ω : ContinuousPath E |
      (t : WithTop ℝ≥0) < domainExitTime D ω}), f (ω.1 t) = (⨆ k, truncatedENNReal D f k) (ω.1 t) := by
    filter_upwards [ae_restrict_mem hSm,
      ae_restrict_of_ae ((Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x)] with ω hω hω0
    have hmem : ω.1 t ∈ D := domainExitTime_mem_of_lt ω ht hω
    rw [iSup_apply, iSup_truncatedENNReal, Set.indicator_of_mem hmem]
  have hEq : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x =
      ∫⁻ ω in {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime D ω},
        (⨆ k, truncatedENNReal D f k) (ω.1 t) ∂Q x := by
    rw [killedTransitionENNReal]
    exact lintegral_congr_ae hf_ae
  rw [hEq]
  have hmeas_k : ∀ k, Measurable fun ω : ContinuousPath E ↦ truncatedENNReal D f k (ω.1 t) := fun k ↦
    (measurable_truncatedENNReal hD hlsc k).comp (Internal.LocalTime.measurable_continuousPath_eval t)
  have hmono_k : Monotone fun k ↦ (fun ω : ContinuousPath E ↦ truncatedENNReal D f k (ω.1 t)) :=
    fun k l hkl ω ↦ monotone_truncatedENNReal hkl (ω.1 t)
  -- pass the sup out of the restricted integral
  have hsum : ∫⁻ ω in {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime D ω},
        (⨆ k, truncatedENNReal D f k) (ω.1 t) ∂Q x =
      ⨆ k, ∫⁻ ω in {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime D ω},
        truncatedENNReal D f k (ω.1 t) ∂Q x := by
    rw [← lintegral_iSup (μ := (Q x).restrict {ω : ContinuousPath E |
      (t : WithTop ℝ≥0) < domainExitTime D ω}) (f := fun k ω ↦ truncatedENNReal D f k (ω.1 t)) hmeas_k hmono_k]
    apply lintegral_congr
    intro ω
    exact iSup_apply
  rw [hsum]
  exact iSup_le fun k ↦ hk k

/-- In dimension `0`, the Euclidean space is a single point, so every open set containing a point is
the whole space. In particular the uniform measure on spheres is `0`, paths are constant, and both
sides of Doob's theorem reduce to lower semicontinuity. -/
private lemma isExcessiveOn_iff_isSuperharmonicOn_and_lowerSemicontinuousOn_zero
    {Q : Kernel (EuclideanSpace ℝ (Fin 0)) (ContinuousPath (EuclideanSpace ℝ (Fin 0)))}
    {D : Set (EuclideanSpace ℝ (Fin 0))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) (f : EuclideanSpace ℝ (Fin 0) → ℝ≥0∞) :
    IsExcessiveOn Q f D ↔ IsSuperharmonicOn f D ∧ LowerSemicontinuousOn f D := by
  have hsphere : ∀ x r, sphereUniform x r = (0 : Measure (EuclideanSpace ℝ (Fin 0))) :=
    sphereUniform_eq_zero_of_eq_zero rfl
  have hsup_iff : IsSuperharmonicOn f D ↔ Measurable (D.domRestrict f) := by
    constructor
    · exact fun h => h.measurable
    · intro h
      refine ⟨h, fun x r hr hball => ?_⟩
      rw [hsphere x r]
      simp
  -- killed transition acts as the identity at points of `D`
  have hT : ∀ t : ℝ≥0, ∀ x ∈ D,
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x = f x := by
    intro t x hx
    have huniv : D = Set.univ := by
      ext y
      exact ⟨fun _ => Set.mem_univ y, fun _ => by rwa [Subsingleton.elim y x]⟩
    have hSset : {ω : ContinuousPath (EuclideanSpace ℝ (Fin 0)) |
        (t : WithTop ℝ≥0) < domainExitTime D ω} = Set.univ := by
      ext ω
      have hset : {s : ℝ≥0 | 0 < s ∧ ω.1 s ∉ D} = ∅ := by
        ext s
        simp [huniv]
      have hζ : domainExitTime D ω = ⊤ := by
        change sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' {s : ℝ≥0 | 0 < s ∧ ω.1 s ∉ D}) = ⊤
        rw [hset, Set.image_empty, sInf_empty]
      simp only [hζ, Set.mem_ofPred_eq, Set.mem_univ, WithTop.coe_lt_top]
    let _ : IsProbabilityMeasure (Q x) :=
      (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
    have hae : (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin 0)) => f (ω.1 t)) =ᵐ[Q x] fun _ => f x := by
      filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω0
      rw [Subsingleton.elim (ω.1 t) (ω.1 0), hω0]
    rw [killedTransitionENNReal]
    have hmeasS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin 0)) |
        (t : WithTop ℝ≥0) < domainExitTime D ω} :=
      (measurable_domainExitTime hD) measurableSet_Ioi
    rw [Measure.restrict_congr_set (show {ω : ContinuousPath (EuclideanSpace ℝ (Fin 0)) |
        (t : WithTop ℝ≥0) < domainExitTime D ω} =ᵐ[Q x] Set.univ from
      Filter.EventuallyEq.of_eq hSset), Measure.restrict_univ,
      lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  constructor
  · intro hf
    have hlsc := (isExcessiveOn_iff_lowerSemicontinuousOn hQ hD hf.measurable
      (fun t ht x hx => by rw [hT t x hx])).1 hf
    exact ⟨hsup_iff.2 hf.measurable, hlsc⟩
  · rintro ⟨hsup, hlsc⟩
    refine (isExcessiveOn_iff_lowerSemicontinuousOn hQ hD hsup.measurable ?_).2 hlsc
    intro t ht x hx
    rw [hT t x hx]

/-- [kallenberg2021], Theorem 34.24, "if" direction: a super-harmonic lower semicontinuous function
is excessive. -/
private lemma isExcessiveOn_of_isSuperharmonicOn_and_lowerSemicontinuousOn
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hsup : IsSuperharmonicOn f D) (hlsc : LowerSemicontinuousOn f D) :
    IsExcessiveOn Q f D := by
  by_cases hd : d = 0
  · subst hd
    exact (isExcessiveOn_iff_isSuperharmonicOn_and_lowerSemicontinuousOn_zero hQ hD f).2 ⟨hsup, hlsc⟩
  · let _ : NeZero d := ⟨hd⟩
    refine (isExcessiveOn_iff_lowerSemicontinuousOn hQ hD hsup.measurable ?_).2 hlsc
    intro t ht x hx
    exact killedTransitionENNReal_le_of_isSuperharmonicOn hQ hD hsup hlsc ht hx

/-- The event `{t < ζ_D}` is measurable for the right-continuous filtration at time `t`. -/
private lemma measurableSet_lt_domainExitTime_pathRightCont
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (t : ℝ≥0) :
    MeasurableSet[Filtration.pathRightCont Continuous t]
      {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
  have h := (isStoppingTime_domainExitTime hD t).compl
  have e : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      (t : WithTop ℝ≥0) < domainExitTime D ω} =
      {ω | domainExitTime D ω ≤ t}ᶜ := by
    ext ω
    exact (not_le (a := domainExitTime D ω) (b := (t : WithTop ℝ≥0))).symm
  rw [e]
  exact h

/-- For a continuous path started in an open set and a nonnegative function continuous on that set,
the function vanishes from the exit time on and is continuous from the right at every time. -/
private lemma isRightContinuous_killedComp
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hgcont : ContinuousOn g D)
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))} (hω0 : ω.1 0 ∈ D) :
    IsRightContinuous fun t : ℝ≥0 =>
      if (t : WithTop ℝ≥0) < domainExitTime D ω then g (ω.1 t) else 0 := by
  intro t
  by_cases ht : (t : WithTop ℝ≥0) < domainExitTime D ω
  · have hmem : ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ D := (lt_domainExitTime_iff hD hω0 t).1 ht
    have hωt : ω.1 t ∈ D := hmem t le_rfl
    obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD (ω.1 t) hωt
    obtain ⟨δ, hδ, hδcont⟩ := Metric.continuousAt_iff.1 (ω.2.continuousAt (x := t)) ε hε
    let δ' : ℝ≥0 := ⟨δ, hδ.le⟩
    have hδ' : 0 < δ' := by exact_mod_cast hδ
    have hωtend : Tendsto (fun s : ℝ≥0 => ω.1 s) (𝓝[>] t) (𝓝 (ω.1 t)) :=
      (ω.2.continuousAt (x := t)).mono_left nhdsWithin_le_nhds
    -- for `s` just to the right of `t`, the path at time `s` is still in `D`
    have hmemev : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, ω.1 s ∈ D := by
      filter_upwards [hωtend.eventually (Metric.ball_mem_nhds (ω.1 t) hε)] with s hs
      exact hεD hs
    -- for `s` just to the right of `t`, we still have `s < ζ_D`
    have hζev : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (s : WithTop ℝ≥0) < domainExitTime D ω := by
      have hIoo : Set.Ioo t (t + δ') ∈ 𝓝[>] t := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Set.Iio (t + δ'), (isOpen_Iio' (t + δ')).mem_nhds (lt_add_of_pos_right t hδ'),
          fun _ hx => ⟨hx.2, hx.1⟩⟩
      filter_upwards [hIoo] with s hs
      have hts : t < s := hs.1
      have hstδ : s < t + δ' := hs.2
      rw [lt_domainExitTime_iff hD hω0 s]
      intro r hr
      by_cases hrt : r ≤ t
      · exact hmem r hrt
      · have hrts : t < r := lt_of_not_ge hrt
        have hdist : dist r t < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (by
            have : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrts.le
            linarith)]
          have hrtδ : r < t + δ' := lt_of_le_of_lt hr hstδ
          have hr' : (r : ℝ) < (t : ℝ) + (δ' : ℝ) := by
            have : (r : ℝ) < ((t + δ' : ℝ≥0) : ℝ) := by exact_mod_cast hrtδ
            simpa using this
          have hδcast : (δ' : ℝ) = δ := rfl
          linarith
        have hmem_ball : ω.1 r ∈ Metric.ball (ω.1 t) ε := by
          rw [Metric.mem_ball]
          exact hδcont hdist
        exact hεD hmem_ball
    -- on this event, the stopped function is `s ↦ g(ω_s)`
    have heq : ∀ᶠ s : ℝ≥0 in 𝓝[>] t,
        (if (s : WithTop ℝ≥0) < domainExitTime D ω then g (ω.1 s) else 0) = g (ω.1 s) := by
      filter_upwards [hζev] with s hs
      exact ite_eq_left hs
    have hwithin : Tendsto (fun s : ℝ≥0 => ω.1 s) (𝓝[>] t) (𝓝[D] (ω.1 t)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hωtend, hmemev⟩
    have htend : Tendsto (fun s : ℝ≥0 => g (ω.1 s)) (𝓝[>] t) (𝓝 (g (ω.1 t))) :=
      (hgcont (ω.1 t) hωt).tendsto.comp hwithin
    have hlim : Tendsto (fun s : ℝ≥0 =>
        if (s : WithTop ℝ≥0) < domainExitTime D ω then g (ω.1 s) else 0) (𝓝[>] t)
        (𝓝 (g (ω.1 t))) :=
      htend.congr' (heq.mono fun s hs => hs.symm)
    change Tendsto (fun s : ℝ≥0 =>
      if (s : WithTop ℝ≥0) < domainExitTime D ω then g (ω.1 s) else 0) (𝓝[Set.Ioi t] t)
      (𝓝 (if (t : WithTop ℝ≥0) < domainExitTime D ω then g (ω.1 t) else 0))
    rw [ite_eq_left ht]
    exact hlim
  · have hle : domainExitTime D ω ≤ (t : WithTop ℝ≥0) := le_of_not_gt ht
    have hzero : ∀ᶠ s : ℝ≥0 in 𝓝[>] t,
        (if (s : WithTop ℝ≥0) < domainExitTime D ω then g (ω.1 s) else 0) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hst : (t : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 hs
      rw [ite_eq_right (not_lt.mpr (le_trans hle hst.le))]
    change Tendsto (fun s : ℝ≥0 =>
      if (s : WithTop ℝ≥0) < domainExitTime D ω then g (ω.1 s) else 0) (𝓝[Set.Ioi t] t)
      (𝓝 (if (t : WithTop ℝ≥0) < domainExitTime D ω then g (ω.1 t) else 0))
    rw [ite_eq_right ht]
    exact tendsto_const_nhds.congr' (hzero.mono fun s hs => hs.symm)

-- The supermartingale criterion works with conditionals on path space and exceeds the default limit.
/-- Step for [kallenberg2021], Theorem 34.24: if `g ≥ 0` is bounded, continuous on the open set `D`,
zero outside `D`, and `T_t g ≤ g` on `D` for every `t`, then for every probability measure `μ` with
`μ Dᶜ = 0`, the process `t ↦ g(X_t) 1{t < ζ_D}` is a right-continuous supermartingale under
`μ.bind Q` for the right-continuous filtration. -/
theorem isSupermartingale_killedComp
    {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hgb : ∃ C, ∀ y, |g y| ≤ C)
    (hgcont : ContinuousOn g D) (hgzero : ∀ y ∉ D, g y = 0)
    (hle : ∀ t : ℝ≥0, ∀ y ∈ D,
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
        (fun z ↦ ENNReal.ofReal (g z)) y ≤ ENNReal.ofReal (g y))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : μ Dᶜ = 0) :
    Supermartingale
        (fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦
          if (t : WithTop ℝ≥0) < domainExitTime D ω then g (ω.1 t) else 0)
        (Filtration.pathRightCont Continuous) (μ.bind Q) ∧
      ∀ᵐ ω ∂(μ.bind Q), IsRightContinuous fun (t : ℝ≥0) ↦
        (if (t : WithTop ℝ≥0) < domainExitTime D ω then g (ω.1 t) else 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : ℝ≥0 → ContinuousPath E → ℝ := fun t ω =>
    if (t : WithTop ℝ≥0) < domainExitTime D ω then g (ω.1 t) else 0
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath E)) :=
    Filtration.pathRightCont Continuous
  let P : Measure (ContinuousPath E) := μ.bind Q
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hmarkov : IsMarkovKernel Q := hT.isMarkovKernel
  let _ : IsProbabilityMeasure P := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    have h1 : ∀ x : E, Q x Set.univ = 1 := fun x => measure_univ
    simp [h1]
  have hg_meas : Measurable g := measurable_of_continuousOn_of_eq_zero_off hD hgcont hgzero
  have hS_meas : ∀ t : ℝ≥0, Measurable (S t) := by
    intro t
    have hset : MeasurableSet {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
      (measurable_domainExitTime hD) measurableSet_Ioi
    exact Measurable.ite hset (hg_meas.comp (Internal.LocalTime.measurable_continuousPath_eval t))
      measurable_const
  have hS_nonneg : ∀ t ω, 0 ≤ S t ω := by
    intro t ω
    dsimp only [S]
    split_ifs
    · exact hg0 _
    · exact le_rfl
  have hS_bound : ∀ t ω, |S t ω| ≤ max (Classical.choose hgb) 0 := by
    intro t ω
    have hC := Classical.choose_spec hgb
    rw [abs_of_nonneg (hS_nonneg t ω)]
    dsimp only [S]
    split_ifs
    · exact (le_abs_self _).trans ((hC _).trans (le_max_left _ _))
    · exact le_max_right _ _
  have hadp : StronglyAdapted ℱ S := by
    intro t
    have hmeas_ev : Measurable[ℱ t] (fun ω : ContinuousPath E => ω.1 t) := Kallenberg.Internal.LocalTime.adapted_pathRightCont t
    have hmeas_set : MeasurableSet[ℱ t]
        {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
      measurableSet_lt_domainExitTime_pathRightCont hD t
    have hmeas_g : Measurable[ℱ t] (fun ω : ContinuousPath E => g (ω.1 t)) :=
      hg_meas.comp hmeas_ev
    exact (Measurable.ite hmeas_set hmeas_g measurable_const).stronglyMeasurable
  have hint : ∀ t : ℝ≥0, Integrable (S t) P := by
    intro t
    exact Integrable.of_bound (hS_meas t).aestronglyMeasurable (max (Classical.choose hgb) 0)
      (ae_of_all _ fun ω => hS_bound t ω)
  -- the event that the initial position is not in `D` is null under `P`
  have hzero_x : ∀ x ∈ D, Q x {ω : ContinuousPath E | ω.1 0 ∉ D} = 0 := by
    intro x hx
    have hsub : {ω : ContinuousPath E | ω.1 0 ∉ D} ⊆ {ω | ω.1 0 ≠ x} := by
      intro ω hω h_eq
      exact hω (by rw [h_eq]; exact hx)
    have hz : Q x {ω : ContinuousPath E | ω.1 0 ≠ x} = 0 := by
      rw [← ae_iff]
      exact hT.ae_eval_zero x
    exact measure_mono_null hsub hz
  have hP0 : P {ω : ContinuousPath E | ω.1 0 ∉ D} = 0 := by
    have hB : MeasurableSet {ω : ContinuousPath E | ω.1 0 ∉ D} :=
      ((Internal.LocalTime.measurable_continuousPath_eval 0) hD.measurableSet.compl)
    rw [Measure.bind_apply hB Q.aemeasurable]
    have hle0 : ∫⁻ x, Q x {ω : ContinuousPath E | ω.1 0 ∉ D} ∂μ ≤ 0 := by
      calc ∫⁻ x, Q x {ω : ContinuousPath E | ω.1 0 ∉ D} ∂μ
          ≤ ∫⁻ x, (Dᶜ.indicator (fun _ => (1 : ℝ≥0∞))) x ∂μ := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ D
            · rw [hzero_x x hx, Set.indicator_of_notMem (show x ∉ Dᶜ from fun h => h hx)]
            · rw [Set.indicator_of_mem (show x ∈ Dᶜ from hx)]
              calc Q x {ω : ContinuousPath E | ω.1 0 ∉ D} ≤ Q x Set.univ :=
                    measure_mono (Set.subset_univ _)
                _ = 1 := measure_univ
        _ = ∫⁻ x in Dᶜ, (1 : ℝ≥0∞) ∂μ := by
            rw [lintegral_indicator hD.measurableSet.compl]
        _ = μ Dᶜ := by simp
        _ = 0 := hμ
    exact le_antisymm hle0 zero_le
  -- right-continuity of the paths
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t => S t ω) := by
    have hae0 : ∀ᵐ ω ∂P, ω.1 0 ∈ D := by
      rw [ae_iff]
      exact hP0
    filter_upwards [hae0] with ω hω0
    exact isRightContinuous_killedComp hD hgcont hω0
  -- the key supermartingale inequality on sets of the filtration
  have hsetint : ∀ s t : ℝ≥0, s ≤ t → ∀ A : Set (ContinuousPath E),
      MeasurableSet[ℱ s] A → ∫ ω in A, S t ω ∂P ≤ ∫ ω in A, S s ω ∂P := by
    intro s t hst A hA
    let u : ℝ≥0 := t - s
    have htu : s + u = t := add_tsub_cancel_of_le hst
    let B : Set (ContinuousPath E) :=
      A ∩ {ω | (s : WithTop ℝ≥0) < domainExitTime D ω}
    have hB : MeasurableSet[ℱ s] B :=
      hA.inter (measurableSet_lt_domainExitTime_pathRightCont hD s)
    have hBamb : MeasurableSet B := (Filtration.pathRightCont Continuous).le s B hB
    have hAamb : MeasurableSet A := (Filtration.pathRightCont Continuous).le s A hA
    -- `S t` and `S s` vanish on `A \ B`
    have hvanish_t : ∀ ω ∈ A \ B, S t ω = 0 := by
      intro ω hω
      have hζle : domainExitTime D ω ≤ (s : WithTop ℝ≥0) := by
        by_contra hlt
        exact hω.2 ⟨hω.1, lt_of_not_ge hlt⟩
      have hζt : domainExitTime D ω ≤ (t : WithTop ℝ≥0) :=
        le_trans hζle (WithTop.coe_le_coe.2 hst)
      dsimp only [S]
      rw [ite_eq_right (not_lt.mpr hζt)]
    have hvanish_s : ∀ ω ∈ A \ B, S s ω = 0 := by
      intro ω hω
      have hζle : domainExitTime D ω ≤ (s : WithTop ℝ≥0) := by
        by_contra hlt
        exact hω.2 ⟨hω.1, lt_of_not_ge hlt⟩
      dsimp only [S]
      rw [ite_eq_right (not_lt.mpr hζle)]
    have hvt : ∫ ω in A, S t ω ∂P = ∫ ω in B, S t ω ∂P :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hAamb (Set.inter_subset_left)
        hvanish_t
    have hvs : ∫ ω in A, S s ω ∂P = ∫ ω in B, S s ω ∂P :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hAamb (Set.inter_subset_left)
        hvanish_s
    rw [hvt, hvs]
    -- on `B`, shifting at time `s` transforms `S t` into `S u`
    have hshift_eq : ∀ ω ∈ B, S t ω = S u (ω.shift s) := by
      intro ω hω
      have hsζ : (s : WithTop ℝ≥0) < domainExitTime D ω := hω.2
      have hζeq := (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift s ω hsζ
      have hiff : (t : WithTop ℝ≥0) < domainExitTime D ω ↔
          (u : WithTop ℝ≥0) < domainExitTime D (ω.shift s) := by
        rw [hζeq, ← htu, WithTop.coe_add, WithTop.add_lt_add_iff_left WithTop.coe_ne_top]
      have heval : (ω.shift s).1 u = ω.1 t := by
        change ω.1 (u + s) = ω.1 t
        rw [add_comm u s, htu]
      dsimp only [S]
      by_cases h : (t : WithTop ℝ≥0) < domainExitTime D ω
      · rw [ite_eq_left h, ite_eq_left (hiff.1 h), heval]
      · rw [ite_eq_right h, ite_eq_right (not_lt.mpr (le_of_not_gt (fun hu => h (hiff.2 hu))))]
    -- work in `ℝ≥0∞`
    have hENN : ∫⁻ ω in B, ENNReal.ofReal (S t ω) ∂P ≤
        ∫⁻ ω in B, ENNReal.ofReal (S s ω) ∂P := by
      have hshift_meas : Measurable (fun ω : ContinuousPath E => ω.shift s) :=
        Kallenberg.Internal.LocalTime.measurable_continuousPath_shift measurable_const
      have hstep1 : ∫⁻ ω in B, ENNReal.ofReal (S t ω) ∂P =
          ∫⁻ ω in B, ENNReal.ofReal (S u (ω.shift s)) ∂P := by
        apply setLIntegral_congr_fun hBamb
        intro ω hω
        change ENNReal.ofReal (S t ω) = ENNReal.ofReal (S u (ContinuousPath.shift s ω))
        rw [hshift_eq ω hω]
      -- express the restricted integral under `μ.bind Q` as an integral in `x`
      have hbind_shift : ∫⁻ ω in B, ENNReal.ofReal (S u (ω.shift s)) ∂P =
          ∫⁻ x, ∫⁻ ω in B, ENNReal.ofReal (S u (ω.shift s)) ∂Q x ∂μ := by
        rw [← lintegral_indicator hBamb (fun ω => ENNReal.ofReal (S u (ω.shift s)))]
        rw [Measure.lintegral_bind Q.aemeasurable]
        · apply lintegral_congr
          intro x
          rw [lintegral_indicator hBamb]
        · exact (((hS_meas u).comp hshift_meas).ennreal_ofReal.indicator hBamb).aemeasurable
      -- shift invariance of the Brownian family
      have hinner_shift (x : E) :
          ∫⁻ ω in B, ENNReal.ofReal (S u (ω.shift s)) ∂Q x =
            ∫⁻ ω in B, ∫⁻ η, ENNReal.ofReal (S u η) ∂Q (ω.1 s) ∂Q x :=
        hT.setLIntegral_shift_const x s hB (hS_meas u).ennreal_ofReal
      have hinner_eq (y : E) :
          ∫⁻ η, ENNReal.ofReal (S u η) ∂Q y =
            killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) u
              (fun z => ENNReal.ofReal (g z)) y := by
        have hfun : (fun η : ContinuousPath E => ENNReal.ofReal (S u η)) =
            {η | (u : WithTop ℝ≥0) < domainExitTime D η}.indicator
              (fun η => ENNReal.ofReal (g (η.1 u))) := by
          funext η
          dsimp only [S]
          by_cases h : (u : WithTop ℝ≥0) < domainExitTime D η
          · rw [ite_eq_left h, Set.indicator_of_mem (show η ∈ {η : ContinuousPath E |
              (u : WithTop ℝ≥0) < domainExitTime D η} from h)]
          · rw [ite_eq_right h, Set.indicator_of_notMem (show η ∉ {η : ContinuousPath E |
              (u : WithTop ℝ≥0) < domainExitTime D η} from h)]
            simp
        rw [hfun]
        exact lintegral_indicator (μ := Q y) (s := {η : ContinuousPath E |
          (u : WithTop ℝ≥0) < domainExitTime D η})
          ((measurable_domainExitTime hD) measurableSet_Ioi)
          (fun η => ENNReal.ofReal (g (η.1 u)))
      -- for `μ`-a.e. `x`, `ω_s ∈ D` for `Q x`-a.e. `ω ∈ B`
      have hae_mu : ∀ᵐ x ∂μ, x ∈ D ∧ Q x {ω : ContinuousPath E | ω.1 0 ∉ D} = 0 := by
        have hxmem : ∀ᵐ x ∂μ, x ∈ D := by
          rw [ae_iff]
          exact hμ
        filter_upwards [hxmem] with x hx
        exact ⟨hx, hzero_x x hx⟩
      have hstep2 : ∫⁻ x, ∫⁻ ω in B, ENNReal.ofReal (S u (ω.shift s)) ∂Q x ∂μ =
          ∫⁻ x, ∫⁻ ω in B, ∫⁻ η, ENNReal.ofReal (S u η) ∂Q (ω.1 s) ∂Q x ∂μ := by
        apply lintegral_congr
        intro x
        rw [hinner_shift x]
      have hbound_ae : ∀ᵐ x ∂μ, ∀ᵐ ω ∂Q x, ω ∈ B →
          ∫⁻ η, ENNReal.ofReal (S u η) ∂Q (ω.1 s) ≤ ENNReal.ofReal (S s ω) := by
        filter_upwards [hae_mu] with x hxD
        have hω0_ae : ∀ᵐ ω ∂Q x, ω.1 0 ∈ D := by
          rw [ae_iff]
          exact hxD.2
        filter_upwards [hω0_ae] with ω hω0 hωB
        have hωsD : ω.1 s ∈ D := by
          by_cases hs0 : s = 0
          · subst hs0; exact hω0
          · exact domainExitTime_mem_of_lt ω (lt_of_le_of_ne zero_le (Ne.symm hs0)) hωB.2
        calc ∫⁻ η, ENNReal.ofReal (S u η) ∂Q (ω.1 s)
            = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) u
                (fun z => ENNReal.ofReal (g z)) (ω.1 s) := hinner_eq (ω.1 s)
          _ ≤ ENNReal.ofReal (g (ω.1 s)) := hle u (ω.1 s) hωsD
          _ = ENNReal.ofReal (S s ω) := by
              dsimp only [S]
              have hsζ : (s : WithTop ℝ≥0) < domainExitTime D ω := hωB.2
              rw [ite_eq_left hsζ]
      have hstep3 : ∫⁻ x, ∫⁻ ω in B, ∫⁻ η, ENNReal.ofReal (S u η) ∂Q (ω.1 s) ∂Q x ∂μ ≤
          ∫⁻ x, ∫⁻ ω in B, ENNReal.ofReal (S s ω) ∂Q x ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbound_ae] with x hx
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (hx), ae_restrict_mem hBamb] with ω hω hωB
        exact hω hωB
      have hbind_s : ∫⁻ ω in B, ENNReal.ofReal (S s ω) ∂P =
          ∫⁻ x, ∫⁻ ω in B, ENNReal.ofReal (S s ω) ∂Q x ∂μ := by
        rw [← lintegral_indicator hBamb (fun ω => ENNReal.ofReal (S s ω))]
        rw [Measure.lintegral_bind Q.aemeasurable]
        · apply lintegral_congr
          intro x
          rw [lintegral_indicator hBamb]
        · exact (((hS_meas s).ennreal_ofReal).indicator hBamb).aemeasurable
      calc ∫⁻ ω in B, ENNReal.ofReal (S t ω) ∂P
          = ∫⁻ ω in B, ENNReal.ofReal (S u (ω.shift s)) ∂P := hstep1
        _ = ∫⁻ x, ∫⁻ ω in B, ENNReal.ofReal (S u (ω.shift s)) ∂Q x ∂μ := hbind_shift
        _ = ∫⁻ x, ∫⁻ ω in B, ∫⁻ η, ENNReal.ofReal (S u η) ∂Q (ω.1 s) ∂Q x ∂μ := hstep2
        _ ≤ ∫⁻ x, ∫⁻ ω in B, ENNReal.ofReal (S s ω) ∂Q x ∂μ := hstep3
        _ = ∫⁻ ω in B, ENNReal.ofReal (S s ω) ∂P := hbind_s.symm
    -- transfer to real integrals
    have hof_t : ENNReal.ofReal (∫ ω in B, S t ω ∂P) =
        ∫⁻ ω in B, ENNReal.ofReal (S t ω) ∂P :=
      ofReal_integral_eq_lintegral_ofReal (hint t).integrableOn (ae_of_all _ fun ω => hS_nonneg t ω)
    have hof_s : ENNReal.ofReal (∫ ω in B, S s ω ∂P) =
        ∫⁻ ω in B, ENNReal.ofReal (S s ω) ∂P :=
      ofReal_integral_eq_lintegral_ofReal (hint s).integrableOn (ae_of_all _ fun ω => hS_nonneg s ω)
    have hle_nonneg : 0 ≤ ∫ ω in B, S s ω ∂P :=
      integral_nonneg fun ω => hS_nonneg s ω
    rw [← ENNReal.ofReal_le_ofReal_iff hle_nonneg, hof_t, hof_s]
    exact hENN
  -- assemble the supermartingale
  refine ⟨⟨hadp, fun i j hij => ?_, hint⟩, hrc⟩
  -- form the submartingale `-S` and read off the conditional expectation inequality
  have hsupneg : ∀ i j : ℝ≥0, i ≤ j → ∀ A : Set (ContinuousPath E),
      MeasurableSet[ℱ i] A → ∫ ω in A, (-S) i ω ∂P ≤ ∫ ω in A, (-S) j ω ∂P := by
    intro i j hij A hA
    simp only [Pi.neg_apply, integral_neg]
    have h := hsetint i j hij A hA
    linarith
  have hsub : Submartingale (fun t ω => -S t ω) ℱ P :=
    submartingale_of_setIntegral_le hadp.neg (fun t => (hint t).neg) hsupneg
  have h1 : (-S) i ≤ᵐ[P] P[(-S) j | ℱ i] := hsub.ae_le_condExp hij
  have hneg := condExp_neg (S j) (ℱ i) (μ := P)
  filter_upwards [h1, hneg] with ω hle hnegeq
  change -S i ω ≤ P[-(S j) | ℱ i] ω at hle
  rw [hnegeq] at hle
  simpa only [P, ℱ, S, Pi.neg_apply, neg_neg] using neg_le_neg hle

-- The optional sampling argument on the space of continuous paths exceeds the default limit.
/-- Step for [kallenberg2021], Theorem 34.24: if `g ≥ 0` is bounded, continuous on the open set `D`,
zero outside, and `T_t g ≤ g` on `D` for every `t`, then the spherical mean of `g` around `x` is at
most `g(x)` as long as the closed ball is contained in `D`. -/
private lemma integral_sphereUniform_le_of_killedTransition {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hgb : ∃ C, ∀ y, |g y| ≤ C)
    (hgcont : ContinuousOn g D) (hgzero : ∀ y ∉ D, g y = 0)
    (hle : ∀ t : ℝ≥0, ∀ y ∈ D,
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
        (fun z ↦ ENNReal.ofReal (g z)) y ≤ ENNReal.ofReal (g y))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D) :
    ∫ y, g y ∂sphereUniform x r ≤ g x := by
  let E := EuclideanSpace ℝ (Fin d)
  let Sproc : ℝ≥0 → ContinuousPath E → ℝ := fun t ω =>
    if (t : WithTop ℝ≥0) < domainExitTime D ω then g (ω.1 t) else 0
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath E)) :=
    Filtration.pathRightCont Continuous
  let _ : IsProbabilityMeasure (Q x) :=
    (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
  have hg_meas : Measurable g := measurable_of_continuousOn_of_eq_zero_off hD hgcont hgzero
  have hS_meas : ∀ t : ℝ≥0, Measurable (Sproc t) := by
    intro t
    have hset : MeasurableSet {ω : ContinuousPath E | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
      (measurable_domainExitTime hD) measurableSet_Ioi
    exact Measurable.ite hset (hg_meas.comp (Internal.LocalTime.measurable_continuousPath_eval t))
      measurable_const
  let C' : ℝ := max (Classical.choose hgb) 0
  have hC'nonneg : 0 ≤ C' := le_max_right _ _
  have hS_bound : ∀ t ω, |Sproc t ω| ≤ C' := by
    intro t ω
    have hC := Classical.choose_spec hgb
    dsimp only [Sproc]
    split_ifs
    · exact (hC (ω.1 t)).trans (le_max_left _ _)
    · rw [abs_zero]; exact hC'nonneg
  -- supermartingale under `Q x`
  have hdirac : (Measure.dirac x) Dᶜ = 0 := by
    rw [Measure.dirac_apply]
    simp [hx]
  have hSM := isSupermartingale_killedComp hQ hD hg0 hgb hgcont hgzero hle hdirac
  rw [Measure.dirac_bind Q.measurable x] at hSM
  -- the exit time of the ball and its truncations
  let τ : ContinuousPath E → WithTop ℝ≥0 := domainExitTime (Metric.ball x r)
  let τn : ℕ → ContinuousPath E → WithTop ℝ≥0 := fun n ω => min (τ ω) (n : WithTop ℝ≥0)
  have hτ_stop : IsStoppingTime ℱ τ := isStoppingTime_domainExitTime Metric.isOpen_ball
  have hτn_stop : ∀ n, IsStoppingTime ℱ (τn n) := fun n => hτ_stop.min_const (n : ℝ≥0)
  have hσ_stop : IsStoppingTime ℱ (fun _ : ContinuousPath E => (0 : WithTop ℝ≥0)) :=
    isStoppingTime_const ℱ 0
  let _ : ℱ.IsRightContinuous := by
    change (Filtration.pathRightCont Continuous).IsRightContinuous
    unfold Filtration.pathRightCont
    infer_instance
  -- integrability of `Sproc 0`
  have hint0 : Integrable (Sproc 0) (Q x) :=
    Integrable.of_bound (hS_meas 0).aestronglyMeasurable C' (ae_of_all _ fun ω => hS_bound 0 ω)
  -- `Sproc 0 = g x` a.e.
  have hS0 : ∀ᵐ ω ∂(Q x), Sproc 0 ω = g x := by
    filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω0
    have hω0D : ω.1 0 ∈ D := by rw [hω0]; exact hx
    have hpos : ((0 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω :=
      (lt_domainExitTime_iff hD hω0D 0).2 (fun s hs => by
        have hs0 : s = 0 := le_zero_iff.mp hs
        rw [hs0]
        exact hω0D)
    dsimp only [Sproc]
    rw [ite_eq_left hpos, hω0]
  -- optional sampling at `τ ∧ n`
  have hstop_le (n : ℕ) : ∫ ω, stoppedValue Sproc (τn n) ω ∂(Q x) ≤ g x := by
    have hSub : Submartingale (fun t ω => -Sproc t ω) ℱ (Q x) := hSM.1.neg
    have hrc_neg : ∀ᵐ ω ∂(Q x), IsRightContinuous fun t : ℝ≥0 => -Sproc t ω := by
      filter_upwards [hSM.2] with ω hω
      intro a
      exact (hω a).neg
    have hτn_bdd : IsAEBoundedTime (Q x) (τn n) :=
      ⟨n, ae_of_all _ fun ω => min_le_right _ _⟩
    have hOS := Kallenberg.submartingale_stoppedValue_min_le_condExp hSub hrc_neg hσ_stop
      (hτn_stop n) hτn_bdd
    have hmin : (fun ω => min ((fun _ : ContinuousPath E => (0 : WithTop ℝ≥0)) ω) (τn n ω))
        = fun _ => (0 : WithTop ℝ≥0) := by
      funext ω
      simp
    rw [hmin] at hOS
    have hstop0 : stoppedValue (fun t ω => -Sproc t ω)
        (fun _ : ContinuousPath E => (0 : WithTop ℝ≥0)) = fun ω => -Sproc 0 ω := by
      funext ω
      simp [stoppedValue]
    rw [hstop0] at hOS
    have hint_neg0 : Integrable (fun ω : ContinuousPath E => -Sproc 0 ω) (Q x) := hint0.neg
    have hmono_int := integral_mono_ae hint_neg0 (integrable_condExp) hOS.2
    rw [integral_condExp (show hσ_stop.ambientSpace ≤ _ from fun A hA => hA.1)] at hmono_int
    have hneg_stop : stoppedValue (fun t ω => -Sproc t ω) (τn n) =
        fun ω => -stoppedValue Sproc (τn n) ω :=
      stoppedValue_comp (fun y : ℝ => -y)
    rw [hneg_stop] at hmono_int
    rw [integral_neg, integral_neg] at hmono_int
    have hS0int : ∫ ω, Sproc 0 ω ∂(Q x) = g x := by
      rw [integral_congr_ae hS0, integral_const]
      simp [Measure.real]
    rw [hS0int] at hmono_int
    linarith
  -- measurability of the stopped processes
  have hstop_meas : ∀ n, Measurable (stoppedValue Sproc (τn n)) := by
    intro n
    let tn : ContinuousPath E → ℝ≥0 := fun ω => (τn n ω).untopD 0
    have htn : Measurable tn := ((hτn_stop n).measurable').untopD 0
    have hset_eq : {ω : ContinuousPath E | tn ω < domainExitTime D ω} =
        {ω : ContinuousPath E | domainExitTime D ω ≤ τn n ω}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      have hne : τn n ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
      have hcoe : ((tn ω : ℝ≥0) : WithTop ℝ≥0) = τn n ω := by
        cases h : τn n ω with
        | top => exact absurd h hne
        | coe s => simp only [tn, h, WithTop.untopD_coe]
      rw [← hcoe]
      exact not_le.symm
    have hset : MeasurableSet {ω : ContinuousPath E | tn ω < domainExitTime D ω} := by
      rw [hset_eq]
      have hmeas_le : MeasurableSet {ω : ContinuousPath E | domainExitTime D ω ≤ τn n ω} :=
        (isStoppingTime_domainExitTime hD).measurableSpace_le
          {ω : ContinuousPath E | domainExitTime D ω ≤ τn n ω}
          ((isStoppingTime_domainExitTime hD).measurableSet_le_stopping_time (hτn_stop n))
      exact hmeas_le.compl
    have hmeas_F : Measurable fun ω : ContinuousPath E =>
        if tn ω < domainExitTime D ω then g (ω.1 (tn ω)) else 0 :=
      Measurable.ite hset
        (hg_meas.comp (Internal.LocalTime.measurable_continuousPath_eval_time htn)) measurable_const
    have hstop_eq : stoppedValue Sproc (τn n) = fun ω : ContinuousPath E =>
        if tn ω < domainExitTime D ω then g (ω.1 (tn ω)) else 0 := by
      funext ω
      have hne : τn n ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
      have hA : (τn n ω).untopA = tn ω := by
        cases h : τn n ω with
        | top => exact absurd h hne
        | coe s => simp only [tn, h, WithTop.untopA, WithTop.untopD_coe]
      simp only [stoppedValue, Sproc, hA]
    rw [hstop_eq]
    exact hmeas_F
  -- dominated convergence as `n → ∞`
  have hconv : ∀ᵐ ω ∂(Q x), Tendsto (fun n => stoppedValue Sproc (τn n) ω) atTop
      (𝓝 (stoppedValue Sproc τ ω)) := by
    filter_upwards [ae_domainExitTime_ball_lt_top hQ x hr] with ω hτfin
    change domainExitTime (Metric.ball x r) ω < ⊤ at hτfin
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hτfin)
    obtain ⟨N, hN⟩ := exists_nat_ge t
    have hev : ∀ᶠ n : ℕ in atTop, stoppedValue Sproc (τn n) ω = stoppedValue Sproc τ ω := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hmn : τn n ω = τ ω := by
        dsimp only [τn]
        rw [show τ ω = (t : WithTop ℝ≥0) from ht.symm]
        apply min_eq_left
        exact WithTop.coe_le_coe.2 (hN.trans (by exact_mod_cast hn))
      simp only [stoppedValue]
      rw [hmn]
    exact tendsto_const_nhds.congr' (hev.mono (fun n hn => hn.symm))
  have hdct : Tendsto (fun n => ∫ ω, stoppedValue Sproc (τn n) ω ∂(Q x)) atTop
      (𝓝 (∫ ω, stoppedValue Sproc τ ω ∂(Q x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C') ?_ (integrable_const C') ?_ hconv
    · intro n
      exact (hstop_meas n).aestronglyMeasurable
    · intro n
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      -- `stoppedValue Sproc (τn n) ω = Sproc (τn n ω).untopA ω`
      have hne : τn n ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
      have hA : (τn n ω).untopA = (τn n ω).untopD 0 := by
        cases h : τn n ω with
        | top => exact absurd h hne
        | coe s => simp only [WithTop.untopA, WithTop.untopD_coe]
      change |Sproc (τn n ω).untopA ω| ≤ C'
      rw [hA]
      exact hS_bound _ _
  have hτ_le : ∫ ω, stoppedValue Sproc τ ω ∂(Q x) ≤ g x :=
    le_of_tendsto hdct (Filter.Eventually.of_forall hstop_le)
  -- the ball is left before the exit from `D`
  have hτltζ : ∀ᵐ ω ∂(Q x), τ ω < domainExitTime D ω := by
    filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x,
      ae_domainExitTime_ball_lt_top_and_mem_closedBall hQ x hr] with ω hω0 hω
    have hω0D : ω.1 0 ∈ D := by rw [hω0]; exact hx
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt hω.1)
    rw [show τ ω = (t : WithTop ℝ≥0) from ht.symm]
    refine (lt_domainExitTime_iff hD hω0D t).2 fun s hst ↦ hball (hω.2 s ?_)
    rw [← ht]
    exact WithTop.coe_le_coe.2 hst
  have hstop_ae : (fun ω : ContinuousPath E => g (ω.1 ((τ ω).untopD 0))) =ᵐ[Q x]
      stoppedValue Sproc τ := by
    filter_upwards [ae_domainExitTime_ball_lt_top hQ x hr, hτltζ] with ω hτfin hτζ
    change domainExitTime (Metric.ball x r) ω < ⊤ at hτfin
    change τ ω < domainExitTime D ω at hτζ
    have hne : τ ω ≠ ⊤ := ne_of_lt hτfin
    have hA : (τ ω).untopA = (τ ω).untopD 0 := by
      cases h : τ ω with
      | top => exact absurd h hne
      | coe s => simp only [WithTop.untopA, WithTop.untopD_coe]
    have hcoe : (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = τ ω := by
      cases h : τ ω with
      | top => exact absurd h hne
      | coe s => simp only [WithTop.untopD_coe]
    have hlt : (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω := by
      rw [hcoe]; exact hτζ
    change g (ω.1 ((τ ω).untopD 0)) = Sproc (τ ω).untopA ω
    simp only [Sproc, hA]
    rw [ite_eq_left hlt]
  calc ∫ y, g y ∂sphereUniform x r
      = ∫ ω, g (ω.1 ((τ ω).untopD 0)) ∂(Q x) :=
        (integral_exit_ball_eq_integral_sphereUniform hQ x hr hg_meas.aestronglyMeasurable).symm
    _ = ∫ ω, stoppedValue Sproc τ ω ∂(Q x) := by
        apply integral_congr_ae
        filter_upwards [hstop_ae] with ω hω
        exact hω
    _ ≤ g x := hτ_le

-- The Fatou and mollification steps on the sphere exceed the default heartbeat limit.
/-- Step for [kallenberg2021], Theorem 34.24: on an open set `D`, the spherical mean of a bounded
truncation of an excessive function is at most its value at the center. -/
private lemma lintegral_sphereUniform_truncatedENNReal_le {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ D) :
    ∫⁻ y, truncatedENNReal D f k y ∂sphereUniform x r ≤ truncatedENNReal D f k x := by
  let E := EuclideanSpace ℝ (Fin d)
  let Fk : E → ℝ≥0∞ := truncatedENNReal D f k
  have hx : x ∈ D := hball (Metric.mem_closedBall_self hr.le)
  have hlsc : LowerSemicontinuousOn f D :=
    (isExcessiveOn_iff_lowerSemicontinuousOn hQ hD hf.measurable
      (fun t _ x hx => hf.le t x hx)).1 hf
  have hFk_exc : IsExcessiveOn Q Fk D := by
    have hinf := isExcessiveOn_inf_const hQ hD hf (k : ℝ≥0∞)
    refine (isExcessiveOn_congr_of_eqOn hQ hD (f := fun y => min (f y) (k : ℝ≥0∞))
      (g := Fk) (fun y hy => ?_)).1 hinf
    exact (truncatedENNReal_of_mem hy).symm
  have hFk_meas : Measurable Fk := measurable_truncatedENNReal hD hlsc k
  have hFk_sub : ∀ y, Fk y ≤ (k : ℝ≥0∞) := truncatedENNReal_le
  have hsupport : ∀ᵐ y ∂sphereUniform x r, y ∈ D := by
    rw [ae_iff]
    change sphereUniform x r Dᶜ = 0
    apply measure_mono_null _ (sphereUniform_apply_compl_sphere x hr)
    exact Set.compl_subset_compl.2 (Metric.sphere_subset_closedBall.trans hball)
  -- for each `s > 0`, the real killed transition of the truncated real function is a valid `g`
  have hmean_s : ∀ s : ℝ≥0, 0 < s →
      ∫⁻ y, killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s Fk y
        ∂sphereUniform x r ≤ Fk x := by
    intro s hs
    let _ : IsMarkovKernel Q :=
      (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
    let gs : E → ℝ := fun y =>
      killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) s (truncatedReal D f k) y
    let g : E → ℝ := D.indicator gs
    have hg_eq : ∀ z ∈ D, g z = gs z := fun z hz => Set.indicator_of_mem hz gs
    have hg_zero : ∀ z ∉ D, g z = 0 := fun z hz => Set.indicator_of_notMem hz gs
    have hgs_eq (z : E) : ENNReal.ofReal (gs z) =
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s Fk z := by
      have h1 := ofReal_killedTransition_eq Q (fun t ↦ Internal.LocalTime.measurable_continuousPath_eval t)
        (domainExitTime D) s (measurable_truncatedReal hD hlsc k)
        (fun w => truncatedReal_nonneg w)
        ⟨k, fun w => (le_abs_self _).trans (abs_truncatedReal_le w)⟩ z
      rw [h1]
      congr 1
      funext w
      exact ENNReal.ofReal_toReal (truncatedENNReal_ne_top w)
    have hgs_nonneg : ∀ z, 0 ≤ gs z := fun z =>
      integral_nonneg fun ω => truncatedReal_nonneg _
    have hg0 : ∀ z, 0 ≤ g z := by
      intro z
      by_cases hz : z ∈ D
      · rw [hg_eq z hz]; exact hgs_nonneg z
      · rw [hg_zero z hz]
    have hgb : ∃ C, ∀ z, |g z| ≤ C := by
      refine ⟨(k : ℝ), fun z => ?_⟩
      by_cases hz : z ∈ D
      · rw [hg_eq z hz, abs_of_nonneg (hgs_nonneg z)]
        have h1 : ENNReal.ofReal (gs z) ≤ (k : ℝ≥0∞) := by
          rw [hgs_eq z]
          exact (hFk_exc.le s z hz).trans (hFk_sub z)
        have h2 : ENNReal.ofReal (gs z) ≤ ENNReal.ofReal (k : ℝ) := by
          rwa [ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg k)).1 h2
      · rw [hg_zero z hz, abs_zero]
        exact Nat.cast_nonneg k
    have hgcont : ContinuousOn g D := by
      have hgs_cont : ContinuousOn gs D :=
        continuousOn_killedTransition hQ hD hs (measurable_truncatedReal hD hlsc k)
          ⟨k, abs_truncatedReal_le⟩
      exact hgs_cont.congr (fun z hz => hg_eq z hz)
    have hle_s : ∀ t : ℝ≥0, ∀ z ∈ D,
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
          (fun w => ENNReal.ofReal (g w)) z ≤ ENNReal.ofReal (g z) := by
      intro t z hz
      have hfun : (fun w : E => ENNReal.ofReal (g w)) =
          D.indicator (fun w => killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
            (domainExitTime D) s Fk w) := by
        funext w
        by_cases hw : w ∈ D
        · rw [Set.indicator_of_mem hw, hg_eq w hw, hgs_eq w]
        · rw [Set.indicator_of_notMem hw, hg_zero w hw, ENNReal.ofReal_zero]
      rw [hfun, ← killedTransitionENNReal_indicator_eq_of_mem hQ hD
        (fun w => killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s Fk w) hz t]
      rw [← killedTransitionENNReal_add hQ hD t s hFk_meas z, add_comm t s,
        killedTransitionENNReal_add hQ hD s t hFk_meas z]
      rw [killedTransitionENNReal_indicator_eq_of_mem hQ hD
        (fun w => killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t Fk w) hz s]
      have hzy : ENNReal.ofReal (g z) = killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s Fk z := by
        rw [hg_eq z hz]; exact hgs_eq z
      rw [hzy]
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω.1 s ∈ D
      · rw [Set.indicator_of_mem hω]
        exact hFk_exc.le t (ω.1 s) hω
      · rw [Set.indicator_of_notMem hω]
        exact zero_le
    have hmean_g := integral_sphereUniform_le_of_killedTransition hQ hD hg0 hgb hgcont
      hg_zero hle_s hx hr hball
    -- transfer back to `gs` and then to `ENNReal`
    have hgs_ae : gs =ᵐ[sphereUniform x r] g := by
      filter_upwards [hsupport] with y hy
      exact (hg_eq y hy).symm
    let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact NeZero.pos d)
    let _ : IsProbabilityMeasure (sphereUniform x r) := isProbabilityMeasure_sphereUniform x r
    have hg_meas : Measurable g := measurable_of_continuousOn_of_eq_zero_off hD hgcont hg_zero
    have hg_bdd : ∀ y, |g y| ≤ (k : ℝ) := by
      intro y
      by_cases hy : y ∈ D
      · rw [hg_eq y hy, abs_of_nonneg (hgs_nonneg y)]
        have h1 : ENNReal.ofReal (gs y) ≤ (k : ℝ≥0∞) := by
          rw [hgs_eq y]
          exact (hFk_exc.le s y hy).trans (hFk_sub y)
        have h2 : ENNReal.ofReal (gs y) ≤ ENNReal.ofReal (k : ℝ) := by
          rwa [ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg k)).1 h2
      · rw [hg_zero y hy, abs_zero]
        exact Nat.cast_nonneg k
    have hint_g : Integrable g (sphereUniform x r) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable (k : ℝ)
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hg_bdd y)
    have hint_gs : Integrable gs (sphereUniform x r) := hint_g.congr hgs_ae.symm
    have hmean_gs : ∫ y, gs y ∂sphereUniform x r ≤ gs x := by
      rw [integral_congr_ae hgs_ae]
      have hgx : g x = gs x := hg_eq x hx
      rw [← hgx]
      exact hmean_g
    have hof : ENNReal.ofReal (∫ y, gs y ∂sphereUniform x r) =
        ∫⁻ y, ENNReal.ofReal (gs y) ∂sphereUniform x r :=
      ofReal_integral_eq_lintegral_ofReal hint_gs (ae_of_all _ hgs_nonneg)
    have hcongr : ∫⁻ y, ENNReal.ofReal (gs y) ∂sphereUniform x r =
        ∫⁻ y, killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s Fk y
          ∂sphereUniform x r :=
      lintegral_congr hgs_eq
    calc ∫⁻ y, killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s Fk y
          ∂sphereUniform x r
        = ∫⁻ y, ENNReal.ofReal (gs y) ∂sphereUniform x r := hcongr.symm
      _ = ENNReal.ofReal (∫ y, gs y ∂sphereUniform x r) := hof.symm
      _ ≤ ENNReal.ofReal (gs x) := ENNReal.ofReal_le_ofReal hmean_gs
      _ ≤ Fk x := by
          rw [hgs_eq x]
          exact hFk_exc.le s x hx
  -- pass `s → 0` by Fatou
  have hcont_meas : ∀ s : ℝ≥0, Measurable fun y =>
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s Fk y := fun s =>
    measurable_killedTransitionENNReal_domainExitTime hD s hFk_meas
  have hliminf_eq : ∀ᵐ y ∂sphereUniform x r,
      liminf (fun s : ℝ≥0 => killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
        (domainExitTime D) s Fk y) (𝓝[>] 0) = Fk y := by
    filter_upwards [hsupport] with y hy
    exact (hFk_exc.tendsto y hy).liminf_eq
  have hFatou := lintegral_liminf_le (μ := sphereUniform x r) (u := 𝓝[>] 0)
    (f := fun (s : ℝ≥0) (y : E) =>
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s Fk y)
    hcont_meas
  have hliminf_le : liminf (fun s : ℝ≥0 => ∫⁻ y, killedTransitionENNReal Q
      (fun t ω ↦ ω.1 t) (domainExitTime D) s Fk y ∂sphereUniform x r) (𝓝[>] 0) ≤ Fk x := by
    refine liminf_le_of_frequently_le ?_
    refine (Filter.Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hmean_s s hs
  calc ∫⁻ y, Fk y ∂sphereUniform x r
      = ∫⁻ y, liminf (fun s : ℝ≥0 => killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s Fk y) (𝓝[>] 0) ∂sphereUniform x r :=
        lintegral_congr_ae (hliminf_eq.mono fun y hy => hy.symm)
    _ ≤ liminf (fun s : ℝ≥0 => ∫⁻ y, killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s Fk y ∂sphereUniform x r) (𝓝[>] 0) := hFatou
    _ ≤ Fk x := hliminf_le

-- The monotone convergence in the truncation level exceeds the default heartbeat limit.
/-- [kallenberg2021], Theorem 34.24, "only if" direction: an excessive function is super-harmonic
and lower semicontinuous. -/
private lemma isSuperharmonicOn_and_lowerSemicontinuousOn_of_isExcessiveOn {d : ℕ} [NeZero d]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) :
    IsSuperharmonicOn f D ∧ LowerSemicontinuousOn f D := by
  have hlsc : LowerSemicontinuousOn f D :=
    (isExcessiveOn_iff_lowerSemicontinuousOn hQ hD hf.measurable
      (fun t _ x hx => hf.le t x hx)).1 hf
  have hsup : IsSuperharmonicOn f D := by
    refine ⟨hf.measurable, fun x r hr hball => ?_⟩
    have haeD : ∀ᵐ y ∂sphereUniform x r, y ∈ D := by
      rw [ae_iff]
      change sphereUniform x r Dᶜ = 0
      apply measure_mono_null _ (sphereUniform_apply_compl_sphere x hr)
      exact Set.compl_subset_compl.2 (Metric.sphere_subset_closedBall.trans hball)
    have hlim : ∫⁻ y, f y ∂sphereUniform x r =
        ∫⁻ y, (⨆ k : ℕ, truncatedENNReal D f k) y ∂sphereUniform x r := by
      apply lintegral_congr_ae
      filter_upwards [haeD] with y hy
      rw [iSup_apply, iSup_truncatedENNReal, Set.indicator_of_mem hy]
    rw [hlim]
    simp only [iSup_apply]
    rw [lintegral_iSup (fun k => measurable_truncatedENNReal hD hlsc k) monotone_truncatedENNReal]
    exact iSup_le fun k => by
      have h1 := lintegral_sphereUniform_truncatedENNReal_le hQ hD hf k hr hball
      refine h1.trans ?_
      rw [truncatedENNReal_of_mem (hball (Metric.mem_closedBall_self hr.le))]
      exact min_le_left _ _
  exact ⟨hsup, hlsc⟩

/-- [kallenberg2021], Theorem 34.24 (Doob): on an open set `D`, a measurable function `f ≥ 0` is
excessive iff it is super-harmonic and lower semi-continuous. The values may be
infinite. The measurability of `f` on `D` is part of both notions. -/
theorem isExcessiveOn_iff_isSuperharmonicOn_and_lowerSemicontinuousOn
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    IsExcessiveOn Q f D ↔ IsSuperharmonicOn f D ∧ LowerSemicontinuousOn f D := by
  by_cases hd : d = 0
  · subst hd
    exact isExcessiveOn_iff_isSuperharmonicOn_and_lowerSemicontinuousOn_zero hQ hD f
  · let _ : NeZero d := ⟨hd⟩
    constructor
    · intro hf
      exact isSuperharmonicOn_and_lowerSemicontinuousOn_of_isExcessiveOn hQ hD hf
    · rintro ⟨hsup, hlsc⟩
      exact isExcessiveOn_of_isSuperharmonicOn_and_lowerSemicontinuousOn hQ hD hsup hlsc

end Kallenberg.Internal.PotentialTheory
