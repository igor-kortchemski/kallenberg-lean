/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.StoppedCovariation
public import Kallenberg.Internal.Semimartingales.IntegralDominatedConvergence
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # The covariation of an integral: [V·X, Y] = V·[X, Y]

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.OptionalCovariation`. The
formula `[V · X, Y] = V · [X, Y]` is proved by a monotone class argument. For `V = 1_{(s, ∞) × A}`
it is the formula for stopped processes, at the time equal to `s` on `A` and to `∞` off `A`. The
formula is linear in `V`, and it is kept by pointwise limits that are bounded on compacts along each
path, by dominated convergence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Left limits and uniform convergence -/

section Paths

/-- A bound on `[0, t]` is a bound for the left limits on `(0, t]`. -/
private lemma abs_leftLim_le {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {t : ℝ≥0} {C : ℝ} (hC : ∀ s ≤ t, |x s| ≤ C) {s : ℝ≥0} (hs : 0 < s)
    (hst : s ≤ t) : |Function.leftLim x s| ≤ C := by
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  refine le_of_tendsto (hx.tendsto_nhdsLT_leftLim s).abs ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hC r ((le_of_lt hr).trans hst)

/-- The left limit of a difference of regular paths. -/
private lemma leftLim_sub_of_isCadlag {x y : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y) (s : ℝ≥0) :
    Function.leftLim (fun r ↦ x r - y r) s = Function.leftLim x s - Function.leftLim y s := by
  simpa [sub_eq_add_neg] using leftLim_linear hx hy 1 (-1) s

/-- If regular paths converge uniformly on `[0, t]`, then their left limits are bounded on `(0, t]`
by one constant and converge there. -/
private lemma leftLim_bound_and_tendsto {x : ℕ → ℝ≥0 → ℝ} {y : ℝ≥0 → ℝ} (hx : ∀ n, IsCadlag (x n)) (hy : IsCadlag y) {t : ℝ≥0}
    (h : Tendsto (fun n ↦ ⨆ s ≤ t, ‖x n s - y s‖ₑ) atTop (𝓝 0)) :
    (∃ C : ℝ, ∀ n, ∀ s : ℝ≥0, 0 < s → s ≤ t → |Function.leftLim (x n) s| ≤ C) ∧
      ∀ s : ℝ≥0, 0 < s → s ≤ t → Tendsto (fun n ↦ Function.leftLim (x n) s) atTop (𝓝 (Function.leftLim y s)) := by
  have hd (n : ℕ) : IsCadlag fun s ↦ x n s - y s := (hx n).fun_sub hy
  have hfin (n : ℕ) : ⨆ s ≤ t, ‖x n s - y s‖ₑ ≠ ∞ := by
    obtain ⟨C, -, hC, -⟩ := exists_bound_leftLim_of_isCadlag (hd n) t
    refine ((iSup₂_le fun s hs ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))).ne
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hC s hs)
  let a : ℕ → ℝ := fun n ↦ (⨆ s ≤ t, ‖x n s - y s‖ₑ).toReal
  have ha : Tendsto a atTop (𝓝 0) := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hle (n : ℕ) (s : ℝ≥0) (hs : s ≤ t) : |x n s - y s| ≤ a n := by
    have h1 := ENNReal.toReal_mono (hfin n) (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖x n s - y s‖ₑ) s hs)
    rwa [toReal_enorm, Real.norm_eq_abs] at h1
  constructor
  · obtain ⟨B, hB⟩ := ha.bddAbove_range
    obtain ⟨C, -, hC, -⟩ := exists_bound_leftLim_of_isCadlag hy t
    refine ⟨B + C, fun n s hs hst ↦ abs_leftLim_le (hx n) (fun r hr ↦ ?_) hs hst⟩
    have h1 : |x n r| ≤ |x n r - y r| + |y r| := by
      have h2 := abs_add_le (x n r - y r) (y r)
      rwa [sub_add_cancel] at h2
    exact h1.trans (add_le_add ((hle n r hr).trans (hB ⟨n, rfl⟩)) (hC r hr))
  · intro s hs hst
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ha)
    rw [Real.dist_eq, ← leftLim_sub_of_isCadlag (hx n) hy s]
    exact abs_leftLim_le (hd n) (hle n) hs hst

end Paths

/-! ### The class of integrands -/

section Class

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The integrand `V` satisfies `[V · X, Y] = V · C`. -/
private def HasCovariationFormula (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X Y C V : ℝ≥0 → Ω → ℝ) : Prop :=
  IsLocallyBoundedPredictable 𝓕 P V ∧
    ∀ I : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P X V I → IsOptionalCovariation 𝓕 P I Y (finiteVariationIntegral V C)

/-- The generators `[0, ∞) × A` and `(t, ∞) × A` of the predictable σ-field are stable under
intersection. -/
private lemma isPiSystem_predictable_generators (𝓕 : Filtration ℝ≥0 m) :
    IsPiSystem ({B | ∃ A : Set Ω, MeasurableSet[𝓕 0] A ∧ B = Set.univ ×ˢ A} ∪
      {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧ B = Set.Ioi t ×ˢ A}) := by
  rintro B (⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩) C (⟨A', hA', rfl⟩ | ⟨s', A', hA', rfl⟩) -
  · exact .inl ⟨A ∩ A', hA.inter hA', by rw [Set.prod_inter_prod, Set.univ_inter]⟩
  · exact .inr ⟨s', A ∩ A', (𝓕.mono zero_le _ hA).inter hA', by rw [Set.prod_inter_prod, Set.univ_inter]⟩
  · exact .inr ⟨s, A ∩ A', hA.inter (𝓕.mono zero_le _ hA'), by rw [Set.prod_inter_prod, Set.inter_univ]⟩
  · exact .inr ⟨s ⊔ s', A ∩ A', (𝓕.mono le_sup_left _ hA).inter (𝓕.mono le_sup_right _ hA'), by
      rw [Set.prod_inter_prod, Set.Ioi_inter_Ioi]⟩

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The formula only depends on the values of the integrand on `(0, ∞)`. -/
private lemma HasCovariationFormula.congr (h𝓕 : 𝓕.IsCompleteFor P) {X Y C V V' : ℝ≥0 → Ω → ℝ} (h : HasCovariationFormula 𝓕 P X Y C V)
    (hV' : IsPredictableProcess 𝓕 P V') (hVV' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → V t ω = V' t ω) :
    HasCovariationFormula 𝓕 P X Y C V' := by
  refine ⟨IsLocallyBoundedPredictable.congr h.1 hV' hVV', fun I hI ↦ ?_⟩
  have h1 := h.2 I (IsPredictableIntegral.congr h𝓕 hI (.refl P X) h.1.isPredictableProcess
    (hVV'.mono fun ω h1 t ht ↦ (h1 t ht).symm) (.refl P I))
  refine IsOptionalCovariation.congr h𝓕 h1 (.refl P I) (.refl P Y) ?_
  filter_upwards [hVV'] with ω h2 t
  exact finiteVariationIntegral_congr_of_pos C h2 t

/-- The formula is linear in the integrand. -/
private lemma HasCovariationFormula.linear (h𝓕 : 𝓕.IsCompleteFor P) {X Y C U V : ℝ≥0 → Ω → ℝ} (hC : IsOptionalCovariation 𝓕 P X Y C)
    (hU : HasCovariationFormula 𝓕 P X Y C U) (hV : HasCovariationFormula 𝓕 P X Y C V) (a b : ℝ) :
    HasCovariationFormula 𝓕 P X Y C fun t ω ↦ a * U t ω + b * V t ω := by
  have hb := IsLocallyBoundedPredictable.add (IsLocallyBoundedPredictable.const_mul hU.1 a) (IsLocallyBoundedPredictable.const_mul hV.1 b)
  refine ⟨hb, fun I hI ↦ ?_⟩
  obtain ⟨hX, hY⟩ := isSemimartingale_of_isOptionalCovariation hC
  obtain ⟨-, hCc, -, hCv⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hX hY).2.2 C hC
  obtain ⟨J, hJ⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hX hU.1).1
  obtain ⟨K, hK⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hX hV.1).1
  refine IsOptionalCovariation.congr h𝓕 (isOptionalCovariation_linear h𝓕 (hU.2 J hJ) (hV.2 K hK) a b) ?_ (.refl P Y)
    (finiteVariationIntegral_linear_integrand hCc hCv hU.1 hV.1 a b).symm
  exact (exists_isPredictableIntegral_and_unique h𝓕 hX hb).2.1 _ _ (isPredictableIntegral_linear h𝓕 hJ hK hK a b).1 hI

/-- The formula for `V = 1_{(τ, ∞)}`: it is the formula for stopped processes. -/
private lemma hasCovariationFormula_indicator_Ioi (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsOptionalCovariation 𝓕 P X Y C)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    HasCovariationFormula 𝓕 P X Y C fun t ω ↦ {ω | τ ω < t}.indicator (fun _ ↦ 1) ω := by
  obtain ⟨hX, hY⟩ := isSemimartingale_of_isOptionalCovariation hC
  obtain ⟨hCa, hCc, -, hCv⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hX hY).2.2 C hC
  have hCs := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 C hCa hCc hCv
  have h1 := isPredictableIntegral_indicator_Ioi h𝓕 hX hτ (ξ := fun _ ↦ 1) measurable_const
  have h2 := isPredictableIntegral_indicator_Ioi h𝓕 hCs hτ (ξ := fun _ ↦ 1) measurable_const
  refine ⟨h1.1, fun I hI ↦ ?_⟩
  have h3 := ((isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 h1.1).2 C _ hCa hCc hCv).1 h2
  have h4 := isOptionalCovariation_linear h𝓕 hC (isOptionalCovariation_stoppedProcess h𝓕 hC hτ).1 1 (-1)
  refine IsOptionalCovariation.congr h𝓕 h4 (.trans (.of_forall fun ω t ↦ ?_)
    ((exists_isPredictableIntegral_and_unique h𝓕 hX h1.1).2.1 _ _ h1 hI)) (.refl P Y) (.trans (.of_forall fun ω t ↦ ?_) h3)
  · dsimp only
    ring
  · dsimp only
    ring

/-- The formula is kept by pointwise limits, if almost surely the integrands are bounded on every
interval `(0, t]` by one constant. -/
private lemma hasCovariationFormula_of_tendsto (h𝓕 : 𝓕.IsCompleteFor P) {X Y C V : ℝ≥0 → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) (hW : ∀ n, HasCovariationFormula 𝓕 P X Y C (W n)) (hV : IsLocallyBoundedPredictable 𝓕 P V)
    (hbound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ K : ℝ, ∀ n, ∀ s : ℝ≥0, 0 < s → s ≤ t → |W n s ω| ≤ K)
    (hlim : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → Tendsto (fun n ↦ W n s ω) atTop (𝓝 (V s ω))) :
    HasCovariationFormula 𝓕 P X Y C V := by
  refine ⟨hV, fun I hI ↦ ?_⟩
  obtain ⟨hX, hY⟩ := isSemimartingale_of_isOptionalCovariation hC
  obtain ⟨-, hCc, -, hCv⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hX hY).2.2 C hC
  obtain ⟨hIs, hI0⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hX hV).2.2 I hI
  have hYb : IsLocallyBoundedPredictable 𝓕 P (leftLimProcess Y) :=
    isLocallyBoundedPredictable_leftLimProcess h𝓕 hY.choose_spec.choose_spec.adapted (ae_isCadlag_of_isSemimartingale hY)
  choose In hIn using fun n ↦ (exists_isPredictableIntegral_and_unique h𝓕 hX (hW n).1).1
  have hInr (n : ℕ) := (exists_isPredictableIntegral_and_unique h𝓕 hX (hW n).1).2.2 (In n) (hIn n)
  choose Kn Jn hKn hJn hDn using fun n ↦ (hW n).2 (In n) (hIn n)
  obtain ⟨D, hD⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hIs hY).1
  refine IsOptionalCovariation.congr h𝓕 hD (.refl P I) (.refl P Y) ?_
  obtain ⟨K, J, hK, hJ, hDKJ⟩ := hD
  -- `W n · X → V · X`
  have c1 (t : ℝ≥0) : TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ In n s ω - I s ω) t) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_runningSup_sub_predictableIntegral_of_ae_bounded h𝓕 hIn hI (hbound.mono fun ω h ↦ h t)
      (hlim.mono fun ω h s hs _ ↦ h s hs)
  obtain ⟨φ, hφ, a1⟩ := exists_subseq_ae_tendsto_runningSup c1
  -- `Y_- · (W n · X) → Y_- · (V · X)`, by the chain rule
  have hJn' (n : ℕ) := (isPredictableIntegral_chain_rule h𝓕 hYb (hIn (φ n)) (Jn (φ n))).1 (hJn (φ n))
  have hJ' := (isPredictableIntegral_chain_rule h𝓕 hYb hI J).1 hJ
  have c2 (t : ℝ≥0) : TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ Jn (φ n) s ω - J s ω) t) atTop (fun _ ↦ 0) := by
    refine tendstoInMeasure_runningSup_sub_predictableIntegral_of_ae_bounded h𝓕 hJn' hJ' ?_ ?_
    · filter_upwards [hbound, ae_exists_bound_of_isLocallyBoundedPredictable hYb] with ω h1 h2
      obtain ⟨B, hB⟩ := h1 t
      obtain ⟨B', hB'⟩ := h2 t
      refine ⟨B' * B, fun n s hs hst ↦ ?_⟩
      rw [abs_mul]
      exact mul_le_mul (hB' s hs hst) (hB (φ n) s hs hst) (abs_nonneg _) ((abs_nonneg _).trans (hB' s hs hst))
    · filter_upwards [hlim] with ω h1 s hs _
      exact ((h1 s hs).comp hφ.tendsto_atTop).const_mul _
  obtain ⟨ψ, hψ, a2⟩ := exists_subseq_ae_tendsto_runningSup c2
  -- `(W n · X)_- · Y → (V · X)_- · Y` along the subsequence
  have c3 (t : ℝ≥0) :
      TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ Kn (φ (ψ n)) s ω - K s ω) t) atTop (fun _ ↦ 0) := by
    have h1 : ∀ᵐ ω ∂P, (∃ B : ℝ, ∀ n, ∀ s : ℝ≥0, 0 < s → s ≤ t → |leftLimProcess (In (φ n)) s ω| ≤ B) ∧
        ∀ s : ℝ≥0, 0 < s → s ≤ t → Tendsto (fun n ↦ leftLimProcess (In (φ n)) s ω) atTop (𝓝 (leftLimProcess I s ω)) := by
      filter_upwards [a1, ae_all_iff.2 fun n ↦ ae_isCadlag_of_isSemimartingale (hInr n).1, ae_isCadlag_of_isSemimartingale hIs]
        with ω h2 h3 h4
      exact leftLim_bound_and_tendsto (fun n ↦ h3 (φ n)) h4 (h2 t)
    refine tendstoInMeasure_runningSup_sub_predictableIntegral_of_ae_bounded h𝓕 (fun n ↦ hKn (φ (ψ n))) hK ?_ ?_
    · filter_upwards [h1] with ω ⟨⟨B, hB⟩, _⟩
      exact ⟨B, fun n ↦ hB (ψ n)⟩
    · filter_upwards [h1] with ω ⟨_, h2⟩ s hs hst
      exact (h2 s hs hst).comp hψ.tendsto_atTop
  obtain ⟨χ, hχ, a3⟩ := exists_subseq_ae_tendsto_runningSup c3
  -- uniform convergence on compacts gives convergence at each time
  have hpt {Z : ℕ → ℝ≥0 → Ω → ℝ} {Z' : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
      (h : Tendsto (fun n ↦ runningSup (fun s ω ↦ Z n s ω - Z' s ω) t ω) atTop (𝓝 0)) :
      Tendsto (fun n ↦ Z n t ω) atTop (𝓝 (Z' t ω)) := by
    refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) fun n ↦ ?_)
    dsimp only
    rw [edist_eq_enorm_sub]
    exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖Z n s ω - Z' s ω‖ₑ) t le_rfl
  filter_upwards [a1, a2, a3, hDKJ, ae_all_iff.2 hDn, hI0, ae_all_iff.2 fun n ↦ (hInr n).2, hbound, hlim, hCc, hCv,
    ae_all_iff.2 fun n ↦ ae_measurable_path_of_isPredictableProcess (hW n).1.isPredictableProcess]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 t
  obtain ⟨B, hB⟩ := h8 t
  have l0 : Tendsto (fun n ↦ finiteVariationIntegral (W n) C t ω) atTop (𝓝 (finiteVariationIntegral V C t ω)) :=
    (tendsto_pathIntegral_of_dominated h11 h10.isRightContinuous (g := fun _ ↦ B) (fun n ↦ (h12 n).aestronglyMeasurable)
      (integrableOn_const (pathVariationMeasure_Ioc_lt_top h11 h10.isRightContinuous t).ne)
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦ hB n s hs.1 hs.2))
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦ h9 s hs.1))).2 t le_rfl
  have l1 := (hpt (h1 t)).comp (hψ.comp hχ).tendsto_atTop
  have l2 := (hpt (h2 t)).comp hχ.tendsto_atTop
  have l3 := hpt (h3 t)
  have l4 := l0.comp (hφ.comp (hψ.comp hχ)).tendsto_atTop
  refine tendsto_nhds_unique ?_ l4
  rw [h4 t, h6]
  refine (((l1.mul_const (Y t ω)).sub_const (0 * Y 0 ω)).sub l3 |>.sub l2).congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [h5 (φ (ψ (χ n))) t, h7]

/-- The formula for the indicator of a set of the predictable σ-field. -/
private lemma hasCovariationFormula_indicator (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsOptionalCovariation 𝓕 P X Y C)
    {S : Set (ℝ≥0 × Ω)} (hS : MeasurableSet[𝓕.predictable] S) :
    HasCovariationFormula 𝓕 P X Y C fun t ω ↦ S.indicator (fun _ ↦ 1) (t, ω) := by
  classical
  have hpred {S : Set (ℝ≥0 × Ω)} (hS : MeasurableSet[𝓕.predictable] S) :
      IsStronglyPredictable 𝓕 fun t ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (t, ω) := by
    have h1 : StronglyMeasurable[𝓕.predictable] fun _ : ℝ≥0 × Ω ↦ (1 : ℝ) := @stronglyMeasurable_const _ _ 𝓕.predictable _ _
    exact StronglyMeasurable.indicator h1 hS
  have hbd (S : Set (ℝ≥0 × Ω)) (t : ℝ≥0) (ω : Ω) : |S.indicator (fun _ ↦ (1 : ℝ)) (t, ω)| ≤ 1 := by
    rw [Set.indicator_apply]
    split_ifs <;> simp
  -- the rectangles `(s, ∞) × A`
  have hrect (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
      HasCovariationFormula 𝓕 P X Y C fun t ω ↦ (Set.Ioi s ×ˢ A).indicator (fun _ ↦ 1) (t, ω) := by
    obtain ⟨h, hh⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 s
    have h1 := hasCovariationFormula_indicator_Ioi h𝓕 hC (isStoppingTime_restrictTime h (A := A) (by rwa [hh]))
    convert h1 using 3 with t ω
    have h2 : (t, ω) ∈ Set.Ioi s ×ˢ A ↔ ω ∈ {ω | restrictTime (fun _ ↦ (s : WithTop ℝ≥0)) A ω < t} := by
      rw [Set.mem_ofPred_eq, restrictTime]
      by_cases hω : ω ∈ A
      · rw [ite_eq_left hω]
        exact ⟨fun h3 ↦ WithTop.coe_lt_coe.2 h3.1, fun h3 ↦ ⟨(WithTop.coe_lt_coe.1 h3 : s < t), hω⟩⟩
      · rw [ite_eq_right hω]
        exact ⟨fun h3 ↦ absurd h3.2 hω, fun h3 ↦ absurd h3 not_top_lt⟩
    simp only [Set.indicator_apply, h2]
  have hempty : HasCovariationFormula 𝓕 P X Y C fun t ω ↦ (∅ : Set (ℝ≥0 × Ω)).indicator (fun _ ↦ 1) (t, ω) := by
    simpa only [Set.prod_empty] using hrect 0 (A := ∅) (@MeasurableSet.empty _ (𝓕 0))
  have huniv : HasCovariationFormula 𝓕 P X Y C fun _ _ ↦ 1 := by
    have h0 : IsStronglyPredictable 𝓕 fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ) := @stronglyMeasurable_const _ _ 𝓕.predictable _ _
    refine HasCovariationFormula.congr h𝓕 (hrect 0 (@MeasurableSet.univ _ (𝓕 0))) ⟨_, h0, .refl P _⟩ (.of_forall fun ω t ht ↦ ?_)
    have h1 : (t, ω) ∈ Set.Ioi (0 : ℝ≥0) ×ˢ (Set.univ : Set Ω) := ⟨ht, Set.mem_univ ω⟩
    exact Set.indicator_of_mem h1 _
  induction S, hS using MeasurableSpace.induction_on_inter (Kallenberg.Internal.Compensator.predictable_eq_generateFrom_prod 𝓕)
    (isPiSystem_predictable_generators 𝓕) with
  | empty => exact hempty
  | basic S hS =>
    rcases hS with ⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩
    · have hm : MeasurableSet[𝓕.predictable] (Set.univ ×ˢ A : Set (ℝ≥0 × Ω)) := by
        rw [Kallenberg.Internal.Compensator.predictable_eq_generateFrom_prod 𝓕]
        exact MeasurableSpace.measurableSet_generateFrom (.inl ⟨A, hA, rfl⟩)
      refine HasCovariationFormula.congr h𝓕 (hrect 0 hA) ⟨_, hpred hm, .refl P _⟩ (.of_forall fun ω t ht ↦ ?_)
      simp only [Set.indicator_apply, Set.mem_prod, Set.mem_Ioi, ht, Set.mem_univ]
    · exact hrect s hA
  | compl S hS ih =>
    convert HasCovariationFormula.linear h𝓕 hC huniv ih 1 (-1) using 3 with t ω
    by_cases h : (t, ω) ∈ S <;> simp [h]
  | iUnion f hd hf ih =>
    -- finite unions
    have hfin (n : ℕ) : HasCovariationFormula 𝓕 P X Y C fun t ω ↦ (⋃ i < n, f i).indicator (fun _ ↦ 1) (t, ω) := by
      induction n with
      | zero => simpa using hempty
      | succ n ihn =>
        convert HasCovariationFormula.linear h𝓕 hC ihn (ih n) 1 1 using 3 with t ω
        have hdj : Disjoint (⋃ i < n, f i) (f n) := by
          simp only [Set.disjoint_iUnion_left]
          exact fun i hi ↦ hd hi.ne
        rw [Set.biUnion_lt_succ, Set.indicator_union_of_disjoint hdj, one_mul, one_mul]
    refine hasCovariationFormula_of_tendsto h𝓕 hC hfin (isLocallyBoundedPredictable_of_bound ⟨_, hpred (.iUnion hf), .refl P _⟩ (hbd _))
      (.of_forall fun ω t ↦ ⟨1, fun n s _ _ ↦ hbd _ s ω⟩) (.of_forall fun ω s _ ↦ ?_)
    by_cases h : (s, ω) ∈ ⋃ i, f i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      rw [Set.indicator_of_mem h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop i] with n hn
      have h1 : (s, ω) ∈ ⋃ i < n, f i := Set.mem_iUnion₂.2 ⟨i, hn, hi⟩
      exact (Set.indicator_of_mem h1 fun _ ↦ (1 : ℝ)).symm
    · rw [Set.indicator_of_notMem h]
      refine tendsto_const_nhds.congr fun n ↦ (Set.indicator_of_notMem (fun h1 ↦ h ?_) _).symm
      obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.1 h1
      exact Set.mem_iUnion.2 ⟨i, hi⟩

/-- The formula for a simple function of the predictable σ-field. -/
private lemma hasCovariationFormula_simpleFunc (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsOptionalCovariation 𝓕 P X Y C)
    (f : @SimpleFunc (ℝ≥0 × Ω) 𝓕.predictable ℝ) : HasCovariationFormula 𝓕 P X Y C fun t ω ↦ f (t, ω) := by
  classical
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  induction f using SimpleFunc.induction with
  | const c hs =>
    have h1 := hasCovariationFormula_indicator h𝓕 hC hs
    convert HasCovariationFormula.linear h𝓕 hC h1 h1 c 0 using 3 with t ω
    simp [SimpleFunc.coe_piecewise, Set.piecewise, Set.indicator_apply]
  | add _ hf hg =>
    convert HasCovariationFormula.linear h𝓕 hC hf hg 1 1 using 3 with t ω
    rw [SimpleFunc.coe_add, Pi.add_apply, one_mul, one_mul]

/-- [kallenberg2021], Theorem 20.6 (v): `[V · X, Y] = V · [X, Y]` for `V` locally bounded and
predictable. The right-hand side is a Stieltjes integral, for each `ω`. -/
theorem isOptionalCovariation_predictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X Y V I C : ℝ≥0 → Ω → ℝ}
    (hI : IsPredictableIntegral 𝓕 P X V I) (hC : IsOptionalCovariation 𝓕 P X Y C) :
    IsOptionalCovariation 𝓕 P I Y (finiteVariationIntegral V C) := by
  obtain ⟨V', hV', hVV'⟩ := hI.1.isPredictableProcess
  have hb : IsLocallyBoundedPredictable 𝓕 P V' :=
    IsLocallyBoundedPredictable.congr hI.1 ⟨V', hV', .refl P V'⟩ (hVV'.mono fun ω h t _ ↦ h t)
  have hm : Measurable[𝓕.predictable] (Function.uncurry V') := StronglyMeasurable.measurable hV'
  have h1 : HasCovariationFormula 𝓕 P X Y C V' := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    refine hasCovariationFormula_of_tendsto h𝓕 hC
      (fun n ↦ hasCovariationFormula_simpleFunc h𝓕 hC (SimpleFunc.approxOn (Function.uncurry V') hm Set.univ 0 (Set.mem_univ 0) n)) hb ?_
      (.of_forall fun ω s _ ↦ SimpleFunc.tendsto_approxOn hm (Set.mem_univ 0) (x := (s, ω)) (by simp))
    filter_upwards [ae_exists_bound_of_isLocallyBoundedPredictable hb] with ω h2 t
    obtain ⟨B, hB⟩ := h2 t
    exact ⟨B + B, fun n s hs hst ↦ (SimpleFunc.norm_approxOn_zero_le hm (Set.mem_univ 0) (s, ω) n).trans
      (add_le_add (hB s hs hst) (hB s hs hst))⟩
  exact (HasCovariationFormula.congr h𝓕 h1 hI.1.isPredictableProcess (hVV'.mono fun ω h t _ ↦ (h t).symm)).2 I hI

end Class

end Kallenberg.Internal.Semimartingales
