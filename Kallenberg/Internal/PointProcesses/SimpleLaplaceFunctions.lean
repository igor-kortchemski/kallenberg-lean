/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness

/-! Simple functions over dissecting semirings: measurability, Laplace-functional identities, and
evaluation tuples. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Kallenberg.Internal.PointProcesses

/-! ### Simple functions over dissecting semirings -/

/-- A simple function over a dissecting semiring is measurable. -/
lemma measurable_of_isSimpleOver {S : Type*} [MeasurableSpace S]
    {C : Set (Set S)} (hm : ∀ B ∈ C, MeasurableSet B) {f : S → ℝ≥0} (hf : IsSimpleOver C f) :
    Measurable f := by
  obtain ⟨F, c, hFC, rfl⟩ := hf
  refine Finset.measurable_fun_sum F fun B hB => ?_
  exact measurable_const.indicator (hm B (hFC hB))

/-- The Laplace functional of an `ℝ≥0∞`-valued random variable is analytic on the positive
half-line. -/
private lemma analyticOnNhd_laplace_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X) :
    AnalyticOnNhd ℝ (fun s : ℝ => ∫ ω, ENNReal.expNeg (ENNReal.ofReal s * X ω) ∂P)
      (Set.Ioi 0) := by
  classical
  let Sfin : Set Ω := {ω | X ω ≠ ∞}
  have hSfin : MeasurableSet Sfin := by
    have h : Sfin = (X ⁻¹' {⊤})ᶜ := by
      ext ω
      simp [Sfin]
    rw [h]
    exact (hX (measurableSet_singleton (⊤ : ℝ≥0∞))).compl
  let Pfin : Measure Ω := P.restrict Sfin
  let Z : Ω → ℝ := fun ω => -(X ω).toReal
  have hZ : Measurable Z := by
    have hto : Measurable fun ω : Ω => (X ω).toReal := ENNReal.measurable_toReal.comp hX
    exact measurable_neg.comp hto
  have hIoi : Set.Ioi (0 : ℝ) ⊆ interior (integrableExpSet Z Pfin) := by
    intro s hs
    have hsub : Set.Ioi (0 : ℝ) ⊆ integrableExpSet Z Pfin := by
      intro t ht
      rw [integrableExpSet, Set.mem_ofPred_eq]
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)
      · exact (Real.continuous_exp.measurable.comp (measurable_const.mul hZ)).aestronglyMeasurable
      · have hZle : Z ω ≤ 0 := by
          dsimp [Z]
          exact neg_nonpos.mpr ENNReal.toReal_nonneg
        have hle : t * Z ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hZle
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr hle
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs) hsub)
  have hmgf_ana : AnalyticOnNhd ℝ (mgf Z Pfin) (Set.Ioi 0) := by
    intro s hs
    exact analyticAt_mgf (hIoi hs)
  refine hmgf_ana.congr isOpen_Ioi ?_
  intro s hs
  have hspos : 0 < s := hs
  have hleft : (fun ω : Ω => ENNReal.expNeg (ENNReal.ofReal s * X ω)) =
      Sfin.indicator (fun ω => Real.exp (s * Z ω)) := by
    funext ω
    by_cases hω : ω ∈ Sfin
    · rw [Set.indicator_of_mem hω]
      have hne : X ω ≠ ∞ := by simpa [Sfin] using hω
      have hof : ENNReal.ofReal s * X ω = ENNReal.ofReal (s * (X ω).toReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hne]
        rw [← ENNReal.ofReal_mul (le_of_lt hspos)]
      have hexp : ENNReal.expNeg (ENNReal.ofReal (s * (X ω).toReal)) = Real.exp (s * Z ω) := by
        unfold ENNReal.expNeg
        rw [ite_eq_right ENNReal.ofReal_ne_top]
        rw [ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hspos) ENNReal.toReal_nonneg)]
        simp only [Z]
        ring_nf
      rw [hof, hexp]
    · rw [Set.indicator_of_notMem hω]
      have htop : X ω = ∞ := by simpa [Sfin] using hω
      rw [htop]
      have hne : (ENNReal.ofReal s : ℝ≥0∞) ≠ 0 := by
        rwa [ENNReal.ofReal_ne_zero_iff]
      rw [ENNReal.mul_top hne]
      exact ENNReal.expNeg_top
  change mgf Z Pfin s = ∫ ω, ENNReal.expNeg (ENNReal.ofReal s * X ω) ∂P
  rw [mgf, hleft, integral_indicator hSfin]

/-- Identity theorem for Laplace functionals: equality on an initial interval determines equality
on the positive half-line. -/
private lemma eq_of_laplace_integral_eq_Ioc {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P']
    {X : Ω → ℝ≥0∞} {Y : Ω' → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s ∈ Set.Ioc 0 δ,
      ∫ ω, ENNReal.expNeg (ENNReal.ofReal s * X ω) ∂P =
      ∫ ω', ENNReal.expNeg (ENNReal.ofReal s * Y ω') ∂P')
    {s : ℝ} (hs : 0 < s) :
    ∫ ω, ENNReal.expNeg (ENNReal.ofReal s * X ω) ∂P =
    ∫ ω', ENNReal.expNeg (ENNReal.ofReal s * Y ω') ∂P' := by
  let F : ℝ → ℝ := fun s => ∫ ω, ENNReal.expNeg (ENNReal.ofReal s * X ω) ∂P
  let G : ℝ → ℝ := fun s => ∫ ω', ENNReal.expNeg (ENNReal.ofReal s * Y ω') ∂P'
  have hF : AnalyticOnNhd ℝ F (Set.Ioi 0) := analyticOnNhd_laplace_integral hX
  have hG : AnalyticOnNhd ℝ G (Set.Ioi 0) := analyticOnNhd_laplace_integral hY
  have hz0 : δ / 2 ∈ Set.Ioi (0 : ℝ) := by
    change 0 < δ / 2
    linarith
  have hev : F =ᶠ[𝓝 (δ / 2)] G := by
    have hopen : Set.Ioo (δ / 4) (3 * δ / 4) ∈ 𝓝 (δ / 2) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    refine Filter.mem_of_superset hopen ?_
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htδ : t ≤ δ := by linarith [ht.2]
    exact h t ⟨ht0, htδ⟩
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG isPreconnected_Ioi hz0 hev hs

/-- A nonnegative scalar multiple of a simple function over a dissecting semiring is again simple
over that semiring. -/
private lemma isSimpleOver_nnreal_mul {S : Type*} {C : Set (Set S)} {f : S → ℝ≥0}
    (hf : IsSimpleOver C f) (t : ℝ≥0) :
    IsSimpleOver C (fun s => t * f s) := by
  obtain ⟨F, c, hFC, hf_eq⟩ := hf
  refine ⟨F, fun B => t * c B, hFC, ?_⟩
  rw [hf_eq]
  funext s
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  by_cases hs : s ∈ B <;> simp [hs]

/-- The integral of a nonnegative scalar multiple of a function with respect to a measure. -/
private lemma lintegral_nnreal_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0} (hf : Measurable fun x => (f x : ℝ≥0∞)) (t : ℝ≥0) :
    ∫⁻ x, ((t * f x : ℝ≥0) : ℝ≥0∞) ∂μ = (t : ℝ≥0∞) * ∫⁻ x, (f x : ℝ≥0∞) ∂μ := by
  rw [← lintegral_const_mul (t : ℝ≥0∞) hf]
  refine lintegral_congr fun x => ?_
  norm_cast

/-- A simple function over a dissecting semiring is bounded by the sum of its coefficients. -/
private lemma isSimpleOver_le_sum {S : Type*} {C : Set (Set S)} {f : S → ℝ≥0}
    (_hf : IsSimpleOver C f) (F : Finset (Set S)) (c : Set S → ℝ≥0)
    (hf_eq : f = fun s ↦ ∑ B ∈ F, B.indicator (fun _ ↦ c B) s) :
    ∀ s, f s ≤ ∑ B ∈ F, c B := by
  intro s
  rw [hf_eq]
  refine Finset.sum_le_sum fun B hB => ?_
  by_cases hs : s ∈ B <;> simp [hs]

/-- The identity theorem extends the Laplace functional identity from simple functions of size at
most one to all simple functions over a dissecting semiring. -/
lemma laplace_eq_of_isSimpleOver {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace S] [Bornology S] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ : Ω → Measure S} {η : Ω' → Measure S}
    (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {C : Set (Set S)} (hm : ∀ B ∈ C, MeasurableSet B)
    (h : ∀ f : S → ℝ≥0, IsSimpleOver C f → (∀ s, f s ≤ 1) →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P')
    {f : S → ℝ≥0} (hf : IsSimpleOver C f) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
    ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P' := by
  classical
  obtain ⟨F, c, hFC, hf_eq⟩ := hf
  let X : Ω → ℝ≥0∞ := fun ω => ∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω
  let Y : Ω' → ℝ≥0∞ := fun ω' => ∫⁻ s, (f s : ℝ≥0∞) ∂η ω'
  have hfm : Measurable f := measurable_of_isSimpleOver hm ⟨F, c, hFC, hf_eq⟩
  have hfm' : Measurable fun s => (f s : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp hfm
  have hX : Measurable X :=
    (Measure.measurable_lintegral hfm').comp hξ.measurable
  have hY : Measurable Y :=
    (Measure.measurable_lintegral hfm').comp hη.measurable
  let M : ℝ≥0 := ∑ B ∈ F, c B
  let δ : ℝ := ((M + 1 : ℝ≥0) : ℝ)⁻¹
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hmain : ∀ s ∈ Set.Ioc 0 δ,
      ∫ ω, ENNReal.expNeg (ENNReal.ofReal s * X ω) ∂P =
      ∫ ω', ENNReal.expNeg (ENNReal.ofReal s * Y ω') ∂P' := by
    intro s hs
    let t : ℝ≥0 := ⟨s, le_of_lt hs.1⟩
    have ht_le : t ≤ (M + 1)⁻¹ := by
      rw [← NNReal.coe_le_coe]
      have hsδ : s ≤ δ := hs.2
      have hcast : (t : ℝ) = s := rfl
      have hsδ' : s ≤ ((M : ℝ) + 1)⁻¹ := by
        simpa [δ, NNReal.coe_add] using hsδ
      simpa [hcast, NNReal.coe_add] using hsδ'
    have hg_simple : IsSimpleOver C (fun x => t * f x) := isSimpleOver_nnreal_mul ⟨F, c, hFC, hf_eq⟩ t
    have hg_le_one : ∀ x, t * f x ≤ 1 := by
      intro x
      have hfM : f x ≤ M := isSimpleOver_le_sum ⟨F, c, hFC, hf_eq⟩ F c hf_eq x
      have htM : t * M ≤ 1 := by
        rw [← NNReal.coe_le_coe]
        push_cast
        have hden : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have ht' : (t : ℝ) ≤ ((M : ℝ) + 1)⁻¹ := by
          have := ht_le
          rw [← NNReal.coe_le_coe] at this
          simpa [NNReal.coe_inv] using this
        calc
          (t : ℝ) * (M : ℝ) ≤ ((M : ℝ) + 1)⁻¹ * (M : ℝ) :=
            mul_le_mul_of_nonneg_right ht' (by positivity)
          _ = (M : ℝ) / ((M : ℝ) + 1) := by field_simp
          _ ≤ 1 := by
            rw [div_le_one hden]
            linarith
      exact (mul_le_mul_of_nonneg_left hfM (by positivity : (0 : ℝ≥0) ≤ t)).trans htM
    have hh := h (fun x => t * f x) hg_simple hg_le_one
    have hXint : ∀ ω, ∫⁻ x, (((t * f x : ℝ≥0)) : ℝ≥0∞) ∂ξ ω = (t : ℝ≥0∞) * X ω :=
      fun ω => lintegral_nnreal_mul (μ := ξ ω) hfm' t
    have hYint : ∀ ω', ∫⁻ x, (((t * f x : ℝ≥0)) : ℝ≥0∞) ∂η ω' = (t : ℝ≥0∞) * Y ω' :=
      fun ω' => lintegral_nnreal_mul (μ := η ω') hfm' t
    have hofReal : (t : ℝ≥0∞) = ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    dsimp only [X, Y]
    simp_rw [hXint, hYint] at hh
    simpa only [hofReal] using hh
  have h1 := eq_of_laplace_integral_eq_Ioc hX hY hδ hmain (s := 1) one_pos
  simpa only [ENNReal.ofReal_one, one_mul] using h1

/-- An indexed indicator sum over distinct semiring sets is a simple function over the
semiring. -/
private lemma isSimpleOver_indexed_indicator {S : Type*} {C : Set (Set S)} {n : ℕ}
    {B : Fin n → Set S} (hB : ∀ i, B i ∈ C) (hBinj : Function.Injective B)
    (c : Fin n → ℝ≥0) :
    IsSimpleOver C (fun s => ∑ i, (B i).indicator (fun _ => c i) s) := by
  classical
  let F : Finset (Set S) := Finset.univ.image B
  let c' : Set S → ℝ≥0 := fun A =>
    if h : ∃ i, B i = A then c (Classical.choose h) else 0
  have hc' : ∀ i, c' (B i) = c i := by
    intro i
    have h : ∃ j, B j = B i := ⟨i, rfl⟩
    dsimp only [c']
    rw [dite_eq_left h]
    congr 1
    exact hBinj (Classical.choose_spec h)
  refine ⟨F, c', ?_, ?_⟩
  · intro A hA
    simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hA
    obtain ⟨i, rfl⟩ := hA
    exact hB i
  · funext s
    change (∑ i, (B i).indicator (fun _ => c i) s) =
      ∑ A ∈ Finset.univ.image B, A.indicator (fun _ => c' A) s
    rw [Finset.sum_image (fun x _ y _ h => hBinj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc' i]

/-- The integral of an indexed indicator sum is the corresponding finite sum of masses. -/
private lemma lintegral_indexed_indicator_eq_sum {S : Type*} [MeasurableSpace S] {n : ℕ}
    {B : Fin n → Set S} (hBm : ∀ i, MeasurableSet (B i)) (c : Fin n → ℝ≥0) (μ : Measure S) :
    ∫⁻ s, ((∑ i, (B i).indicator (fun _ => c i) s : ℝ≥0) : ℝ≥0∞) ∂μ =
      ∑ i, (c i : ℝ≥0∞) * μ (B i) := by
  have hfun : (fun s => ((∑ i, (B i).indicator (fun _ => c i) s : ℝ≥0) : ℝ≥0∞)) =
      fun s => ∑ i, (B i).indicator (fun _ => (c i : ℝ≥0∞)) s := by
    funext s
    rw [ENNReal.ofNNReal_finsetSum]
    simp only [ENNReal.coe_indicator]
  rw [hfun, lintegral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact lintegral_indicator_const (hBm i) (c i : ℝ≥0∞)
  · intro i _
    exact measurable_const.indicator (hBm i)

/-- The compactified exponential of a finite sum of nonnegative-coefficient masses. -/
private lemma expNeg_finset_sum_ofReal_mul_eq {n : ℕ} (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (a : Fin n → ℝ≥0∞) (ha : ∀ i, a i ≠ ∞) :
    Real.exp (-∑ i, u i * (a i).toReal) =
      ENNReal.expNeg (∑ i, ENNReal.ofReal (u i) * a i) := by
  let term : Fin n → ℝ≥0∞ := fun i => ENNReal.ofReal (u i) * a i
  have hterm_ne_top : ∀ i, term i ≠ ∞ := by
    intro i
    exact ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (ha i)))
  have hsum_ne_top : (∑ i, term i) ≠ ∞ := by
    exact ne_of_lt (by
      rw [ENNReal.sum_lt_top]
      intro i _
      exact lt_top_iff_ne_top.mpr (hterm_ne_top i))
  have hsum_toReal : (∑ i, term i).toReal = ∑ i, u i * (a i).toReal := by
    rw [ENNReal.toReal_sum (fun i _ => hterm_ne_top i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [term]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hu i)]
  have hofReal : ENNReal.ofReal (∑ i, u i * (a i).toReal) = ∑ i, term i := by
    rw [← hsum_toReal, ENNReal.ofReal_toReal hsum_ne_top]
  have hr : 0 ≤ ∑ i, u i * (a i).toReal :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hu i) ENNReal.toReal_nonneg
  change Real.exp (-∑ i, u i * (a i).toReal) = ENNReal.expNeg (∑ i, term i)
  rw [← hofReal]
  exact (expNeg_ofReal hr).symm

/-- Laplace equality on simple functions over `C` determines the law of the vector of masses on
any distinct finite tuple of sets of `C`. -/
private lemma map_toLp_toReal_eq_of_laplace_simple {Ω Ω' S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace S] [Bornology S] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ : Ω → Measure S} {η : Ω' → Measure S}
    (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {C : Set (Set S)} (hm : ∀ B ∈ C, MeasurableSet B) (hb : ∀ B ∈ C, Bornology.IsBounded B)
    (hLap : ∀ f : S → ℝ≥0, IsSimpleOver C f →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P')
    {n : ℕ} {B : Fin n → Set S} (hB : ∀ i, B i ∈ C) (hBinj : Function.Injective B) :
    P.map (fun ω => WithLp.toLp 2 (fun i : Fin n => (ξ ω (B i)).toReal)) =
      P'.map (fun ω' => WithLp.toLp 2 (fun i : Fin n => (η ω' (B i)).toReal)) := by
  classical
  let X : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω => WithLp.toLp 2 (fun i : Fin n => (ξ ω (B i)).toReal)
  let Y : Ω' → EuclideanSpace ℝ (Fin n) :=
    fun ω' => WithLp.toLp 2 (fun i : Fin n => (η ω' (B i)).toReal)
  have hmeasξ : ∀ i, Measurable fun ω : Ω => ξ ω (B i) :=
    fun i => (Measure.measurable_coe (hm (B i) (hB i))).comp hξ.measurable
  have hmeasη : ∀ i, Measurable fun ω' : Ω' => η ω' (B i) :=
    fun i => (Measure.measurable_coe (hm (B i) (hB i))).comp hη.measurable
  have hX : Measurable X := by
    have hcoord : Measurable fun ω : Ω => fun i : Fin n => (ξ ω (B i)).toReal :=
      measurable_pi_iff.2 fun i => ENNReal.measurable_toReal.comp (hmeasξ i)
    exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp hcoord
  have hY : Measurable Y := by
    have hcoord : Measurable fun ω' : Ω' => fun i : Fin n => (η ω' (B i)).toReal :=
      measurable_pi_iff.2 fun i => ENNReal.measurable_toReal.comp (hmeasη i)
    exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp hcoord
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := P.map X
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := P'.map Y
  have horthm : MeasurableSet (nonnegOrthant n) :=
    (Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant (d := n)).measurableSet
  have hXorth : ∀ ω, X ω ∈ nonnegOrthant n := by
    intro ω i
    simp [X]
  have hYorth : ∀ ω', Y ω' ∈ nonnegOrthant n := by
    intro ω' i
    simp [Y]
  have hμsupp : μ (nonnegOrthant n)ᶜ = 0 := by
    rw [Measure.map_apply hX horthm.compl]
    have hpre : X ⁻¹' (nonnegOrthant n)ᶜ = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact hXorth ω
    rw [hpre, measure_empty]
  have hνsupp : ν (nonnegOrthant n)ᶜ = 0 := by
    rw [Measure.map_apply hY horthm.compl]
    have hpre : Y ⁻¹' (nonnegOrthant n)ᶜ = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact hYorth ω
    rw [hpre, measure_empty]
  have hfinξ : ∀ᵐ ω ∂P, ∀ i, ξ ω (B i) ≠ ∞ := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω i
    exact ne_of_lt (@Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded S _ _ (ξ ω) hω (B i)
      (hb (B i) (hB i)))
  have hfinη : ∀ᵐ ω' ∂P', ∀ i, η ω' (B i) ≠ ∞ := by
    filter_upwards [hη.ae_isBoundedlyFinite] with ω' hω i
    exact ne_of_lt (@Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded S _ _ (η ω') hω (B i)
      (hb (B i) (hB i)))
  have hmapLap : ∀ u ∈ nonnegOrthant n,
      ∫ x, Real.exp (-⟪u, x⟫) ∂μ = ∫ y, Real.exp (-⟪u, y⟫) ∂ν := by
    intro u hu
    let c : Fin n → ℝ≥0 := fun i => Real.toNNReal (u i)
    let f : S → ℝ≥0 := fun s => ∑ i, (B i).indicator (fun _ => c i) s
    have hc_eq : ∀ i, (c i : ℝ≥0∞) = ENNReal.ofReal (u i) := by
      intro i
      have hcoe : ((c i : ℝ≥0) : ℝ) = u i := Real.coe_toNNReal (u i) (hu i)
      calc
        (c i : ℝ≥0∞) = ENNReal.ofReal ((c i : ℝ≥0) : ℝ) := by
          rw [ENNReal.ofReal_coe_nnreal]
        _ = ENNReal.ofReal (u i) := by rw [hcoe]
    have hf_simple : IsSimpleOver C f := isSimpleOver_indexed_indicator hB hBinj c
    have hLapf := hLap f hf_simple
    have hpointξ : ∀ᵐ ω ∂P,
        Real.exp (-⟪u, X ω⟫) = ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) := by
      filter_upwards [hfinξ] with ω hω
      have hinner : ⟪u, X ω⟫ = ∑ i, u i * (ξ ω (B i)).toReal := by
        dsimp only [X]
        exact Kallenberg.Internal.InfinitelyDivisible.inner_toLp_eq_sum _ u (fun i => (ξ ω (B i)).toReal)
      have hlin : ∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω =
          ∑ i, (c i : ℝ≥0∞) * ξ ω (B i) := by
        simpa only [f] using lintegral_indexed_indicator_eq_sum (μ := ξ ω)
          (fun i => hm (B i) (hB i)) c
      rw [hinner, hlin]
      have hsum_eq : ∑ i, (c i : ℝ≥0∞) * ξ ω (B i) =
          ∑ i, ENNReal.ofReal (u i) * ξ ω (B i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc_eq i]
      rw [hsum_eq]
      exact expNeg_finset_sum_ofReal_mul_eq u hu (fun i => ξ ω (B i)) hω
    have hpointη : ∀ᵐ ω' ∂P',
        Real.exp (-⟪u, Y ω'⟫) = ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') := by
      filter_upwards [hfinη] with ω' hω
      have hinner : ⟪u, Y ω'⟫ = ∑ i, u i * (η ω' (B i)).toReal := by
        dsimp only [Y]
        exact Kallenberg.Internal.InfinitelyDivisible.inner_toLp_eq_sum _ u (fun i => (η ω' (B i)).toReal)
      have hlin : ∫⁻ s, (f s : ℝ≥0∞) ∂η ω' =
          ∑ i, (c i : ℝ≥0∞) * η ω' (B i) := by
        simpa only [f] using lintegral_indexed_indicator_eq_sum (μ := η ω')
          (fun i => hm (B i) (hB i)) c
      rw [hinner, hlin]
      have hsum_eq : ∑ i, (c i : ℝ≥0∞) * η ω' (B i) =
          ∑ i, ENNReal.ofReal (u i) * η ω' (B i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc_eq i]
      rw [hsum_eq]
      exact expNeg_finset_sum_ofReal_mul_eq u hu (fun i => η ω' (B i)) hω
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-⟪u, x⟫) := by
      fun_prop
    have hcontμ : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-⟪u, x⟫)) μ :=
      hcont.measurable.aestronglyMeasurable
    have hcontν : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-⟪u, y⟫)) ν :=
      hcont.measurable.aestronglyMeasurable
    change ∫ x, Real.exp (-⟪u, x⟫) ∂(P.map X) =
      ∫ y, Real.exp (-⟪u, y⟫) ∂(P'.map Y)
    rw [integral_map hX.aemeasurable hcontμ, integral_map hY.aemeasurable hcontν]
    exact (integral_congr_ae hpointξ).trans (hLapf.trans (integral_congr_ae hpointη).symm)
  change μ = ν
  exact Kallenberg.Internal.InfinitelyDivisible.eq_of_laplaceTransform_eq_on_nonnegOrthant hμsupp hνsupp hmapLap

/-- Laplace equality on simple functions over `C` gives equality in law of the vectors of
masses on a distinct finite tuple of sets of `C`. -/
private lemma identDistrib_eval_tuple_injective_of_laplace_simple {Ω Ω' S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S] [Bornology S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {C : Set (Set S)} (hm : ∀ B ∈ C, MeasurableSet B) (hb : ∀ B ∈ C, Bornology.IsBounded B)
    (hLap : ∀ f : S → ℝ≥0, IsSimpleOver C f →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P')
    {n : ℕ} {B : Fin n → Set S} (hB : ∀ i, B i ∈ C) (hBinj : Function.Injective B) :
    IdentDistrib (fun ω (i : Fin n) => ξ ω (B i))
      (fun ω' (i : Fin n) => η ω' (B i)) P P' := by
  classical
  let X : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω => WithLp.toLp 2 (fun i : Fin n => (ξ ω (B i)).toReal)
  let Y : Ω' → EuclideanSpace ℝ (Fin n) :=
    fun ω' => WithLp.toLp 2 (fun i : Fin n => (η ω' (B i)).toReal)
  have hmeasξ : ∀ i, Measurable fun ω : Ω => ξ ω (B i) :=
    fun i => (Measure.measurable_coe (hm (B i) (hB i))).comp hξ.measurable
  have hmeasη : ∀ i, Measurable fun ω' : Ω' => η ω' (B i) :=
    fun i => (Measure.measurable_coe (hm (B i) (hB i))).comp hη.measurable
  have hX : Measurable X := by
    have hcoord : Measurable fun ω : Ω => fun i : Fin n => (ξ ω (B i)).toReal :=
      measurable_pi_iff.2 fun i => ENNReal.measurable_toReal.comp (hmeasξ i)
    exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp hcoord
  have hY : Measurable Y := by
    have hcoord : Measurable fun ω' : Ω' => fun i : Fin n => (η ω' (B i)).toReal :=
      measurable_pi_iff.2 fun i => ENNReal.measurable_toReal.comp (hmeasη i)
    exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp hcoord
  have hmap : P.map X = P'.map Y := by
    simpa only [X, Y] using
      map_toLp_toReal_eq_of_laplace_simple hξ hη hm hb hLap hB hBinj
  have hfinξ : ∀ᵐ ω ∂P, ∀ i, ξ ω (B i) ≠ ∞ := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω i
    exact ne_of_lt (@Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded S _ _ (ξ ω) hω (B i)
      (hb (B i) (hB i)))
  have hfinη : ∀ᵐ ω' ∂P', ∀ i, η ω' (B i) ≠ ∞ := by
    filter_upwards [hη.ae_isBoundedlyFinite] with ω' hω i
    exact ne_of_lt (@Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded S _ _ (η ω') hω (B i)
      (hb (B i) (hB i)))
  let Φ : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ≥0∞) :=
    fun x i => ENNReal.ofReal (x.ofLp i)
  have hΦ : Measurable Φ := by
    refine measurable_pi_iff.2 fun i => ?_
    have hcoord : Measurable fun x : EuclideanSpace ℝ (Fin n) => x.ofLp i :=
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable
    exact ENNReal.measurable_ofReal.comp hcoord
  have hΦX : (Φ ∘ X) =ᵐ[P] (fun ω (i : Fin n) => ξ ω (B i)) := by
    filter_upwards [hfinξ] with ω hω
    funext i
    simp only [Function.comp_apply, Φ]
    have hcoord : (X ω).ofLp i = (ξ ω (B i)).toReal := by
      simp [X]
    rw [hcoord, ENNReal.ofReal_toReal (hω i)]
  have hΦY : (Φ ∘ Y) =ᵐ[P'] (fun ω' (i : Fin n) => η ω' (B i)) := by
    filter_upwards [hfinη] with ω' hω
    funext i
    simp only [Function.comp_apply, Φ]
    have hcoord : (Y ω').ofLp i = (η ω' (B i)).toReal := by
      simp [Y]
    rw [hcoord, ENNReal.ofReal_toReal (hω i)]
  have hXid : IdentDistrib X Y P P' := ⟨hX.aemeasurable, hY.aemeasurable, hmap⟩
  have hcomp : IdentDistrib (Φ ∘ X) (Φ ∘ Y) P P' := hXid.comp hΦ
  have hUξm : Measurable fun ω (i : Fin n) => ξ ω (B i) :=
    measurable_pi_iff.2 hmeasξ
  have hUηm : Measurable fun ω' (i : Fin n) => η ω' (B i) :=
    measurable_pi_iff.2 hmeasη
  have hmapEq : P.map (fun ω (i : Fin n) => ξ ω (B i)) =
      P'.map (fun ω' (i : Fin n) => η ω' (B i)) := by
    calc
      P.map (fun ω (i : Fin n) => ξ ω (B i)) = P.map (Φ ∘ X) :=
        (Measure.map_congr hΦX).symm
      _ = P'.map (Φ ∘ Y) := hcomp.map_eq
      _ = P'.map (fun ω' (i : Fin n) => η ω' (B i)) := Measure.map_congr hΦY
  exact ⟨hUξm.aemeasurable, hUηm.aemeasurable, hmapEq⟩

/-- Laplace equality on simple functions over `C` gives equality in law of the vectors of
masses on any finite tuple of sets of `C`. -/
lemma identDistrib_eval_tuple_of_laplace_simple {Ω Ω' S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S] [Bornology S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    {C : Set (Set S)} (hm : ∀ B ∈ C, MeasurableSet B) (hb : ∀ B ∈ C, Bornology.IsBounded B)
    (hLap : ∀ f : S → ℝ≥0, IsSimpleOver C f →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P')
    {n : ℕ} {B : Fin n → Set S} (hB : ∀ i, B i ∈ C) :
    IdentDistrib (fun ω (i : Fin n) => ξ ω (B i))
      (fun ω' (i : Fin n) => η ω' (B i)) P P' := by
  classical
  let F : Finset (Set S) := Finset.univ.image B
  let B' : Fin F.card → Set S := fun j => (F.equivFin.symm j : Set S)
  have hB'mem : ∀ j, B' j ∈ C := by
    intro j
    have hj : B' j ∈ F := (F.equivFin.symm j).2
    change B' j ∈ Finset.univ.image B at hj
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
    obtain ⟨i, hi⟩ := hj
    rw [← hi]
    exact hB i
  have hB'inj : Function.Injective B' := by
    intro i j hij
    apply F.equivFin.symm.injective
    exact Subtype.ext hij
  have hident := identDistrib_eval_tuple_injective_of_laplace_simple hξ hη hm hb hLap
    hB'mem hB'inj
  let idx : Fin n → Fin F.card := fun i =>
    F.equivFin ⟨B i, Finset.mem_image_of_mem B (Finset.mem_univ i)⟩
  have hidx : ∀ i, B' (idx i) = B i := by
    intro i
    dsimp only [B', idx]
    simp
  let g : (Fin F.card → ℝ≥0∞) → (Fin n → ℝ≥0∞) := fun x i => x (idx i)
  have hg : Measurable g := by
    refine measurable_pi_iff.2 fun i => ?_
    exact measurable_pi_apply (idx i)
  have hcomp := hident.comp hg
  have hfun : (fun ω (i : Fin n) => ξ ω (B i)) = g ∘ (fun ω (j : Fin F.card) => ξ ω (B' j)) := by
    funext ω i
    simp only [Function.comp_apply, g, hidx]
  have hfun' : (fun ω' (i : Fin n) => η ω' (B i)) = g ∘ (fun ω' (j : Fin F.card) => η ω' (B' j)) := by
    funext ω' i
    simp only [Function.comp_apply, g, hidx]
  rw [hfun, hfun']
  exact hcomp

end Kallenberg.Internal.PointProcesses
