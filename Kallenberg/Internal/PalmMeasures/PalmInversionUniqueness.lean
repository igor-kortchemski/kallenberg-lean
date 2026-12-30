/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.RefinedCampbellFormula
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Auxiliary results: The inversion formula and uniqueness

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmInversion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- [kallenberg2021], Theorem 31.3 (i): the inversion formula
`E{f(ζ); ξ ≠ 0} = E^ξ ∫ f(θ_x ζ) g(x) / ξ(g ∘ θ_x) dx`, for `ζ = (ξ, η)`, and for `g > 0` with
`ξ g < ∞` almost surely. -/
theorem setLIntegral_ne_zero_eq_lintegral_palmMeasure {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace T] {d : ℕ} [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T} [SFinite P]
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hg : Measurable g) (hg0 : ∀ x, 0 < g x)
    (hgξ : ∀ᵐ ω ∂P, ∫⁻ x, g x ∂(ξ ω) < ∞) :
    ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P =
      ∫⁻ z, ∫⁻ x, f (Measure.vaddPair x z) / (∫⁻ y, g (x + y) ∂z.1) * g x ∂volume
        ∂(palmMeasure ξ η P) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ge : E → ℝ≥0∞ := fun x => (g x : ℝ≥0∞)
  have hge : Measurable ge := hg.coe_nnreal_ennreal
  let h : (Measure E × T) × E → ℝ≥0∞ := fun p =>
    f p.1 / (∫⁻ y, ge y ∂p.1.1) * ge p.2
  have hh : Measurable h := by
    have hnum : Measurable fun p : (Measure E × T) × E => f p.1 := hf.comp measurable_fst
    have hden : Measurable fun p : (Measure E × T) × E => ∫⁻ y, ge y ∂p.1.1 :=
      (Measure.measurable_lintegral hge).comp measurable_fst.fst
    have hgx : Measurable fun p : (Measure E × T) × E => ge p.2 := hge.comp measurable_snd
    exact (hnum.div hden).mul hgx
  have hmain := lintegral_palmMeasure_vaddPair (d := d) hξ hη hst hh
  have hL : ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume ∂(palmMeasure ξ η P) =
      ∫⁻ z, ∫⁻ x, f (Measure.vaddPair x z) / (∫⁻ y, g (x + y) ∂z.1) * g x ∂volume
        ∂(palmMeasure ξ η P) := by
    apply lintegral_congr
    intro z
    apply lintegral_congr
    intro x
    have hvadd : (Measure.vaddPair x z).1 = z.1.map (fun y : E => x + y) := by
      simp only [Measure.vaddPair, vadd_eq_add]
      rfl
    have hden : (∫⁻ y, ge y ∂(Measure.vaddPair x z).1) = ∫⁻ y, g (x + y) ∂z.1 := by
      rw [hvadd]
      simpa only [ge] using (lintegral_map (μ := z.1) (f := ge) (g := fun y : E => x + y) hge
        (by fun_prop : Measurable fun y : E => x + y))
    simp only [h]
    rw [hden]
  have hR : ∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P =
      ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P := by
    have hs : MeasurableSet {ω : Ω | ξ ω ≠ 0} :=
      measurableSet_measure_ne_zero.preimage hξ.measurable
    have hpoint : ∀ᵐ ω ∂P, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) =
        ({ω | ξ ω ≠ 0}.indicator (fun ω => f (ξ ω, η ω))) ω := by
      filter_upwards [hgξ] with ω hω
      by_cases hzero : ξ ω = 0
      · simp [h, hzero]
      · let A : ℝ≥0∞ := ∫⁻ y, ge y ∂(ξ ω)
        have hA_ne_top : A ≠ ∞ := hω.ne
        have hA_ne_zero : A ≠ 0 := by
          intro hA0
          have hae0 : ge =ᵐ[ξ ω] 0 := (lintegral_eq_zero_iff hge).1 hA0
          have h1 : ∀ᵐ x ∂ξ ω, ge x = 0 := hae0
          have hnull : ξ ω {x : E | ¬ ge x = 0} = 0 := ae_iff.mp h1
          have hset : {x : E | ¬ ge x = 0} = Set.univ := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            exact (ENNReal.coe_pos.mpr (hg0 x)).ne'
          rw [hset] at hnull
          exact hzero (Measure.measure_univ_eq_zero.1 hnull)
        have hcalc : ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) = (f (ξ ω, η ω) / A) * A := by
          have hfun : (fun x => h ((ξ ω, η ω), x)) =
              fun x => (f (ξ ω, η ω) / A) * ge x := by
            funext x
            simp only [h]
            rfl
          rw [hfun, lintegral_const_mul _ hge]
        rw [hcalc, ENNReal.div_mul_cancel hA_ne_zero hA_ne_top]
        simp [hzero]
    calc
      ∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P
        = ∫⁻ ω, ({ω | ξ ω ≠ 0}.indicator (fun ω => f (ξ ω, η ω))) ω ∂P :=
          lintegral_congr_ae hpoint
      _ = ∫⁻ ω in {ω | ξ ω ≠ 0}, f (ξ ω, η ω) ∂P := lintegral_indicator hs _
  rw [← hR, ← hmain, hL]

private noncomputable def palmWeight (a : ℕ → ℕ) (n : ℕ) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) ^ (n + 1) / (1 + (a n : ℝ≥0∞))

private lemma palmWeight_pos (a : ℕ → ℕ) (n : ℕ) : 0 < palmWeight a n := by
  unfold palmWeight
  rw [ENNReal.div_pos_iff]
  constructor
  · exact pow_ne_zero _ (by norm_num)
  · simp

private lemma palmWeight_ne_top (a : ℕ → ℕ) (n : ℕ) : palmWeight a n ≠ ∞ := by
  unfold palmWeight
  exact ENNReal.div_ne_top (ENNReal.pow_ne_top (by simp)) (by simp)

private lemma palmWeight_le_one (a : ℕ → ℕ) (n : ℕ) : palmWeight a n ≤ 1 := by
  unfold palmWeight
  calc
    (2⁻¹ : ℝ≥0∞) ^ (n + 1) / (1 + (a n : ℝ≥0∞)) ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) / 1 := by
      exact ENNReal.div_le_div_left (by simp) _
    _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by simp
    _ ≤ 1 := by
      exact pow_le_one₀ (by positivity) (by norm_num)

private lemma palmWeight_mul_natCast_le (a : ℕ → ℕ) (n : ℕ) :
    palmWeight a n * (a n : ℝ≥0∞) ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
  unfold palmWeight
  have hden0 : (1 + (a n : ℝ≥0∞)) ≠ 0 := by simp
  have hdentop : (1 + (a n : ℝ≥0∞)) ≠ ∞ := by simp
  calc
    (2⁻¹ : ℝ≥0∞) ^ (n + 1) / (1 + (a n : ℝ≥0∞)) * (a n : ℝ≥0∞)
        ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) / (1 + (a n : ℝ≥0∞)) * (1 + (a n : ℝ≥0∞)) := by
          gcongr
          exact le_add_left le_rfl
    _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
          rw [ENNReal.div_mul_cancel hden0 hdentop]

private lemma lintegral_palmWeight_eq_tsum_annuli
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) (a : ℕ → ℕ) :
    ∫⁻ x, palmWeight a (Nat.floor ‖x‖ + 1) ∂μ =
      ∑' n, palmWeight a (n + 1) * μ {x : E | (n : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (n : ℝ) + 1} := by
  let B : ℕ → Set E := fun n => {x : E | (n : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (n : ℝ) + 1}
  have hBmeas : ∀ n, MeasurableSet (B n) := by
    intro n
    exact (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hBdisj : Pairwise (Function.onFun Disjoint B) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun x hxm hxn => ?_
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · have hxm' := hxm
      have hxn' := hxn
      simp only [B, Set.mem_ofPred_eq] at hxm' hxn'
      exact (not_lt_of_ge hxn'.1) (lt_of_lt_of_le hxm'.2 (by exact_mod_cast hlt))
    · have hxm' := hxm
      have hxn' := hxn
      simp only [B, Set.mem_ofPred_eq] at hxm' hxn'
      exact (not_lt_of_ge hxm'.1) (lt_of_lt_of_le hxn'.2 (by exact_mod_cast hlt))
  have hBcover : ⋃ n, B n = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨Nat.floor ‖x‖, ?_, ?_⟩
    · exact Nat.floor_le (norm_nonneg x)
    · exact Nat.lt_floor_add_one ‖x‖
  have hUn : ∫⁻ x in ⋃ n, B n, palmWeight a (Nat.floor ‖x‖ + 1) ∂μ =
      ∑' n, ∫⁻ x in B n, palmWeight a (Nat.floor ‖x‖ + 1) ∂μ :=
    lintegral_iUnion hBmeas hBdisj _
  have hUn' : ∫⁻ x, palmWeight a (Nat.floor ‖x‖ + 1) ∂μ =
      ∑' n, ∫⁻ x in B n, palmWeight a (Nat.floor ‖x‖ + 1) ∂μ := by
    simpa only [hBcover, Measure.restrict_univ] using hUn
  have hterm : ∀ n, ∫⁻ x in B n, palmWeight a (Nat.floor ‖x‖ + 1) ∂μ =
      palmWeight a (n + 1) * μ (B n) := by
    intro n
    have hcongr : ∫⁻ x in B n, palmWeight a (Nat.floor ‖x‖ + 1) ∂μ =
        ∫⁻ x in B n, palmWeight a (n + 1) ∂μ := by
      apply setLIntegral_congr_fun (hBmeas n)
      intro x hx
      have hx' : (n : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (n : ℝ) + 1 := hx
      have hfloor : Nat.floor ‖x‖ = n := (Nat.floor_eq_iff (norm_nonneg x)).2 hx'
      simp only [hfloor]
    rw [hcongr, setLIntegral_const]
  simpa only [hterm] using hUn'

private lemma lintegral_palmWeight_lt_top
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} (hμ : μ.IsBoundedlyFinite) {a : ℕ → ℕ} {N : ℕ}
    (hK : ∀ n, N ≤ n → μ (Metric.ball (0 : E) (n : ℝ)) ≤ (a n : ℝ≥0∞)) :
    ∫⁻ x, palmWeight a (Nat.floor ‖x‖ + 1) ∂μ < ∞ := by
  let B : ℕ → Set E := fun n => {x : E | (n : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (n : ℝ) + 1}
  let K : ℕ → Set E := fun n => Metric.ball (0 : E) (n : ℝ)
  let f : ℕ → ℝ≥0∞ := fun n => palmWeight a (n + 1) * μ (B n)
  have hlin : ∫⁻ x, palmWeight a (Nat.floor ‖x‖ + 1) ∂μ = ∑' n, f n :=
    lintegral_palmWeight_eq_tsum_annuli μ a
  rw [hlin]
  let C : ℝ≥0∞ := μ (K N)
  have hC_lt : C < ∞ := hμ.measure_lt_top_of_isBounded (Metric.isBounded_ball)
  have hterm_bound : ∀ n, f n ≤ if n < N then C else (2⁻¹ : ℝ≥0∞) ^ (n + 2) := by
    intro n
    by_cases hn : n < N
    · rw [ite_eq_left hn]
      have hBN : B n ⊆ K N := by
        intro x hx
        have hx' : (n : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (n : ℝ) + 1 := hx
        have hle : (n : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hn
        have hnorm : ‖x‖ < (N : ℝ) := lt_of_lt_of_le hx'.2 hle
        simpa [K, mem_ball_zero_iff] using hnorm
      have hμB : μ (B n) ≤ C := measure_mono hBN
      calc
        f n = palmWeight a (n + 1) * μ (B n) := rfl
        _ ≤ 1 * C := by gcongr; exact palmWeight_le_one a (n + 1)
        _ = C := one_mul C
    · rw [ite_eq_right hn]
      have hNle : N ≤ n := Nat.le_of_not_gt hn
      have hBN : B n ⊆ K (n + 1) := by
        intro x hx
        have hx' : (n : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (n : ℝ) + 1 := hx
        have hnorm : ‖x‖ < ((n + 1 : ℕ) : ℝ) := by simpa using hx'.2
        simpa [K, mem_ball_zero_iff] using hnorm
      have hμB : μ (B n) ≤ (a (n + 1) : ℝ≥0∞) :=
        (measure_mono hBN).trans (hK (n + 1) (Nat.le_succ_of_le hNle))
      calc
        f n = palmWeight a (n + 1) * μ (B n) := rfl
        _ ≤ palmWeight a (n + 1) * (a (n + 1) : ℝ≥0∞) := by gcongr
        _ ≤ (2⁻¹ : ℝ≥0∞) ^ ((n + 1) + 1) := palmWeight_mul_natCast_le a (n + 1)
        _ = (2⁻¹ : ℝ≥0∞) ^ (n + 2) := rfl
  have hsplit := ENNReal.sum_add_tsum_compl (Finset.range N) f
  rw [← hsplit]
  rw [ENNReal.add_lt_top]
  constructor
  · refine ENNReal.sum_lt_top.2 fun n hn => ?_
    have hltN : n < N := Finset.mem_range.1 hn
    have hle : f n ≤ C := by
      simpa [hltN] using hterm_bound n
    exact hle.trans_lt hC_lt
  · have htail : ∑' n : ↥((Finset.range N : Set ℕ)ᶜ), f n ≤
        ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) := by
      calc
        ∑' n : ↥((Finset.range N : Set ℕ)ᶜ), f n ≤
            ∑' n : ↥((Finset.range N : Set ℕ)ᶜ), (2⁻¹ : ℝ≥0∞) ^ ((n : ℕ) + 2) := by
          apply ENNReal.tsum_le_tsum
          intro n
          have hn : ¬ (n : ℕ) < N := by
            simpa using n.2
          have hle : f n ≤ (2⁻¹ : ℝ≥0∞) ^ ((n : ℕ) + 2) := by
            simpa [hn] using hterm_bound (n : ℕ)
          exact hle
        _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2) :=
          ENNReal.tsum_comp_le_tsum_of_injective
            (f := Subtype.val) (g := fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ (n + 2))
            Subtype.val_injective
    have hgeom_lt : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 2)) < ∞ := by
      have hpow : (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ (n + 2)) =
          fun n => (2⁻¹ : ℝ≥0∞) ^ 2 * (2⁻¹) ^ n := by
        funext n
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      rw [sq, mul_assoc, ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num), mul_one]
      exact ENNReal.inv_lt_top.2 (by norm_num)
    exact htail.trans_lt hgeom_lt

private lemma exists_nat_measure_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {F : Ω → ℝ≥0∞} (hF : Measurable F) (hFfin : ∀ᵐ ω ∂Q, F ω ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ a : ℕ, Q {ω | (a : ℝ≥0∞) < F ω} ≤ ε := by
  let s : ℕ → Set Ω := fun k => {ω | (k : ℝ≥0∞) < F ω}
  have hs_meas : ∀ k, NullMeasurableSet (s k) Q := fun k =>
    (measurableSet_lt measurable_const hF).nullMeasurableSet
  have hs_anti : Antitone s := by
    intro i j hij ω hω
    change (i : ℝ≥0∞) < F ω
    have hω' : (j : ℝ≥0∞) < F ω := hω
    exact lt_of_le_of_lt (by exact_mod_cast hij) hω' 
  have hs_fin : ∃ i, Q (s i) ≠ ∞ := by
    refine ⟨0, ?_⟩
    exact ne_top_of_le_ne_top (measure_ne_top Q Set.univ) (measure_mono (Set.subset_univ _))
  have hlim := tendsto_measure_iInter_atTop (μ := Q) hs_meas hs_anti hs_fin
  have hInter : Q (⋂ k, s k) = 0 := by
    have hset : (⋂ k, s k) = {ω | F ω = ∞} := by
      ext ω
      simp only [Set.mem_iInter, s, Set.mem_ofPred_eq]
      constructor
      · intro h
        by_contra hne
        obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hne
        exact (not_lt_of_ge (le_of_lt hk)) (h k)
      · intro h k
        rw [h]
        exact ENNReal.coe_lt_top
    rw [hset]
    simpa only [not_ne_iff] using (ae_iff.mp hFfin)
  rw [hInter] at hlim
  have hev : ∀ᶠ k in atTop, Q (s k) < ε :=
    (tendsto_order.1 hlim).2 ε hε
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 hev
  exact ⟨a, (ha a le_rfl).le⟩

private lemma ae_eventually_le_of_measure_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {F : ℕ → Ω → ℝ≥0∞} {a : ℕ → ℕ}
    (hb : ∀ n, Q {ω | (a n : ℝ≥0∞) < F n ω} ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1)) :
    ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, F n ω ≤ (a n : ℝ≥0∞) := by
  let s : ℕ → Set Ω := fun n => {ω | (a n : ℝ≥0∞) < F n ω}
  have hsum : (∑' n, Q (s n)) ≠ ∞ := by
    have hle : (∑' n, Q (s n)) ≤ ∑' n, (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
      ENNReal.tsum_le_tsum hb
    have hgeom : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = 1 := by
      rw [ENNReal.tsum_geometric_add_one]
      simp only [ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
    exact ne_top_of_le_ne_top (by rw [hgeom]; simp) hle
  have hbc : Q {ω | ∃ᶠ n in atTop, (a n : ℝ≥0∞) < F n ω} = 0 :=
    measure_setOfPred_frequently_eq_zero hsum
  rw [ae_iff]
  simpa only [Filter.not_eventually, not_le] using hbc

private lemma exists_palmWeight_ae_lintegral_lt_top
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {ξ : Ω → Measure E} (hξ : IsRandomMeasure ξ P) :
    ∃ g : E → ℝ≥0, Measurable g ∧ (∀ x, 0 < g x) ∧
      ∀ᵐ ω ∂P, ∫⁻ x, (g x : ℝ≥0∞) ∂(ξ ω) < ∞ := by
  let Q := P.toFinite
  let K : ℕ → Set E := fun n => Metric.ball (0 : E) (n : ℝ)
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω => ξ ω (K n)
  have hbfQ : ∀ᵐ ω ∂Q, (ξ ω).IsBoundedlyFinite := by
    change ∀ᵐ ω ∂P.toFinite, (ξ ω).IsBoundedlyFinite
    simpa only [MeasureTheory.ae_toFinite] using hξ.ae_isBoundedlyFinite
  have hFmeas : ∀ n, Measurable (F n) := by
    intro n
    exact (Measure.measurable_coe (measurableSet_ball)).comp hξ.measurable
  have hFfin : ∀ n, ∀ᵐ ω ∂Q, F n ω ≠ ∞ := by
    intro n
    filter_upwards [hbfQ] with ω hω
    have hlt : ξ ω (K n) < ∞ := by
      simpa [K] using hω.measure_lt_top_of_isBounded (Metric.isBounded_ball (x := (0 : E)) (r := (n : ℝ)))
    simpa [F] using hlt.ne
  have hex : ∀ n, ∃ a : ℕ, Q {ω | (a : ℝ≥0∞) < F n ω} ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
    intro n
    refine exists_nat_measure_gt_le (hFmeas n) (hFfin n) ?_
    exact ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 2⁻¹) _
  choose a ha using hex
  have hbc : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, F n ω ≤ (a n : ℝ≥0∞) :=
    ae_eventually_le_of_measure_gt_le ha
  have hintQ : ∀ᵐ ω ∂Q, ∫⁻ x, palmWeight a (Nat.floor ‖x‖ + 1) ∂(ξ ω) < ∞ := by
    filter_upwards [hbc, hbfQ] with ω hω hbf
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hω
    refine lintegral_palmWeight_lt_top hbf (a := a) (N := N) fun n hn => ?_
    simpa [F, K] using hN n hn
  have hintP : ∀ᵐ ω ∂P, ∫⁻ x, palmWeight a (Nat.floor ‖x‖ + 1) ∂(ξ ω) < ∞ := by
    simpa [Q] using hintQ
  let ge : E → ℝ≥0∞ := fun x => palmWeight a (Nat.floor ‖x‖ + 1)
  have hge : Measurable ge := by
    have hfloor : Measurable fun x : E => Nat.floor ‖x‖ + 1 :=
      (Nat.measurable_floor.comp measurable_norm).add_const 1
    exact (Measurable.of_discrete : Measurable (palmWeight a)).comp hfloor
  let g : E → ℝ≥0 := fun x => (ge x).toNNReal
  have hgm : Measurable g := hge.ennreal_toNNReal
  have hg0 : ∀ x, 0 < g x := by
    intro x
    exact ENNReal.toNNReal_pos (palmWeight_pos a _).ne' (palmWeight_ne_top a _)
  have hgint : ∀ᵐ ω ∂P, ∫⁻ x, (g x : ℝ≥0∞) ∂(ξ ω) < ∞ := by
    filter_upwards [hintP] with ω hω
    have heq : ∫⁻ x, (g x : ℝ≥0∞) ∂(ξ ω) =
        ∫⁻ x, palmWeight a (Nat.floor ‖x‖ + 1) ∂(ξ ω) := by
      apply lintegral_congr
      intro x
      exact ENNReal.coe_toNNReal (palmWeight_ne_top a _)
    rw [heq]
    exact hω
  exact ⟨g, hgm, hg0, hgint⟩

private lemma lintegral_restrict_map_eq_setLIntegral
    {Ω E T : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace T]
    {P : Measure Ω} {ξ : Ω → Measure E} {η : Ω → T}
    (hξm : Measurable ξ) (hη : Measurable η)
    {F : Measure E × T → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂((P.map fun ω ↦ (ξ ω, η ω)).restrict {z | z.1 ≠ 0}) =
      ∫⁻ ω in {ω | ξ ω ≠ 0}, F (ξ ω, η ω) ∂P := by
  have hS : MeasurableSet {z : Measure E × T | z.1 ≠ 0} :=
    measurableSet_measure_ne_zero.preimage measurable_fst
  have hs : MeasurableSet {ω : Ω | ξ ω ≠ 0} :=
    measurableSet_measure_ne_zero.preimage hξm
  have hζ : Measurable fun ω : Ω => (ξ ω, η ω) := hξm.prodMk hη
  calc
    ∫⁻ z, F z ∂((P.map fun ω ↦ (ξ ω, η ω)).restrict {z | z.1 ≠ 0})
      = ∫⁻ z, {z : Measure E × T | z.1 ≠ 0}.indicator F z
          ∂(P.map fun ω ↦ (ξ ω, η ω)) := by
          change ∫⁻ z in {z : Measure E × T | z.1 ≠ 0}, F z
              ∂(P.map fun ω ↦ (ξ ω, η ω)) = _
          rw [← lintegral_indicator hS F]
    _ = ∫⁻ ω, {z : Measure E × T | z.1 ≠ 0}.indicator F ((ξ ω, η ω)) ∂P := by
          rw [lintegral_map (hF.indicator hS) hζ]
    _ = ∫⁻ ω, ({ω | ξ ω ≠ 0}.indicator (fun ω => F (ξ ω, η ω))) ω ∂P := by
          apply lintegral_congr
          intro ω
          by_cases h : ξ ω ≠ 0 <;> simp [Set.indicator, h]
    _ = ∫⁻ ω in {ω | ξ ω ≠ 0}, F (ξ ω, η ω) ∂P := lintegral_indicator hs _

/-- For two random measures under s-finite base measures, there is a measurable strictly positive
function whose integral against each random measure is almost surely finite. -/
theorem exists_measurable_pos_ae_lintegral_lt_top_pair
    {E Ω Ω' : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [SFinite P] [SFinite P']
    {ξ : Ω → Measure E} {ξ' : Ω' → Measure E}
    (hξ : IsRandomMeasure ξ P) (hξ' : IsRandomMeasure ξ' P') :
    ∃ g : E → ℝ≥0, Measurable g ∧ (∀ x, 0 < g x) ∧
      (∀ᵐ ω ∂P, ∫⁻ x, (g x : ℝ≥0∞) ∂(ξ ω) < ∞) ∧
      (∀ᵐ ω ∂P', ∫⁻ x, (g x : ℝ≥0∞) ∂(ξ' ω) < ∞) := by
  obtain ⟨g₁, hg₁m, hg₁0, hg₁int⟩ := exists_palmWeight_ae_lintegral_lt_top hξ
  obtain ⟨g₂, hg₂m, hg₂0, hg₂int⟩ := exists_palmWeight_ae_lintegral_lt_top hξ'
  refine ⟨fun x => min (g₁ x) (g₂ x), hg₁m.min hg₂m, fun x => lt_min (hg₁0 x) (hg₂0 x), ?_, ?_⟩
  · filter_upwards [hg₁int] with ω hω
    have hle : ∫⁻ x, ((min (g₁ x) (g₂ x) : ℝ≥0) : ℝ≥0∞) ∂(ξ ω) ≤
        ∫⁻ x, (g₁ x : ℝ≥0∞) ∂(ξ ω) := by
      apply lintegral_mono
      intro x
      exact ENNReal.coe_le_coe.mpr (min_le_left _ _)
    exact lt_of_le_of_lt hle hω
  · filter_upwards [hg₂int] with ω hω
    have hle : ∫⁻ x, ((min (g₁ x) (g₂ x) : ℝ≥0) : ℝ≥0∞) ∂(ξ' ω) ≤
        ∫⁻ x, (g₂ x : ℝ≥0∞) ∂(ξ' ω) := by
      apply lintegral_mono
      intro x
      exact ENNReal.coe_le_coe.mpr (min_le_right _ _)
    exact lt_of_le_of_lt hle hω

section Inversion

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T]

section Euclidean

variable {d : ℕ} [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- [kallenberg2021], Theorem 31.3, first assertion: for stationary pairs on `ℝ^d`, the joint Palm
measure at `0` determines the law of `(ξ, η)` on `{ξ ≠ 0}`. The two pairs can be defined on
different spaces. -/
theorem restrict_map_eq_of_palmMeasure_eq [SFinite P] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [SFinite P']
    {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))} {η' : Ω' → T} (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) (hξ' : IsRandomMeasure ξ' P') (hη' : Measurable η')
    (hst' : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ' η' P') (h : palmMeasure ξ η P = palmMeasure ξ' η' P') :
    (P.map fun ω ↦ (ξ ω, η ω)).restrict {z | z.1 ≠ 0} = (P'.map fun ω ↦ (ξ' ω, η' ω)).restrict {z | z.1 ≠ 0} := by
  obtain ⟨g, hgm, hg0, hgξ, hgξ'⟩ :=
    exists_measurable_pos_ae_lintegral_lt_top_pair hξ hξ'
  apply (Measure.ext_iff_lintegral _).2
  intro F hF
  rw [lintegral_restrict_map_eq_setLIntegral hξ.measurable hη hF,
    lintegral_restrict_map_eq_setLIntegral hξ'.measurable hη' hF]
  have h1 := setLIntegral_ne_zero_eq_lintegral_palmMeasure (d := d) hξ hη hst hF hgm hg0 hgξ
  have h2 := setLIntegral_ne_zero_eq_lintegral_palmMeasure (d := d) hξ' hη' hst' hF hgm hg0 hgξ'
  rw [h1, h2, h]

end Euclidean

end Inversion
