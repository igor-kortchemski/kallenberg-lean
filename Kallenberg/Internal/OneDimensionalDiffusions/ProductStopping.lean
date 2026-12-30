/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Kallenberg.Martingale.OptionalTimes

/-! # Auxiliary results: Optional sampling on a product filtration

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace ProductStopping

/-- A product of two bounded real functions is bounded by the product of their absolute bounds. -/
private lemma abs_mul_le_of_abs_le {A B : Type*} {X : ℝ≥0 → A → ℝ} {Y : ℝ≥0 → B → ℝ}
    {K : ℝ} (bx : ∀ t a, |X t a| ≤ K) (byy : ∀ t b, |Y t b| ≤ K) (t : ℝ≥0) (p : A × B) :
    |X t p.1 * Y t p.2| ≤ |K| * |K| := by
  rw [abs_mul]
  have hx : |X t p.1| ≤ |K| := (bx t p.1).trans (le_abs_self K)
  have hy : |Y t p.2| ≤ |K| := (byy t p.2).trans (le_abs_self K)
  exact mul_le_mul hx hy (abs_nonneg _) (abs_nonneg _)

/-- The product of two martingales, on the product of their probability spaces and filtrations,
is strongly adapted. -/
private lemma product_stronglyAdapted {A : Type*} {B : Type*} {m : MeasurableSpace A}
    {m' : MeasurableSpace B} {μ : Measure A} {ν : Measure B} {F : Filtration ℝ≥0 m}
    {G : Filtration ℝ≥0 m'} {X : ℝ≥0 → A → ℝ} {Y : ℝ≥0 → B → ℝ}
    (hx : Martingale X F μ) (hy : Martingale Y G ν) :
    StronglyAdapted (F.comap Prod.fst measurable_fst ⊔ G.comap Prod.snd measurable_snd)
      (fun (t : ℝ≥0) (p : A × B) => X t p.1 * Y t p.2) := by
  intro t
  let Ht : MeasurableSpace (A × B) := (F t).comap Prod.fst ⊔ (G t).comap Prod.snd
  have hXF : Measurable[F t] (X t) := (hx.stronglyAdapted t).measurable
  have hYG : Measurable[G t] (Y t) := (hy.stronglyAdapted t).measurable
  have hfst : Measurable[Ht, F t] (Prod.fst : A × B → A) := Measurable.of_comap_le le_sup_left
  have hsnd : Measurable[Ht, G t] (Prod.snd : A × B → B) := Measurable.of_comap_le le_sup_right
  have hm1 : Measurable[Ht] (fun p : A × B => X t p.1) := hXF.comp hfst
  have hm2 : Measurable[Ht] (fun p : A × B => Y t p.2) := hYG.comp hsnd
  exact (hm1.mul hm2).stronglyMeasurable

/-- On the product of two probability spaces, the product of two bounded martingales is a
martingale in the product filtration. -/
private lemma product_martingale {A : Type*} {B : Type*} {m : MeasurableSpace A}
    {m' : MeasurableSpace B} {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    {X : ℝ≥0 → A → ℝ} {Y : ℝ≥0 → B → ℝ} (hx : Martingale X F μ) (hy : Martingale Y G ν)
    {K : ℝ} (bx : ∀ t a, |X t a| ≤ K) (byy : ∀ t b, |Y t b| ≤ K) :
    Martingale (fun (t : ℝ≥0) (p : A × B) => X t p.1 * Y t p.2)
      (F.comap Prod.fst measurable_fst ⊔ G.comap Prod.snd measurable_snd) (μ.prod ν) := by
  let H : Filtration ℝ≥0 (m.prod m') :=
    F.comap Prod.fst measurable_fst ⊔ G.comap Prod.snd measurable_snd
  let P : Measure (A × B) := μ.prod ν
  let Z : ℝ≥0 → A × B → ℝ := fun t p => X t p.1 * Y t p.2
  let C0 : ℝ := |K| * |K|
  change Martingale Z H P
  have hstrong : StronglyAdapted H Z := product_stronglyAdapted hx hy
  refine ⟨hstrong, ?_⟩
  intro s t hst
  have hbound : ∀ r p, |Z r p| ≤ C0 := fun r p => abs_mul_le_of_abs_le bx byy r p
  have hlow : ∀ r p, -C0 ≤ Z r p := fun r p => (abs_le.mp (hbound r p)).1
  have hup : ∀ r p, Z r p ≤ C0 := fun r p => (abs_le.mp (hbound r p)).2
  have hnonneg : ∀ r p, 0 ≤ Z r p + C0 := fun r p => by linarith [hlow r p]
  have hZmeas (r : ℝ≥0) : AEStronglyMeasurable (Z r) P := by
    exact ((hstrong r).mono (H.le r)).aestronglyMeasurable
  have hZint (r : ℝ≥0) : Integrable (Z r) P := by
    refine Integrable.of_bound (hZmeas r) C0 (Eventually.of_forall fun p => ?_)
    simpa [Real.norm_eq_abs] using hbound r p
  have hZplusInt (r : ℝ≥0) : Integrable (fun p => Z r p + C0) P :=
    (hZint r).add (integrable_const C0)
  let Cgen : Set (Set (A × B)) :=
    Set.image2 (· ×ˢ ·) {U | MeasurableSet[F s] U} {V | MeasurableSet[G s] V}
  have hgen : H s = MeasurableSpace.generateFrom Cgen := by
    let C : Set (Set A) := {U | MeasurableSet[F s] U}
    let D : Set (Set B) := {V | MeasurableSet[G s] V}
    have h := @generateFrom_prod_eq A B C D
      (@isCountablySpanning_measurableSet A (F s))
      (@isCountablySpanning_measurableSet B (G s))
    rw [show MeasurableSpace.generateFrom C = F s from
          @MeasurableSpace.generateFrom_measurableSet A (F s),
        show MeasurableSpace.generateFrom D = G s from
          @MeasurableSpace.generateFrom_measurableSet B (G s)] at h
    change @Prod.instMeasurableSpace A B (F s) (G s) =
      MeasurableSpace.generateFrom (Set.image2 (· ×ˢ ·) C D)
    exact h
  have hpi : IsPiSystem Cgen := by
    simpa [Cgen] using @isPiSystem_prod A B (F s) (G s)
  let ηs : Measure (A × B) := P.withDensity (fun p => ENNReal.ofReal (Z s p + C0))
  let ηt : Measure (A × B) := P.withDensity (fun p => ENNReal.ofReal (Z t p + C0))
  have hηsFin : IsFiniteMeasure ηs :=
    isFiniteMeasure_withDensity_ofReal (hZplusInt s).2
  have hOfInt (r : ℝ≥0) {u : Set (A × B)} (hu : MeasurableSet u) :
      P.withDensity (fun p => ENNReal.ofReal (Z r p + C0)) u =
        ENNReal.ofReal (∫ p in u, (Z r p + C0) ∂P) := by
    rw [withDensity_apply _ hu]
    symm
    exact ofReal_integral_eq_lintegral_ofReal (hZplusInt r).integrableOn
      (Eventually.of_forall fun p => hnonneg r p)
  have hη_rect : ∀ U V, MeasurableSet[F s] U → MeasurableSet[G s] V →
      ηs (U ×ˢ V) = ηt (U ×ˢ V) := by
    intro U V hU hV
    have hUamb : MeasurableSet U := F.le s U hU
    have hVamb : MeasurableSet V := G.le s V hV
    have hRmeas : MeasurableSet (U ×ˢ V) := hUamb.prod hVamb
    have hint_rect : ∫ p in U ×ˢ V, Z s p ∂P = ∫ p in U ×ˢ V, Z t p ∂P := by
      have h1 : ∫ p in U ×ˢ V, X s p.1 * Y s p.2 ∂P =
          (∫ a in U, X s a ∂μ) * (∫ b in V, Y s b ∂ν) :=
        setIntegral_prod_mul (μ := μ) (ν := ν) (f := X s) (g := Y s) U V
      have h2 : ∫ p in U ×ˢ V, X t p.1 * Y t p.2 ∂P =
          (∫ a in U, X t a ∂μ) * (∫ b in V, Y t b ∂ν) :=
        setIntegral_prod_mul (μ := μ) (ν := ν) (f := X t) (g := Y t) U V
      have hxs : ∫ a in U, X s a ∂μ = ∫ a in U, X t a ∂μ := hx.setIntegral_eq hst hU
      have hys : ∫ b in V, Y s b ∂ν = ∫ b in V, Y t b ∂ν := hy.setIntegral_eq hst hV
      change ∫ p in U ×ˢ V, X s p.1 * Y s p.2 ∂P =
        ∫ p in U ×ˢ V, X t p.1 * Y t p.2 ∂P
      rw [h1, h2, hxs, hys]
    have hshift : ∫ p in U ×ˢ V, (Z s p + C0) ∂P =
        ∫ p in U ×ˢ V, (Z t p + C0) ∂P := by
      have hsplit_s : ∫ p in U ×ˢ V, (Z s p + C0) ∂P =
          ∫ p in U ×ˢ V, Z s p ∂P + P.real (U ×ˢ V) • C0 := by
        rw [integral_add (hZint s).integrableOn (integrable_const C0).integrableOn,
          setIntegral_const]
      have hsplit_t : ∫ p in U ×ˢ V, (Z t p + C0) ∂P =
          ∫ p in U ×ˢ V, Z t p ∂P + P.real (U ×ˢ V) • C0 := by
        rw [integral_add (hZint t).integrableOn (integrable_const C0).integrableOn,
          setIntegral_const]
      rw [hsplit_s, hsplit_t, hint_rect]
    dsimp only [ηs, ηt]
    rw [hOfInt s hRmeas, hOfInt t hRmeas, hshift]
  have hηC : ∀ R ∈ Cgen, ηs R = ηt R := by
    intro R hR
    rw [Set.mem_image2] at hR
    rcases hR with ⟨U, hU, V, hV, rfl⟩
    exact hη_rect U V hU hV
  have hη_univ : ηs Set.univ = ηt Set.univ := by
    simpa using hη_rect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  have hIntEq : ∀ u, MeasurableSet[H s] u →
      ∫ p in u, Z s p ∂P = ∫ p in u, Z t p ∂P := by
    intro u hu
    have hu_amb : MeasurableSet u := H.le s u hu
    have hηu : ηs u = ηt u := by
      exact @ext_on_measurableSpace_of_generate_finite (A × B) (m.prod m') ηs ηt hηsFin
        Cgen hηC (H s) (H.le s) hgen hpi hη_univ u hu
    dsimp only [ηs, ηt] at hηu
    rw [hOfInt s hu_amb, hOfInt t hu_amb] at hηu
    have hnonneg_s : 0 ≤ ∫ p in u, (Z s p + C0) ∂P :=
      setIntegral_nonneg hu_amb fun p _ => hnonneg s p
    have hnonneg_t : 0 ≤ ∫ p in u, (Z t p + C0) ∂P :=
      setIntegral_nonneg hu_amb fun p _ => hnonneg t p
    have hreal : ∫ p in u, (Z s p + C0) ∂P = ∫ p in u, (Z t p + C0) ∂P :=
      (ENNReal.ofReal_eq_ofReal_iff hnonneg_s hnonneg_t).1 hηu
    have hsplit_s : ∫ p in u, (Z s p + C0) ∂P =
        ∫ p in u, Z s p ∂P + P.real u • C0 := by
      rw [integral_add (hZint s).integrableOn (integrable_const C0).integrableOn,
        setIntegral_const]
    have hsplit_t : ∫ p in u, (Z t p + C0) ∂P =
        ∫ p in u, Z t p ∂P + P.real u • C0 := by
      rw [integral_add (hZint t).integrableOn (integrable_const C0).integrableOn,
        setIntegral_const]
    rw [hsplit_s, hsplit_t] at hreal
    exact add_right_cancel hreal
  have hcond : Z s =ᵐ[P] P[Z t | H s] :=
    ae_eq_condExp_of_forall_setIntegral_eq (H.le s) (hZint t)
      (fun u _ _ => (hZint s).integrableOn)
      (fun u hu _ => hIntEq u hu) (hstrong s).aestronglyMeasurable
  exact hcond.symm

/-- For a sequence of times decreasing to a finite time, capping the `n`-th term at `n` still
gives convergence to that finite time after applying `WithTop.untopD 0`. -/
private lemma tendsto_untopD_min_nat {σ : ℕ → WithTop ℝ≥0} {x : WithTop ℝ≥0}
    (hanti : Antitone σ) (hlim : Tendsto σ atTop (𝓝 x)) (hx : x < ⊤) :
    Tendsto (fun n => (min (σ n) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0) atTop
      (𝓝 (x.untopD 0)) := by
  cases x with
  | top => exact absurd hx (not_lt_of_ge le_top)
  | coe r =>
    have hxle : ∀ k, (↑r : WithTop ℝ≥0) ≤ σ k := by
      intro k
      refine le_of_tendsto hlim ?_
      exact Filter.eventually_atTop.2 ⟨k, fun n hn => hanti hn⟩
    have hev : ∀ᶠ n : ℕ in atTop, (↑r : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
      obtain ⟨N, hN⟩ := exists_nat_ge r
      refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
      exact WithTop.coe_le_coe.2 (hN.trans (by exact_mod_cast hn))
    have hmin : Tendsto (fun n => min (σ n) ((n : ℝ≥0) : WithTop ℝ≥0)) atTop
        (𝓝 (↑r : WithTop ℝ≥0)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · filter_upwards [hev] with n hn
        exact le_min (hxle n) hn
      · exact Eventually.of_forall fun n => min_le_left _ _
    have hxne : (↑r : WithTop ℝ≥0) ≠ ⊤ := WithTop.coe_ne_top
    have := (WithTop.tendsto_untopD 0 hxne).comp hmin
    simpa [Function.comp_def, WithTop.untopD_coe] using this

/-- Capping a countable-range family of times at a constant keeps countable range. -/
private lemma countable_range_min_const {Ω : Type*} {σ : Ω → WithTop ℝ≥0}
    (hσ : (Set.range σ).Countable) (n : ℝ≥0) :
    (Set.range (fun p => min (σ p) ((n : ℝ≥0) : WithTop ℝ≥0))).Countable := by
  refine (hσ.union (Set.countable_singleton ((n : ℝ≥0) : WithTop ℝ≥0))).mono ?_
  rintro y ⟨p, rfl⟩
  change min (σ p) ((n : ℝ≥0) : WithTop ℝ≥0) ∈
    Set.range σ ∪ {((n : ℝ≥0) : WithTop ℝ≥0)}
  by_cases h : σ p ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
  · left
    exact ⟨p, (min_eq_left h).symm⟩
  · right
    rw [min_eq_right (le_of_not_ge h)]
    exact Set.mem_singleton _

/-- At a finite stopping time, a stopped value is the process evaluated at `untopD 0`. -/
private lemma stoppedValue_apply_eq {Ω : Type*} (u : ℝ≥0 → Ω → ℝ)
    {τ : Ω → WithTop ℝ≥0} {p : Ω} (hτ : τ p ≠ ⊤) :
    stoppedValue u τ p = u ((τ p).untopD 0) p := by
  cases h : τ p with
  | top => exact absurd h hτ
  | coe r =>
      simp only [stoppedValue, h, WithTop.untopD_coe]

/-- Optional sampling for the product of two bounded continuous martingales at a finite weakly
optional time in the product filtration. -/
theorem sample {A : Type*} {B : Type*} {m : MeasurableSpace A} {m' : MeasurableSpace B}
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'} {X : ℝ≥0 → A → ℝ} {Y : ℝ≥0 → B → ℝ}
    (hx : Martingale X F μ) (hy : Martingale Y G ν)
    (cx : ∀ᵐ a ∂μ, Continuous (fun t ↦ X t a))
    (cy : ∀ᵐ b ∂ν, Continuous (fun t ↦ Y t b)) {K : ℝ}
    (bx : ∀ t a, |X t a| ≤ K) (byy : ∀ t b, |Y t b| ≤ K)
    {τ : A × B → WithTop ℝ≥0}
    (ht : IsWeaklyOptional (F.comap Prod.fst measurable_fst ⊔
      G.comap Prod.snd measurable_snd) τ)
    (hf : ∀ᵐ p ∂μ.prod ν, τ p < ⊤) :
    (∫ p, X ((τ p).untopD 0) p.1 * Y ((τ p).untopD 0) p.2 ∂μ.prod ν) =
      (∫ a, X 0 a ∂μ) * ∫ b, Y 0 b ∂ν := by
  let H : Filtration ℝ≥0 (m.prod m') :=
    F.comap Prod.fst measurable_fst ⊔ G.comap Prod.snd measurable_snd
  change IsWeaklyOptional H τ at ht
  let P : Measure (A × B) := μ.prod ν
  let Z : ℝ≥0 → A × B → ℝ := fun t p => X t p.1 * Y t p.2
  let C0 : ℝ := |K| * |K|
  have hZ : Martingale Z H P := product_martingale hx hy bx byy
  obtain ⟨σ, hσ, hσcount, hσlim⟩ := Kallenberg.exists_isStoppingTime_antitone ht
  let ρ : ℕ → A × B → WithTop ℝ≥0 :=
    fun n p => min (σ n p) ((n : ℝ≥0) : WithTop ℝ≥0)
  have hρ : ∀ n, IsStoppingTime H (ρ n) := by
    intro n
    exact (hσ n).min (isStoppingTime_const H (n : ℝ≥0))
  have hρ_le : ∀ n p, ρ n p ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := by
    intro n p
    exact min_le_right _ _
  have hρ_count : ∀ n, (Set.range (ρ n)).Countable := fun n =>
    countable_range_min_const (hσcount n) (n : ℝ≥0)
  have hOS : ∀ n, stoppedValue Z (ρ n) =ᵐ[P]
      P[Z (n : ℝ≥0) | (hρ n).measurableSpace] := fun n =>
    hZ.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hρ n) (hρ_le n) (hρ_count n)
  have hInt_n : ∀ n, ∫ p, stoppedValue Z (ρ n) p ∂P =
      (∫ a, X 0 a ∂μ) * ∫ b, Y 0 b ∂ν := by
    intro n
    calc
      ∫ p, stoppedValue Z (ρ n) p ∂P
          = ∫ p, P[Z (n : ℝ≥0) | (hρ n).measurableSpace] p ∂P :=
            integral_congr_ae (hOS n)
      _ = ∫ p, Z (n : ℝ≥0) p ∂P := integral_condExp (hρ n).measurableSpace_le
      _ = ∫ p, Z 0 p ∂P := by
            have h := hZ.setIntegral_eq (s := Set.univ) (i := 0) (j := (n : ℝ≥0))
              (by simp : (0 : ℝ≥0) ≤ (n : ℝ≥0)) MeasurableSet.univ
            simpa using h.symm
      _ = (∫ a, X 0 a ∂μ) * ∫ b, Y 0 b ∂ν := by
            have h := integral_prod_mul (μ := μ) (ν := ν)
              (fun a => X 0 a) (fun b => Y 0 b)
            simpa [Z, P] using h
  have hFmeas : ∀ n, AEStronglyMeasurable (fun p => stoppedValue Z (ρ n) p) P := by
    intro n
    have hCEstrong : StronglyMeasurable
        (P[Z (n : ℝ≥0) | (hρ n).measurableSpace]) :=
      stronglyMeasurable_condExp.mono (hρ n).measurableSpace_le
    have hCE : AEStronglyMeasurable
        (P[Z (n : ℝ≥0) | (hρ n).measurableSpace]) P :=
      hCEstrong.aestronglyMeasurable
    exact hCE.congr (hOS n).symm
  have hbound : Integrable (fun _ : A × B => C0) P := integrable_const C0
  have hFbound : ∀ n, ∀ᵐ p ∂P, ‖stoppedValue Z (ρ n) p‖ ≤ C0 := by
    intro n
    refine Eventually.of_forall fun p => ?_
    have hfinite : ρ n p ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (hρ_le n p)
    rw [stoppedValue_apply_eq Z hfinite]
    simpa [Z, C0, Real.norm_eq_abs] using
      abs_mul_le_of_abs_le bx byy ((ρ n p).untopD 0) p
  have hcxP : ∀ᵐ p ∂P, Continuous (fun t => X t p.1) :=
    (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae cx
  have hcyP : ∀ᵐ p ∂P, Continuous (fun t => Y t p.2) :=
    (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae cy
  have hlim : ∀ᵐ p ∂P,
      Tendsto (fun n => stoppedValue Z (ρ n) p) atTop (𝓝 (Z ((τ p).untopD 0) p)) := by
    filter_upwards [hf, hcxP, hcyP] with p hpfinc hcxp hcyp
    have hρlim : Tendsto (fun n => (ρ n p).untopD 0) atTop
        (𝓝 ((τ p).untopD 0)) :=
      tendsto_untopD_min_nat (hσlim p).1 (hσlim p).2 hpfinc
    have hXlim : Tendsto (fun n => X ((ρ n p).untopD 0) p.1) atTop
        (𝓝 (X ((τ p).untopD 0) p.1)) :=
      (hcxp.tendsto ((τ p).untopD 0)).comp hρlim
    have hYlim : Tendsto (fun n => Y ((ρ n p).untopD 0) p.2) atTop
        (𝓝 (Y ((τ p).untopD 0) p.2)) :=
      (hcyp.tendsto ((τ p).untopD 0)).comp hρlim
    have hZlim : Tendsto (fun n => Z ((ρ n p).untopD 0) p) atTop
        (𝓝 (Z ((τ p).untopD 0) p)) := by
      simpa [Z] using hXlim.mul hYlim
    refine hZlim.congr' ?_
    exact Eventually.of_forall fun n => by
      have hfinite : ρ n p ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (hρ_le n p)
      exact (stoppedValue_apply_eq Z hfinite).symm
  have hconv : Tendsto (fun n => ∫ p, stoppedValue Z (ρ n) p ∂P) atTop
      (𝓝 (∫ p, Z ((τ p).untopD 0) p ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ : A × B => C0)
      hFmeas hbound hFbound hlim
  let a : ℕ → ℝ := fun n => ∫ p, stoppedValue Z (ρ n) p ∂P
  have ha : a = fun _ => (∫ a, X 0 a ∂μ) * ∫ b, Y 0 b ∂ν := funext hInt_n
  have hconst : Tendsto a atTop (𝓝 ((∫ a, X 0 a ∂μ) * ∫ b, Y 0 b ∂ν)) := by
    rw [ha]
    exact tendsto_const_nhds
  have hconv' : Tendsto a atTop (𝓝 (∫ p, Z ((τ p).untopD 0) p ∂P)) := hconv
  have hlimEq := tendsto_nhds_unique hconst hconv'
  simpa [Z, P] using hlimEq.symm

end ProductStopping

end Kallenberg.Internal.OneDimensionalDiffusions
