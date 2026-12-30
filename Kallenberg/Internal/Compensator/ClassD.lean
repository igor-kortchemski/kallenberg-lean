/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.ContinuousTime

/-! # Auxiliary results ([kallenberg2021], 10.6)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.DoobMeyer`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Compensator

/-! ### Right-continuity and progressive measurability -/

/-- Stopping a right-continuous process preserves right-continuity of every path. -/
private lemma isRightContinuous_stoppedProcess {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) (τ : Ω → WithTop ℝ≥0) :
    ∀ ω, IsRightContinuous fun t ↦ stoppedProcess X τ t ω := by
  intro ω a
  rcases hτ : τ ω with _ | c
  · have hfun : (fun t : ℝ≥0 ↦ stoppedProcess X τ t ω) = fun t ↦ X t ω := by
      funext t
      simp only [stoppedProcess, hτ]
      rfl
    rw [hfun]
    exact hrc ω a
  · by_cases hac : a < c
    · have ha_eq : stoppedProcess X τ a ω = X a ω := by
        have h : (a : WithTop ℝ≥0) ≤ τ ω := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 hac.le
        rw [stoppedProcess_eq_of_le h]
      have hfun : (fun t : ℝ≥0 ↦ X t ω) =ᶠ[𝓝[>] a]
          fun t ↦ stoppedProcess X τ t ω := by
        filter_upwards [Ioo_mem_nhdsGT hac] with t ht
        have h : (t : WithTop ℝ≥0) ≤ τ ω := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 ht.2.le
        exact (stoppedProcess_eq_of_le h).symm
      change Tendsto (fun t : ℝ≥0 ↦ stoppedProcess X τ t ω) (𝓝[>] a)
        (𝓝 (stoppedProcess X τ a ω))
      rw [ha_eq]
      exact (hrc ω a).congr' hfun
    · have hca : c ≤ a := le_of_not_gt hac
      have ha_eq : stoppedProcess X τ a ω = X c ω := by
        have h : τ ω ≤ (a : WithTop ℝ≥0) := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 hca
        simp only [stoppedProcess_eq_of_ge h, hτ]
        rfl
      have hfun : (fun _ : ℝ≥0 ↦ X c ω) =ᶠ[𝓝[>] a]
          fun t ↦ stoppedProcess X τ t ω := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have h : τ ω ≤ (t : WithTop ℝ≥0) := by
          simp only [hτ]
          exact WithTop.coe_le_coe.2 (hca.trans ht.le)
        simp only [stoppedProcess_eq_of_ge h, hτ]
        rfl
      change Tendsto (fun t : ℝ≥0 ↦ stoppedProcess X τ t ω) (𝓝[>] a)
        (𝓝 (stoppedProcess X τ a ω))
      rw [ha_eq]
      exact tendsto_const_nhds.congr' hfun

/-- A right-continuous process measurable at each time is jointly measurable up to each fixed
time, with respect to the σ-field at that time. -/
private lemma measurable_uncurry_of_isRightContinuous {Ω : Type*} {m : MeasurableSpace Ω}
    {f : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hm : ∀ s ≤ t, Measurable (f s))
    (hrc : ∀ ω, IsRightContinuous fun s ↦ f s ω) :
    Measurable fun p : Set.Iic t × Ω ↦ f p.1 p.2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ≥0,
      ∀ k n, c k n = min t (((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨a, ham, ha⟩ : ∃ a : ℕ → ℝ≥0 → ℕ, (∀ k, Measurable (a k)) ∧
      ∀ k s, a k s = ⌊((k : ℝ≥0) + 1) * s⌋₊ :=
    ⟨fun k s ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊,
      fun k ↦ Nat.measurable_floor.comp (measurable_id.const_mul _), fun _ _ ↦ rfl⟩
  have h1 (k : ℕ) : Measurable fun p : Set.Iic t × Ω ↦ f (c k (a k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω ↦ f (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun n ↦
        hm (c k n) ((hc k n).trans_le (min_le_left _ _))
    have h' : Measurable fun p : Set.Iic t × Ω ↦ (a k p.1, p.2) :=
      ((ham k).comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
    exact h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨⟨s, hs⟩, ω⟩ := p
  have hs' : s ≤ t := hs
  change Tendsto (fun k ↦ f (c k (a k s)) ω) atTop (𝓝 (f s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    rw [hc, ha]
    refine le_min hs' ((le_div_iff₀ (by positivity)).2 ?_)
    rw [mul_comm]
    exact (Nat.lt_floor_add_one _).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    rw [hc, ha]
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity), add_mul s, one_div_mul_cancel hk, mul_comm s]
    exact add_le_add (Nat.floor_le zero_le) le_rfl
  have h4 : Tendsto (fun k ↦ c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s ↦ f s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, .of_forall h2⟩)

/-- An adapted right-continuous process is progressive. -/
private lemma isProgressive_of_adapted_isRightContinuous {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    IsProgressive 𝓕 X := by
  intro t
  exact measurable_uncurry_of_isRightContinuous
    (fun s hs ↦ (hX s).mono (𝓕.mono hs) le_rfl) hrc

/-- Stopping an adapted right-continuous process at an optional time preserves progressive
measurability. -/
private lemma isProgressive_stoppedProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    IsProgressive 𝓕 (stoppedProcess X τ) :=
  ((isProgressive_of_adapted_isRightContinuous hX hrc).isStronglyProgressive.stoppedProcess
    hτ).isProgressive

/-- A progressive real-valued process is jointly measurable in time and probability. -/
private lemma measurable_uncurry_of_isProgressive {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} (hZ : IsProgressive 𝓕 Z) :
    Measurable (Function.uncurry Z) := by
  let t : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ Set.Iic (n : ℝ≥0) ×ˢ Set.univ
  have htm (n : ℕ) : MeasurableSet (t n) :=
    (measurableSet_Iic (α := ℝ≥0) (a := (n : ℝ≥0))).prod MeasurableSet.univ
  have hcov : (Set.univ : Set (ℝ≥0 × Ω)) ⊆ ⋃ n, t n := by
    intro p _
    obtain ⟨n, hn⟩ := exists_nat_ge p.1
    exact Set.mem_iUnion.2 ⟨n, ⟨hn, trivial⟩⟩
  let f : ∀ n, t n → ℝ := fun n q ↦ Z q.1.1 q.1.2
  have hfm (n : ℕ) : Measurable (f n) := by
    let e : t n → Set.Iic (n : ℝ≥0) × Ω := fun q ↦
      (⟨q.1.1, q.2.1⟩, q.1.2)
    have he : Measurable e := by
      refine Measurable.prodMk ?_ ?_
      · exact Measurable.subtype_mk (p := fun s : ℝ≥0 ↦ s ≤ (n : ℝ≥0))
          (f := fun q : t n ↦ q.1.1) (measurable_fst.comp measurable_subtype_coe)
          (h := fun q : t n ↦ q.2.1)
      · exact measurable_snd.comp measurable_subtype_coe
    have hprod_le :
        (inferInstance : MeasurableSpace (Set.Iic (n : ℝ≥0))).prod (𝓕 n) ≤
          (inferInstance : MeasurableSpace (Set.Iic (n : ℝ≥0) × Ω)) := by
      change (inferInstance : MeasurableSpace (Set.Iic (n : ℝ≥0))).prod (𝓕 n) ≤
        (inferInstance : MeasurableSpace (Set.Iic (n : ℝ≥0))).prod m
      rw [MeasurableSpace.prod, MeasurableSpace.prod]
      exact sup_le_sup_left (MeasurableSpace.comap_mono (𝓕.le n)) _
    have he' : @Measurable (t n) (Set.Iic (n : ℝ≥0) × Ω) _
        ((inferInstance : MeasurableSpace (Set.Iic (n : ℝ≥0))).prod (𝓕 n)) e :=
      he.mono le_rfl hprod_le
    have hcomp : Measurable
        ((fun p : Set.Iic (n : ℝ≥0) × Ω ↦ Z (p.1 : ℝ≥0) p.2) ∘ e) :=
      (hZ n).comp he'
    have hfun : ((fun p : Set.Iic (n : ℝ≥0) × Ω ↦ Z (p.1 : ℝ≥0) p.2) ∘ e) =
        fun q : t n ↦ Z q.1.1 q.1.2 := by
      funext q
      rfl
    rw [hfun] at hcomp
    simpa [f] using hcomp
  have htf : ∀ (i j : ℕ) (x : ℝ≥0 × Ω) (hxi : x ∈ t i) (hxj : x ∈ t j),
      f i ⟨x, hxi⟩ = f j ⟨x, hxj⟩ := fun _ _ _ _ _ ↦ rfl
  have hlift : Measurable (Set.iUnionLift t f htf Set.univ hcov) :=
    measurable_iUnionLift htf hcov htm hfm
  have hmem : Measurable fun p : ℝ≥0 × Ω ↦
      (⟨p, trivial⟩ : (Set.univ : Set (ℝ≥0 × Ω))) :=
    measurable_id.subtype_mk
  have hEq : Function.uncurry Z = fun p : ℝ≥0 × Ω ↦
      Set.iUnionLift t f htf Set.univ hcov ⟨p, trivial⟩ := by
    funext p
    obtain ⟨n, hn⟩ : ∃ n, p ∈ t n := by
      obtain ⟨n, hn⟩ := exists_nat_ge p.1
      exact ⟨n, ⟨hn, trivial⟩⟩
    rw [Set.iUnionLift_of_mem (S := t) (f := f) (hf := htf) (T := Set.univ) (hT := hcov)
      (x := ⟨p, trivial⟩) (i := n) hn]
    rfl
  rw [hEq]
  exact hlift.comp hmem

/-- A finite optional time is measurable as a nonnegative real random variable. -/
private lemma measurable_of_isStoppingTime_finite {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {θ : Ω → ℝ≥0}
    (hθ : IsStoppingTime 𝓕 fun ω ↦ (θ ω : WithTop ℝ≥0)) : Measurable θ := by
  refine measurable_of_Iic (f := θ) fun r : ℝ≥0 ↦ ?_
  have h : MeasurableSet[𝓕 r] {ω | θ ω ≤ r} := by
    have hset : {ω | θ ω ≤ r} =
        {ω | (θ ω : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} := by
      ext ω
      exact (WithTop.coe_le_coe (α := ℝ≥0) (a := r) (b := θ ω)).symm
    rw [hset]
    exact hθ r
  exact 𝓕.le r _ h

/-- The mean of a right-continuous sub-martingale is right-continuous. -/
private lemma isRightContinuous_mean_of_isRightContinuous {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {Y : ℝ≥0 → Ω → ℝ} (hY : Submartingale Y 𝓕 P)
    (hrcY : ∀ ω, IsRightContinuous fun t ↦ Y t ω) :
    IsRightContinuous fun t ↦ ∫ ω, Y t ω ∂P := by
  let F : ℝ≥0 → ℝ := fun t ↦ ∫ ω, Y t ω ∂P
  have hFmono : Monotone F := fun a b hab ↦ by
    simpa [F] using hY.setIntegral_le hab (s := Set.univ) MeasurableSet.univ
  intro s
  change Tendsto F (𝓝[>] s) (𝓝 (F s))
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact lt_of_lt_of_le ha (hFmono ht.le)
  · intro b hb
    let u : ℕ → ℝ≥0 := fun n ↦ s + 1 / ((n : ℝ≥0) + 1)
    have hu_anti : Antitone u := by
      intro m n hmn
      have hmn' : (m : ℝ≥0) + 1 ≤ (n : ℝ≥0) + 1 := by
        exact_mod_cast Nat.succ_le_succ hmn
      exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) hmn')
    have hu_pos : ∀ n, s < u n := by
      intro n
      exact lt_add_of_pos_right s (by positivity)
    have hu_lim : Tendsto u atTop (𝓝 s) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      simpa [u] using (tendsto_const_nhds (x := s)).add h0
    have hu_nhds : Tendsto u atTop (𝓝[>] s) :=
      tendsto_nhdsWithin_iff.2 ⟨hu_lim, .of_forall hu_pos⟩
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y (u n) ω) atTop (𝓝 (Y s ω)) :=
      Eventually.of_forall fun ω ↦
        (show Tendsto (fun t : ℝ≥0 ↦ Y t ω) (𝓝[>] s) (𝓝 (Y s ω)) from hrcY ω s).comp hu_nhds
    obtain ⟨-, hL1⟩ :=
      Kallenberg.Internal.Martingale.submartingale_tendsto_eLpNorm_of_antitone hY hu_anti hlim
    have hFlim : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F s)) := by
      simpa [F] using tendsto_integral_of_L1' (Y s)
        (Eventually.of_forall fun n ↦ hY.integrable (u n)) hL1
    have hev : ∀ᶠ n in atTop, F (u n) < b := hFlim.eventually (Iio_mem_nhds hb)
    obtain ⟨N, hN⟩ := hev.exists
    filter_upwards [Ioo_mem_nhdsGT (hu_pos N)] with t ht
    exact lt_of_le_of_lt (hFmono ht.2.le) hN

/-- Between two nonnegative reals there is a nonnegative rational. -/
private lemma exists_nnrat_between {a b : ℝ≥0} (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, hq0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using hq0
  have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    ext
    have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
    simp
  rw [hq] at h1 h2
  exact ⟨q, h1, h2⟩

/-- There is a sequence of nonnegative rationals above `t` tending to `t`. -/
private lemma exists_antitone_nnrat_gt (t : ℝ≥0) :
    ∃ u : ℕ → ℚ≥0, (∀ n, t < (u n : ℝ≥0)) ∧
      Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝 t) := by
  have hd : DenseRange fun q : ℚ≥0 ↦ (q : ℝ≥0) :=
    dense_of_exists_between fun a b hab ↦ by
      obtain ⟨q, h1, h2⟩ := exists_nnrat_between hab
      exact ⟨(q : ℝ≥0), ⟨q, rfl⟩, h1, h2⟩
  obtain ⟨u, -, htu, hut⟩ := hd.exists_seq_strictAnti_tendsto NNRat.cast_mono t
  exact ⟨u, fun n ↦ htu n, by simpa [Function.comp_def] using hut⟩

/-- Two right-continuous real functions agreeing at the nonnegative rational times agree
everywhere. -/
private lemma eq_of_isRightContinuous_eq_on_rationals {f g : ℝ≥0 → ℝ}
    (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    (h : ∀ q : ℚ≥0, f (q : ℝ≥0) = g (q : ℝ≥0)) : f = g := by
  funext t
  obtain ⟨u, hgt, hlim⟩ := exists_antitone_nnrat_gt t
  have hu : Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hgt⟩
  have hf_t : Tendsto (fun n ↦ f (u n : ℝ≥0)) atTop (𝓝 (f t)) :=
    (show Tendsto f (𝓝[>] t) (𝓝 (f t)) from hf t).comp hu
  have hg_t : Tendsto (fun n ↦ g (u n : ℝ≥0)) atTop (𝓝 (g t)) :=
    (show Tendsto g (𝓝[>] t) (𝓝 (g t)) from hg t).comp hu
  have heq : (fun n ↦ f (u n : ℝ≥0)) = fun n ↦ g (u n : ℝ≥0) := by
    funext n
    exact h (u n)
  rw [heq] at hf_t
  exact tendsto_nhds_unique hf_t hg_t

/-- A right-continuous local sub-martingale is almost surely bounded on compact time intervals. -/
private lemma ae_bounded_on_compacts_of_isLocalSubmartingale {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsLocalSubmartingale 𝓕 P X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t : ℝ≥0, t ≤ T → |X t ω - X 0 ω| ≤ C := by
  obtain ⟨ρ, hρ, hsub⟩ := hX.exists_localizing
  let Y : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ stoppedProcess X (ρ n) t ω - X 0 ω
  have hY_rc : ∀ n ω, IsRightContinuous fun t ↦ Y n t ω := fun n ω ↦ by
    have h1 : IsRightContinuous (fun t : ℝ≥0 ↦ stoppedProcess X (ρ n) t ω) :=
      isRightContinuous_stoppedProcess hrc (ρ n) ω
    have h2 : IsRightContinuous (fun _ : ℝ≥0 ↦ X 0 ω) := IsRightContinuous.const
    have hsub := h1.sub h2
    convert hsub
  have hY_cad_n : ∀ n : ℕ, ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y n t ω := by
    intro n
    have hY : Submartingale (Y n) 𝓕 P := hsub n
    have hmean : IsRightContinuous fun t ↦ ∫ ω, Y n t ω ∂P :=
      isRightContinuous_mean_of_isRightContinuous hY (hY_rc n)
    obtain ⟨Z, -, hZ_cad, hZ_ver, -⟩ :=
      ((submartingale_exists_isCadlag_version_tfae hY).out 3 1).mp hmean
    have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, Y n (q : ℝ≥0) ω = Z (q : ℝ≥0) ω :=
      ae_all_iff.2 fun q ↦ hZ_ver (q : ℝ≥0)
    have hEqZ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y n t ω = Z t ω := by
      filter_upwards [hrat] with ω hω
      have hfun : (fun t : ℝ≥0 ↦ Y n t ω) = fun t : ℝ≥0 ↦ Z t ω :=
        eq_of_isRightContinuous_eq_on_rationals (hY_rc n ω) (hZ_cad ω).isRightContinuous
          (fun q ↦ hω q)
      exact fun t ↦ congrFun hfun t
    filter_upwards [hEqZ] with ω hω
    have hfuneq : (fun t : ℝ≥0 ↦ Y n t ω) = fun t : ℝ≥0 ↦ Z t ω := funext hω
    rw [hfuneq]
    exact hZ_cad ω
  have hY_cad_all : ∀ᵐ ω ∂P, ∀ n : ℕ, IsCadlag fun t ↦ Y n t ω :=
    ae_all_iff.2 hY_cad_n
  have hY_bdd_all : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ M : ℕ, ∃ C : ℝ,
      ∀ t ∈ Set.Icc (0 : ℝ≥0) (M : ℝ≥0), |Y n t ω| ≤ C := by
    filter_upwards [hY_cad_all] with ω hω
    intro n M
    have hb := isBounded_image_of_isCadlag_of_isCompact (hω n)
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := (M : ℝ≥0)))
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hb
    refine ⟨C, fun t ht ↦ ?_⟩
    have hmem : Y n t ω ∈ (fun t : ℝ≥0 ↦ Y n t ω) '' Set.Icc (0 : ℝ≥0) (M : ℝ≥0) :=
      ⟨t, ht, rfl⟩
    have := hC hmem
    simpa [Real.dist_eq] using this
  filter_upwards [hY_bdd_all, hρ.tendsto_top] with ω hbdd hρlim
  intro T
  obtain ⟨M, hTM⟩ := exists_nat_ge T
  have hev : ∀ᶠ n in atTop, (M : WithTop ℝ≥0) < ρ n ω :=
    hρlim.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (M : ℝ≥0)))
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨C, hC⟩ := hbdd n M
  refine ⟨C, fun t ht ↦ ?_⟩
  have htM : t ≤ (M : ℝ≥0) := le_trans ht hTM
  have hstopped : stoppedProcess X (ρ n) t ω = X t ω := by
    refine stoppedProcess_eq_of_le ?_
    exact le_of_lt (lt_of_le_of_lt (WithTop.coe_le_coe.2 htM) hn)
  have hbound := hC t ⟨zero_le, htM⟩
  simpa [Y, hstopped] using hbound

/-- The first entry time of an interval `(r, ∞)` is nondecreasing in `r`. -/
private lemma hittingPos_monotone_Ioi {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} (ω : Ω) :
    Monotone fun r : ℝ ↦ hittingPos Z (Set.Ioi r) ω := by
  intro r₁ r₂ h12
  refine sInf_le_sInf ?_
  rintro _ ⟨t, ⟨ht0, htr₂⟩, rfl⟩
  exact ⟨t, ⟨ht0, lt_of_le_of_lt h12 htr₂⟩, rfl⟩

/-- A path uniformly bounded on compact intervals has hitting times of `(n, ∞)` tending to `∞`. -/
private lemma tendsto_hittingPos_atTop {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ}
    (hbd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ t : ℝ≥0, t ≤ T → |X t ω - X 0 ω| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      hittingPos (fun t ω ↦ |X t ω - X 0 ω|) (Set.Ioi (n : ℝ)) ω) atTop (𝓝 ⊤) := by
  filter_upwards [hbd] with ω hω
  rw [WithTop.tendsto_nhds_top_iff]
  intro a
  obtain ⟨C, hC⟩ := hω (a + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt C
  refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  have hNn : C < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have hTle : ((a + 1 : ℝ≥0) : WithTop ℝ≥0) ≤
      hittingPos (fun t ω ↦ |X t ω - X 0 ω|) (Set.Ioi (n : ℝ)) ω := by
    simp only [hittingPos, Set.mem_Ioi]
    by_cases hne : ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) ''
        {t : ℝ≥0 | 0 < t ∧ (n : ℝ) < |X t ω - X 0 ω|}).Nonempty
    · refine le_csInf hne ?_
      rintro _ ⟨t, ⟨ht0, htn⟩, rfl⟩
      by_contra hle
      have hlt : t < a + 1 := WithTop.coe_lt_coe.1 (lt_of_not_ge hle)
      exact absurd (hC t (le_of_lt hlt)) (not_le.2 (lt_trans hNn htn))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, sInf_empty]
      exact le_top
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (lt_add_one a)) hTle

/-- For a stopping time `τ ≤ σ ∧ n`, the centered value of a stopped process at a finite time is
bounded by `max n` times its centered value at `τ`. -/
private lemma abs_eval_min_sub_le_max {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {n : ℕ} (hτ_le_n : ∀ ω, τ ω ≤ (n : WithTop ℝ≥0))
    (hτ_le_σ : ∀ ω, τ ω ≤
      hittingPos (fun t ω ↦ |X t ω - X 0 ω|) (Set.Ioi (n : ℝ)) ω)
    (θ : Ω → ℝ≥0) (ω : Ω) :
    |stoppedProcess X τ (θ ω) ω - X 0 ω| ≤
      max (n : ℝ) |stoppedValue X τ ω - X 0 ω| := by
  let c : ℝ≥0 := (τ ω).untopA
  have hτ_ne : τ ω ≠ ⊤ :=
    ne_top_of_le_ne_top (WithTop.coe_ne_top : ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤) (hτ_le_n ω)
  have hτ_coe : (c : WithTop ℝ≥0) = τ ω := by
    rcases hτ : τ ω with _ | c'
    · exact absurd hτ hτ_ne
    · dsimp [c]
      rw [hτ]
      rfl
  have hmin_eq : stoppedProcess X τ (θ ω) ω = X (min (θ ω) c) ω := by
    change X (min ((θ ω : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ω = X (min (θ ω) c) ω
    rw [← hτ_coe, ← WithTop.coe_min]
    rfl
  have hs_le_σ : ((min (θ ω) c : ℝ≥0) : WithTop ℝ≥0) ≤
      hittingPos (fun t ω ↦ |X t ω - X 0 ω|) (Set.Ioi (n : ℝ)) ω := by
    refine le_trans (WithTop.coe_le_coe.2 (min_le_right _ _)) ?_
    rw [hτ_coe]
    exact hτ_le_σ ω
  rw [hmin_eq]
  by_cases hs0 : min (θ ω) c = 0
  · rw [hs0]
    simp only [sub_self, abs_zero]
    exact le_max_of_le_left (Nat.cast_nonneg n)
  · by_cases hgt : (n : ℝ) < |X (min (θ ω) c) ω - X 0 ω|
    · have hσ_le : hittingPos (fun t ω ↦ |X t ω - X 0 ω|) (Set.Ioi (n : ℝ)) ω ≤
          ((min (θ ω) c : ℝ≥0) : WithTop ℝ≥0) := by
        simp only [hittingPos, Set.mem_Ioi]
        exact sInf_le ⟨min (θ ω) c,
          ⟨lt_of_le_of_ne zero_le (Ne.symm hs0), hgt⟩, rfl⟩
      have hsc : min (θ ω) c = c := by
        have h1 : ((min (θ ω) c : ℝ≥0) : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0) :=
          WithTop.coe_le_coe.2 (min_le_right _ _)
        have h2 : (c : WithTop ℝ≥0) ≤
            hittingPos (fun t ω ↦ |X t ω - X 0 ω|) (Set.Ioi (n : ℝ)) ω := by
          rw [hτ_coe]
          exact hτ_le_σ ω
        have heq : ((min (θ ω) c : ℝ≥0) : WithTop ℝ≥0) = (c : WithTop ℝ≥0) :=
          le_antisymm h1 (le_trans h2 hσ_le)
        exact WithTop.coe_inj.1 heq
      rw [hsc]
      exact le_max_right _ _
    · exact le_trans (le_of_not_gt hgt) (le_max_left _ _)

/-- The centered stopped process of a right-continuous process has right-continuous paths. -/
private lemma isRightContinuous_stoppedProcess_sub {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) (ρ : Ω → WithTop ℝ≥0) :
    ∀ ω, IsRightContinuous fun t ↦ stoppedProcess X ρ t ω - X 0 ω := by
  intro ω
  have h1 : IsRightContinuous (fun t : ℝ≥0 ↦ stoppedProcess X ρ t ω) :=
    isRightContinuous_stoppedProcess hrc ρ ω
  have h2 : IsRightContinuous (fun _ : ℝ≥0 ↦ X 0 ω) := IsRightContinuous.const
  have hsub := h1.sub h2
  convert hsub

/-- The centered version of [kallenberg2021], Lemma 10.6, for a local sub-martingale with
right-continuous paths: some localizing sequence makes the stopped centered processes of class
(D). -/
private lemma exists_isLocalizingSequence_centered_isClassD {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsLocalSubmartingale 𝓕 P X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
      ∀ n, IsClassD 𝓕 P (fun t ω ↦ stoppedProcess X (τ n) t ω - X 0 ω) := by
  obtain ⟨ρ, hρ, hsub⟩ := hX.exists_localizing
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦
    hittingPos (fun t ω ↦ |X t ω - X 0 ω|) (Set.Ioi (n : ℝ))
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦
    min (ρ n ω) (min (σ n ω) (n : WithTop ℝ≥0))
  have hσ_stop : ∀ n, IsStoppingTime 𝓕 (σ n) := by
    intro n
    have hw : IsWeaklyOptional 𝓕 (σ n) := by
      refine Kallenberg.isWeaklyOptional_hittingPos_of_isOpen ?_ ?_ ?_ ?_
      · intro t
        have hX0m : Measurable[𝓕 t] (X 0) :=
          (hX.adapted 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
        have hdiff : Measurable[𝓕 t] (fun ω ↦ X t ω - X 0 ω) :=
          (hX.adapted t).sub hX0m
        simpa [Function.comp_def] using (continuous_abs.measurable.comp hdiff)
      · intro ω
        have h1 : IsRightContinuous fun t ↦ X t ω - X 0 ω :=
          (hrc ω).sub (IsRightContinuous.const (c := X 0 ω))
        simpa [Function.comp_def] using h1.continuous_comp continuous_abs
      · exact measurableSet_Ioi
      · exact isOpen_Ioi
    have hr := Kallenberg.isWeaklyOptional_iff.mp hw
    rwa [Filtration.IsRightContinuous.eq] at hr
  have hτ_stop : ∀ n, IsStoppingTime 𝓕 (τ n) := by
    intro n
    change IsStoppingTime 𝓕 fun ω ↦
      min (ρ n ω) (min (σ n ω) ((n : ℝ≥0) : WithTop ℝ≥0))
    exact (hρ.isStoppingTime n).min ((hσ_stop n).min (isStoppingTime_const 𝓕 (n : ℝ≥0)))
  have hσ_mono : ∀ ω, Monotone fun n : ℕ ↦ σ n ω := by
    intro ω m n hmn
    exact hittingPos_monotone_Ioi (Z := fun t ω ↦ |X t ω - X 0 ω|) ω
      (Nat.cast_le.mpr hmn)
  have hσ_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ σ n ω) atTop (𝓝 ⊤) :=
    tendsto_hittingPos_atTop (ae_bounded_on_compacts_of_isLocalSubmartingale hX hrc)
  have hnat_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) atTop (𝓝 ⊤) := by
    rw [WithTop.tendsto_nhds_top_iff]
    intro a
    obtain ⟨N, hN⟩ := exists_nat_ge (a + 1)
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hN' : a < (n : ℝ≥0) :=
      lt_of_lt_of_le (lt_add_one a) (le_trans hN (Nat.cast_le.mpr hn))
    exact WithTop.coe_lt_coe.2 hN'
  have hτ_loc : IsLocalizingSequence 𝓕 τ P :=
    { isStoppingTime := hτ_stop
      mono := by
        filter_upwards [hρ.mono] with ω hρω
        intro m n hmn
        refine min_le_min (hρω hmn) ?_
        refine min_le_min (hσ_mono ω hmn) ?_
        exact WithTop.coe_le_coe.2 (Nat.cast_le.mpr hmn)
      tendsto_top := by
        filter_upwards [hρ.tendsto_top, hσ_tendsto] with ω hρω hσω
        have hmin := hρω.min (hσω.min hnat_tendsto)
        simpa [τ, σ] using hmin }
  have hClassD : ∀ n, IsClassD 𝓕 P
      (fun t ω ↦ stoppedProcess X (τ n) t ω - X 0 ω) := by
    intro n
    have hmeas : Measurable (Function.uncurry
        fun t ω ↦ stoppedProcess X (τ n) t ω - X 0 ω) := by
      have hprog : IsProgressive 𝓕 (stoppedProcess X (τ n)) :=
        isProgressive_stoppedProcess hX.adapted hrc (hτ_stop n)
      have hmeas_stop : Measurable (Function.uncurry (stoppedProcess X (τ n))) :=
        measurable_uncurry_of_isProgressive hprog
      have hX0m : Measurable (X 0) := (hX.adapted 0).mono (𝓕.le 0) le_rfl
      change Measurable fun p : ℝ≥0 × Ω ↦
        Function.uncurry (stoppedProcess X (τ n)) p - X 0 p.2
      exact hmeas_stop.sub (hX0m.comp measurable_snd)
    refine ⟨hmeas, ?_⟩
    let idx := {θ : Ω → ℝ≥0 // IsStoppingTime 𝓕 fun ω ↦ (θ ω : WithTop ℝ≥0)}
    let F : idx → Ω → ℝ := fun θ ω ↦
      stoppedProcess X (τ n) (θ.1 ω) ω - X 0 ω
    let G : Ω → ℝ := fun ω ↦ (n : ℝ) + |stoppedValue X (τ n) ω - X 0 ω|
    have hG_int : Integrable G P := by
      have hY : Submartingale (fun t ω ↦ stoppedProcess X (ρ n) t ω - X 0 ω) 𝓕 P := hsub n
      have hY_rc : ∀ᵐ ω ∂P, IsRightContinuous
          fun t ↦ stoppedProcess X (ρ n) t ω - X 0 ω :=
        Eventually.of_forall fun ω ↦ isRightContinuous_stoppedProcess_sub hrc (ρ n) ω
      have hτ_bdd : IsAEBoundedTime P (τ n) := by
        refine ⟨(n : ℝ≥0), ae_of_all P fun ω ↦ ?_⟩
        exact le_trans (min_le_right _ _) (min_le_right _ _)
      have hstoppedVal_eq :
          stoppedValue (fun t ω ↦ stoppedProcess X (ρ n) t ω - X 0 ω) (τ n) =
            fun ω ↦ stoppedValue X (τ n) ω - X 0 ω := by
        funext ω
        have hτ_le_n : τ n ω ≤ (n : WithTop ℝ≥0) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hτ_ne : τ n ω ≠ ⊤ :=
          ne_top_of_le_ne_top (WithTop.coe_ne_top : ((n : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤) hτ_le_n
        have hτ_coe : ((τ n ω).untopA : WithTop ℝ≥0) = τ n ω := by
          cases hτ : τ n ω with
          | top => exact absurd hτ hτ_ne
          | coe c => rfl
        have hle : (((τ n ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n ω := by
          rw [hτ_coe]
          exact min_le_left _ _
        have hstop_eq : stoppedProcess X (ρ n) ((τ n ω).untopA) ω =
            X ((τ n ω).untopA) ω :=
          stoppedProcess_eq_of_le hle
        simp [stoppedValue, hstop_eq]
      have hint_stop : Integrable
          (stoppedValue (fun t ω ↦ stoppedProcess X (ρ n) t ω - X 0 ω) (τ n)) P :=
        (Kallenberg.submartingale_stoppedValue_min_le_condExp hY hY_rc
          (hτ_stop n) (hτ_stop n) hτ_bdd).1
      have hint_center : Integrable
          (fun ω ↦ stoppedValue X (τ n) ω - X 0 ω) P := by
        rw [← hstoppedVal_eq]
        exact hint_stop
      have hint_abs : Integrable
          (fun ω ↦ |stoppedValue X (τ n) ω - X 0 ω|) P := by
        simpa [Real.norm_eq_abs] using hint_center.norm
      have hsum : Integrable
          (fun ω ↦ (n : ℝ) + |stoppedValue X (τ n) ω - X 0 ω|) P :=
        (integrable_const (n : ℝ)).add hint_abs
      simpa [G] using hsum
    have hbound : ∀ θ : idx, ∀ ω, |F θ ω| ≤ G ω := by
      intro θ ω
      have hτ_le_n : ∀ ω', τ n ω' ≤ (n : WithTop ℝ≥0) := fun ω' ↦
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hτ_le_σ : ∀ ω', τ n ω' ≤ σ n ω' := fun ω' ↦
        le_trans (min_le_right _ _) (min_le_left _ _)
      have h1 := abs_eval_min_sub_le_max (X := X) (τ := τ n) (n := n)
        hτ_le_n hτ_le_σ θ.1 ω
      have h2 : max (n : ℝ) |stoppedValue X (τ n) ω - X 0 ω| ≤ G ω := by
        dsimp [G]
        exact max_le (le_add_of_nonneg_right (abs_nonneg _))
          (le_add_of_nonneg_left (Nat.cast_nonneg n))
      calc |F θ ω| ≤ max (n : ℝ) |stoppedValue X (τ n) ω - X 0 ω| := h1
        _ ≤ G ω := h2
    have hF_ae : ∀ θ : idx, AEStronglyMeasurable (F θ) P := by
      intro θ
      have hθm : Measurable θ.1 := measurable_of_isStoppingTime_finite θ.2
      have hcomp : Measurable fun ω : Ω ↦
          Function.uncurry (fun t ω ↦ stoppedProcess X (τ n) t ω - X 0 ω) (θ.1 ω, ω) :=
        hmeas.comp (hθm.prodMk measurable_id)
      simpa [F] using hcomp.aestronglyMeasurable
    have hF_dom : ∀ θ : idx,
        (fun ω ↦ ‖F θ ω‖ₑ) ≤ᵐ[P] fun ω ↦ ‖G ω‖ₑ := by
      intro θ
      filter_upwards with ω
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hG_nonneg : 0 ≤ G ω := by
        dsimp [G]
        exact add_nonneg (Nat.cast_nonneg n) (abs_nonneg _)
      rw [abs_of_nonneg hG_nonneg]
      exact hbound θ ω
    have hUnif : UniformIntegrable (fun θ : idx ↦ F θ) 1 P := by
      have hG_memLp : MemLp G 1 P := memLp_one_iff_integrable.mpr hG_int
      have hG_unif : UnifIntegrable (fun _ : idx ↦ G) 1 P :=
        (uniformIntegrable_const (ι := idx) (g := G) le_rfl ENNReal.one_ne_top hG_memLp).1
      refine ⟨hG_unif.ae_mono hF_ae hF_dom, ?_⟩
      refine ⟨(eLpNorm G 1 P).toNNReal, fun θ ↦ ?_⟩
      have hmono : eLpNorm (F θ) 1 P ≤ eLpNorm G 1 P :=
        eLpNorm_mono_ae_real (hF_ae θ) (by
          filter_upwards with ω
          rw [Real.norm_eq_abs]
          exact hbound θ ω)
      rwa [ENNReal.coe_toNNReal hG_memLp.eLpNorm_ne_top]
    simpa [idx, F] using hUnif
  exact ⟨τ, hτ_loc, hClassD⟩

/-- [kallenberg2021], Lemma 10.6: a right-continuous local sub-martingale with `X_0 = 0` is locally
of class (D): the stopped processes `X^{τ_n}` are of class (D) for some localizing sequence. -/
theorem exists_isLocalizingSequence_isClassD {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsLocalSubmartingale 𝓕 P X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) (hX0 : X 0 =ᵐ[P] 0) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
      ∀ n, IsClassD 𝓕 P (stoppedProcess X (τ n)) := by
  obtain ⟨τ, hτloc, hτD⟩ := exists_isLocalizingSequence_centered_isClassD hX hrc
  refine ⟨τ, hτloc, fun n ↦ ?_⟩
  have hDc := hτD n
  have hX0m : Measurable (X 0) := (hX.adapted 0).mono (𝓕.le 0) le_rfl
  have hmeas : Measurable (Function.uncurry (stoppedProcess X (τ n))) := by
    have hcenter := hDc.measurable
    have hEq : Function.uncurry (stoppedProcess X (τ n)) =
        fun p : ℝ≥0 × Ω ↦
          Function.uncurry (fun t ω ↦ stoppedProcess X (τ n) t ω - X 0 ω) p + X 0 p.2 := by
      funext p
      simp [Function.uncurry]
    rw [hEq]
    exact hcenter.add (hX0m.comp measurable_snd)
  refine ⟨hmeas, ?_⟩
  exact hDc.uniformIntegrable.ae_eq fun θ ↦ by
    filter_upwards [hX0] with ω hω
    simp [hω]

/-- [kallenberg2021], Lemma 10.6, for an arbitrary initial value: a right-continuous local
sub-martingale is locally of class (D), in the centered sense of `IsLocallyClassD`. -/
theorem isLocallyClassD_of_isLocalSubmartingale {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsLocalSubmartingale 𝓕 P X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) : IsLocallyClassD 𝓕 P X :=
  exists_isLocalizingSequence_centered_isClassD hX hrc

end Kallenberg.Internal.Compensator
