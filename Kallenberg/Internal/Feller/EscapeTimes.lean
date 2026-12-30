/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.CanonicalFellerProcess
public import Kallenberg.Internal.Feller.FellerPathChecks
public import Kallenberg.Internal.Feller.PathMeasurability
public import Kallenberg.Internal.Feller.CanonicalFellerLaws

/-! # Auxiliary results: absorbing states and escape times

Lemmas for the proofs of the statements of `Kallenberg.Feller.Dynkin`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-! ### Checks of `escapeTime` -/

section EscapeTimeSpec

variable {S : Type*} [MetricSpace S]

/-- For a path started at `a ∈ S`, a time satisfies the defining condition of `escapeTime` iff the
path is outside the closed ball of radius `h` around `a` at that time. -/
private lemma mem_escapeTime_set_iff {x : ℝ≥0 → OnePoint S} {a : S} (hx0 : x 0 = (a : OnePoint S))
    {h : ℝ} (hh : 0 ≤ h) (t : ℝ≥0) :
    (x t ≠ x 0 ∧ ∀ a' b : S, x 0 = (a' : OnePoint S) → x t = (b : OnePoint S) → h < dist b a') ↔
      x t ∉ ((↑) : S → OnePoint S) '' Metric.closedBall a h := by
  constructor
  · rintro ⟨-, hball⟩ hmem
    rcases hmem with ⟨b, hb, hbx⟩
    have hdist : dist b a ≤ h := Metric.mem_closedBall.mp hb
    have hgt : h < dist b a := hball a b hx0 hbx.symm
    linarith
  · intro hout
    constructor
    · intro hxeq
      apply hout
      refine ⟨a, Metric.mem_closedBall.mpr ?_, ?_⟩
      · simpa using hh
      · rw [hxeq, hx0]
    · intro a' b h0' htb
      by_contra hle
      have ha : a' = a := by
        apply OnePoint.coe_injective
        rw [← h0', hx0]
      have hdist' : dist b a' ≤ h := le_of_not_gt hle
      have hdist : dist b a ≤ h := by rwa [ha] at hdist'
      apply hout
      exact ⟨b, Metric.mem_closedBall.mpr hdist, htb.symm⟩

/-- For a path started in `S`, the defining set of `escapeTime` is the set of times the path is
outside the closed ball of radius `h` around its starting point. -/
private lemma escapeTime_eq_sInf_closedBall {a : S} {h : ℝ} (hh : 0 ≤ h)
    {x : ℝ≥0 → OnePoint S} (hx0 : x 0 = (a : OnePoint S)) :
    escapeTime h x =
      sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | x t ∉ ((↑) : S → OnePoint S) '' Metric.closedBall a h}) := by
  unfold escapeTime
  have hset : {t : ℝ≥0 | x t ≠ x 0 ∧ ∀ a' b : S, x 0 = (a' : OnePoint S) → x t = (b : OnePoint S) → h < dist b a'} =
      {t : ℝ≥0 | x t ∉ ((↑) : S → OnePoint S) '' Metric.closedBall a h} :=
    Set.ext fun t ↦ mem_escapeTime_set_iff hx0 hh t
  rw [hset]

/-- For a path started in `S`, a time lies outside the closed ball of radius `h` around the starting
point iff it satisfies the defining condition of `escapeTime`. -/
private lemma escapeTime_spec_aux (a : S) {h : ℝ} (hh : 0 ≤ h) :
    (∀ x : ℝ≥0 → OnePoint S, x 0 = (a : OnePoint S) → escapeTime h x =
      sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | x t ∉ ((↑) : S → OnePoint S) '' Metric.closedBall a h})) ∧
      ∀ r : ℝ≥0, 0 < r → escapeTime h (fun t ↦ if t < r then (a : OnePoint S) else OnePoint.infty) = r := by
  refine ⟨fun x hx0 ↦ escapeTime_eq_sInf_closedBall hh hx0, fun r hr ↦ ?_⟩
  have h0 : (fun t : ℝ≥0 ↦ if t < r then (a : OnePoint S) else OnePoint.infty) 0 = (a : OnePoint S) := by
    simp [hr]
  rw [escapeTime_eq_sInf_closedBall hh h0]
  have hset : {t : ℝ≥0 | (fun t : ℝ≥0 ↦ if t < r then (a : OnePoint S) else OnePoint.infty) t ∉
      ((↑) : S → OnePoint S) '' Metric.closedBall a h} = Set.Ici r := by
    ext t
    constructor
    · intro ht
      by_contra hnot
      have htr : t < r := lt_of_not_ge hnot
      apply ht
      refine ⟨a, Metric.mem_closedBall.mpr ?_, ?_⟩
      · simpa using hh
      · simp [htr]
    · intro ht
      have hrt : r ≤ t := ht
      have hval : (if t < r then (a : OnePoint S) else OnePoint.infty) = OnePoint.infty := by
        simp [not_lt.mpr hrt]
      change (if t < r then (a : OnePoint S) else OnePoint.infty) ∉
        ((↑) : S → OnePoint S) '' Metric.closedBall a h
      rw [hval]
      intro hmem
      rcases hmem with ⟨b, -, hb⟩
      exact (OnePoint.coe_ne_infty b) hb
  rw [hset]
  apply le_antisymm
  · exact sInf_le (Set.mem_image_of_mem (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) (Set.mem_Ici.mpr le_rfl))
  · refine le_sInf ?_
    rintro u ⟨t, ht, rfl⟩
    exact WithTop.coe_le_coe.mpr ht

end EscapeTimeSpec

section EscapeTimeSpecTarget

variable {S : Type*} [MetricSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- Check of `escapeTime`: for a path started from `a ∈ S`, a time `t` counts iff `x t` is outside
the closed ball of radius `h` around `a`, and `∞` is outside. A path which stays at `a` and is
killed at time `r > 0` has `τ_h = r` for every `h ≥ 0`. -/
theorem escapeTime_spec (a : S) {h : ℝ} (hh : 0 ≤ h) :
    (∀ x : ℝ≥0 → OnePoint S, x 0 = a → escapeTime h x =
      sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | x t ∉ ((↑) : S → OnePoint S) '' Metric.closedBall a h})) ∧
      ∀ r : ℝ≥0, 0 < r → escapeTime h (fun t ↦ if t < r then (a : OnePoint S) else OnePoint.infty) = r :=
  escapeTime_spec_aux a hh

end EscapeTimeSpecTarget

/-! ### Absorbing states -/

section AbsorbingTfae

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- If a right-continuous path is constant on a dense set of times, then it is constant everywhere.
-/
private lemma eq_of_rightContinuous_of_dense {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : ℝ≥0 → Y} (hf : IsRightContinuous f) {D : Set ℝ≥0} (hD : Dense D) {c : Y}
    (hconst : ∀ q ∈ D, f q = c) (t : ℝ≥0) : f t = c := by
  obtain ⟨u, -, hu_mem, hu_tend⟩ := hD.exists_seq_strictAnti_tendsto_of_lt (x := t) (y := t + 1) (lt_add_one t)
  have hu_within : Tendsto u atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Eventually.of_forall fun n ↦ (hu_mem n).1.1⟩
  have h1 : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f t)) :=
    (show Tendsto f (𝓝[>] t) (𝓝 (f t)) from hf t).comp hu_within
  have h2 : Tendsto (fun n ↦ f (u n)) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hconst (u n) (hu_mem n).2).symm)
  exact tendsto_nhds_unique h1 h2

/-- [kallenberg2021], before Proposition 17.14 and before Lemma 17.22: for `x ∈ S`, equivalent are:
`x` is absorbing, that is `P_x (X ≡ x) = 1`; `P_x (X_t = x) = 1` for each `t`, which is the book's
definition by the transition kernels; `T_t f(x) = f(x)` for all `t` and `f ∈ C₀(S)`. -/
theorem isAbsorbingState_tfae (hQ : IsFellerFamily T Q) (x : S) :
    [IsAbsorbingState (Q x) x,
      ∀ t, ∀ᵐ y ∂Q x, y.1 t = (x : OnePoint S),
      ∀ t (f : C₀(S, ℝ)), T t f x = f x].TFAE := by
  have hQm := (isMarkovKernel_of_isFellerFamily hQ).1
  have : IsProbabilityMeasure (Q x) := hQm.isProbabilityMeasure (x : OnePoint S)
  obtain ⟨μ, hμ, -⟩ := hQ.exists_kernels
  tfae_have 1 → 2 := by
    intro h t
    filter_upwards [h] with y hy
    exact hy t
  tfae_have 2 → 1 := by
    intro h
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    have hD : ∀ᵐ y ∂Q x, ∀ q ∈ D, y.1 q = (x : OnePoint S) :=
      (ae_ball_iff hDc).2 fun q _ ↦ h q
    filter_upwards [hD] with y hy t
    exact eq_of_rightContinuous_of_dense y.2.isCadlag.isRightContinuous hDd hy t
  tfae_have 2 → 3 := by
    intro h t f
    have hlaw := map_eval_eq_kernel hQ hμ (x : OnePoint S) t
    calc
      T t f x = ∫ z : OnePoint S, f.toOnePoint z ∂(μ t (x : OnePoint S)) := hμ.apply_eq t f x
      _ = ∫ z : OnePoint S, f.toOnePoint z ∂((Q x).map (fun y : FellerPath S ↦ y.1 t)) := by rw [hlaw]
      _ = ∫ y : FellerPath S, f.toOnePoint (y.1 t) ∂Q x := by
            rw [integral_map (measurable_fellerPath_eval t).aemeasurable
              f.toOnePoint.continuous.measurable.aestronglyMeasurable]
      _ = ∫ y : FellerPath S, f.toOnePoint (x : OnePoint S) ∂Q x := by
            apply integral_congr_ae
            filter_upwards [h t] with y hy
            rw [hy]
      _ = f x := by
            rw [integral_const, probReal_univ, one_smul]
            exact ZeroAtInftyContinuousMap.toOnePoint_coe f x
  tfae_have 3 → 2 := by
    intro h t
    have hlaw := map_eval_eq_kernel hQ hμ (x : OnePoint S) t
    have hmap : (Q x).map (fun y : FellerPath S ↦ y.1 t) = Measure.dirac (x : OnePoint S) := by
      apply ext_of_forall_integral_toOnePoint
      intro f
      calc
        ∫ z : OnePoint S, f.toOnePoint z ∂((Q x).map (fun y : FellerPath S ↦ y.1 t))
            = ∫ y : FellerPath S, f.toOnePoint (y.1 t) ∂Q x := by
              rw [integral_map (measurable_fellerPath_eval t).aemeasurable
                f.toOnePoint.continuous.measurable.aestronglyMeasurable]
        _ = ∫ z : OnePoint S, f.toOnePoint z ∂(μ t (x : OnePoint S)) := by
              rw [← hlaw, integral_map (measurable_fellerPath_eval t).aemeasurable
                f.toOnePoint.continuous.measurable.aestronglyMeasurable]
        _ = T t f x := (hμ.apply_eq t f x).symm
        _ = f x := h t f
        _ = ∫ z : OnePoint S, f.toOnePoint z ∂(Measure.dirac (x : OnePoint S)) := by
              simp
    have hd : ∀ᵐ z ∂((Q x).map (fun y : FellerPath S ↦ y.1 t)), z = (x : OnePoint S) := by
      rw [hmap]
      exact (ae_dirac_iff (measurableSet_singleton (x : OnePoint S))).2 rfl
    exact ae_of_ae_map (measurable_fellerPath_eval t).aemeasurable hd
  tfae_finish

end AbsorbingTfae

/-! ### Absorbing states and escape times -/

section AbsorbingEscapeTime

variable {S : Type*} [MetricSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}

-- The unused instances are kept, so that the type is that of the main statement.
set_option linter.unusedSectionVars false in
/-- [kallenberg2021], before Lemma 17.22: a state `x ∈ S` is absorbing iff `τ_h = ∞` almost surely
under `P_x`, for every `h > 0`. -/
theorem isAbsorbingState_iff_escapeTime (hQ : IsFellerFamily T Q) (x : S) :
    IsAbsorbingState (Q x) x ↔ ∀ h : ℝ, 0 < h → ∀ᵐ y ∂Q x, escapeTime h y.1 = ⊤ := by
  constructor
  · intro hAbs h hh
    filter_upwards [hAbs] with y hy
    have hB : {t : ℝ≥0 | y.1 t ≠ y.1 0 ∧
        ∀ a b : S, y.1 0 = (a : OnePoint S) → y.1 t = (b : OnePoint S) → h < dist b a} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hne, -⟩
      exact hne (by rw [hy t, hy 0])
    unfold escapeTime
    rw [hB, Set.image_empty, sInf_empty]
  · intro hτ
    obtain ⟨-, h0⟩ := isMarkovKernel_of_isFellerFamily hQ
    have hcount : ∀ᵐ y ∂Q x, ∀ n : ℕ, escapeTime (1 / ((n : ℝ) + 1)) y.1 = ⊤ := by
      rw [ae_all_iff]
      intro n
      exact hτ (1 / ((n : ℝ) + 1)) (by positivity)
    filter_upwards [h0 x, hcount] with y hy0 hyn
    intro t
    have hball : ∀ n : ℕ, y.1 t ∈ ((↑) : S → OnePoint S) '' Metric.closedBall x (1 / ((n : ℝ) + 1)) := by
      intro n
      by_contra hnot
      have hspec := (escapeTime_spec x (h := 1 / ((n : ℝ) + 1)) (by positivity)).1 y.1 hy0
      have hmem : (t : WithTop ℝ≥0) ∈ (fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) ''
          {s : ℝ≥0 | y.1 s ∉ ((↑) : S → OnePoint S) '' Metric.closedBall x (1 / ((n : ℝ) + 1))} :=
        ⟨t, hnot, rfl⟩
      have hlt : escapeTime (1 / ((n : ℝ) + 1)) y.1 < ⊤ := by
        rw [hspec]
        exact lt_of_le_of_lt (sInf_le hmem) (WithTop.coe_lt_top t)
      rw [hyn n] at hlt
      exact lt_irrefl _ hlt
    rcases hball 0 with ⟨z, -, hz⟩
    have hyz : y.1 t = (z : OnePoint S) := hz.symm
    have hdist : dist z x = 0 := by
      apply le_antisymm ?_ dist_nonneg
      apply le_of_forall_pos_le_add
      intro ε hε
      have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) < ε :=
        hlim.eventually (Iio_mem_nhds hε)
      obtain ⟨n, hn⟩ := hev.exists
      rcases hball n with ⟨z', hz'ball, hz'⟩
      have hzz' : z = z' := by
        apply OnePoint.coe_injective
        rw [← hyz, hz']
      have hle : dist z x ≤ 1 / ((n : ℝ) + 1) := by
        simpa [hzz'] using Metric.mem_closedBall.mp hz'ball
      exact le_of_lt (by rw [zero_add]; exact lt_of_le_of_lt hle hn)
    have hzx : z = x := dist_eq_zero.mp hdist
    rw [hyz, hzx]

end AbsorbingEscapeTime

/-! ### Optionality of the escape time -/

section StoppingEscapeTime

variable {S : Type*} [MetricSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}

/-- The set of times at which the defining condition of `escapeTime` holds for a path. -/
private def escapeSet (h : ℝ) (y : FellerPath S) : Set ℝ≥0 :=
  {t : ℝ≥0 | y.1 t ≠ y.1 0 ∧
    ∀ a b : S, y.1 0 = (a : OnePoint S) → y.1 t = (b : OnePoint S) → h < dist b a}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The defining set of `escapeTime` is the set `escapeSet`. -/
private lemma escapeTime_eq_sInf_escapeSet (h : ℝ) (y : FellerPath S) :
    escapeTime h y.1 = sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' escapeSet h y) := by
  rfl

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- If `s` belongs to the defining set of `escapeTime`, then all times in some interval `(s, s + δ)`
with `δ > 0` belong to it. -/
private lemma exists_pos_of_mem_escapeSet {h : ℝ} (hh : 0 < h) {y : FellerPath S} {s : ℝ≥0}
    (hs : s ∈ escapeSet h y) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ q : ℝ≥0, s < q → q < s + δ → q ∈ escapeSet h y := by
  have hne : y.1 s ≠ y.1 0 := hs.1
  have h0ne : y.1 0 ≠ OnePoint.infty := by
    intro h0inf
    exact hne (by rw [y.2.absorbing 0 (Or.inl h0inf) s (zero_le : (0 : ℝ≥0) ≤ s), h0inf])
  obtain ⟨a, ha⟩ := (OnePoint.ne_infty_iff_exists.1 h0ne).imp fun _ ↦ Eq.symm
  by_cases hsinf : y.1 s = OnePoint.infty
  · refine ⟨1, zero_lt_one, fun q hsq _ ↦ ?_⟩
    have hqinf : y.1 q = OnePoint.infty := y.2.absorbing s (Or.inl hsinf) q hsq.le
    refine ⟨?_, ?_⟩
    · rw [hqinf, ha]
      exact OnePoint.infty_ne_coe a
    · intro a' b' _ hq'
      rw [hqinf] at hq'
      exact absurd hq' (OnePoint.infty_ne_coe b')
  · obtain ⟨b, hb⟩ := (OnePoint.ne_infty_iff_exists.1 hsinf).imp fun _ ↦ Eq.symm
    have hdist : h < dist b a := hs.2 a b ha hb
    let U : Set S := {z : S | h < dist z a}
    have hUopen : IsOpen U := isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hVopen : IsOpen (((↑) : S → OnePoint S) '' U) :=
      (OnePoint.isOpenMap_coe (X := S)) U hUopen
    have hysV : y.1 s ∈ (((↑) : S → OnePoint S) '' U) := by
      refine ⟨b, hdist, ?_⟩
      exact hb.symm
    have hcont : Tendsto y.1 (𝓝[>] s) (𝓝 (y.1 s)) := y.2.isCadlag.isRightContinuous s
    have hpre : y.1 ⁻¹' (((↑) : S → OnePoint S) '' U) ∈ 𝓝[>] s :=
      hcont (hVopen.mem_nhds hysV)
    obtain ⟨W, hWopen, hsW, hWV⟩ := mem_nhdsWithin.mp hpre
    obtain ⟨ε, hεpos, hballε⟩ := Metric.mem_nhds_iff.mp (hWopen.mem_nhds hsW)
    let δ : ℝ≥0 := ⟨ε / 2, by positivity⟩
    have hδpos : 0 < δ := NNReal.coe_pos.mp (by change (0 : ℝ) < ε / 2; positivity)
    have hδlt : (δ : ℝ) < ε := by change ε / 2 < ε; linarith
    refine ⟨δ, hδpos, fun q hsq hqδ ↦ ?_⟩
    have hqball : q ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, NNReal.dist_eq]
      have hsq' : (s : ℝ) ≤ (q : ℝ) := NNReal.coe_le_coe.mpr hsq.le
      have hqδ' : (q : ℝ) < (s : ℝ) + (δ : ℝ) := by
        have h := NNReal.coe_lt_coe.mpr hqδ
        simpa [NNReal.coe_add] using h
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hqW : q ∈ W := hballε hqball
    have hqV : y.1 q ∈ (((↑) : S → OnePoint S) '' U) := hWV ⟨hqW, hsq⟩
    obtain ⟨c, hcU, hcy⟩ := hqV
    have hcq : y.1 q = (c : OnePoint S) := hcy.symm
    refine ⟨?_, ?_⟩
    · rw [hcq, ha]
      intro hceq
      have hca : c = a := OnePoint.coe_injective hceq
      change h < dist c a at hcU
      rw [hca, dist_self] at hcU
      linarith
    · intro a' b' h0' hq'
      have ha' : a' = a := by
        apply OnePoint.coe_injective
        rw [← h0', ha]
      have hb' : b' = c := by
        apply OnePoint.coe_injective
        rw [← hq', hcq]
      rw [ha', hb']
      exact hcU

/-- The Borel set of pairs `(x 0, x q)` corresponding to `q` in the defining set of `escapeTime`. -/
private def escapePairSet (h : ℝ) : Set (OnePoint S × OnePoint S) :=
  ((fun p : S × S ↦ ((p.1 : OnePoint S), (p.2 : OnePoint S))) '' {p : S × S | h < dist p.2 p.1}) ∪
    ((((↑) : S → OnePoint S) '' Set.univ) ×ˢ {OnePoint.infty})

omit [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- On a Feller path, membership in the defining set of `escapeTime` depends on the pair
`(x 0, x q)` through the Borel set `escapePairSet`. -/
private lemma mem_escapeSet_iff_pairSet {h : ℝ} (hh : 0 < h) (y : FellerPath S) (q : ℝ≥0) :
    q ∈ escapeSet h y ↔ (y.1 0, y.1 q) ∈ escapePairSet h := by
  constructor
  · intro hq
    by_cases hqinf : y.1 q = OnePoint.infty
    · have h0ne : y.1 0 ≠ OnePoint.infty := by
        intro h0inf
        exact hq.1 (by rw [hqinf, h0inf])
      obtain ⟨a, ha⟩ := (OnePoint.ne_infty_iff_exists.1 h0ne).imp fun _ ↦ Eq.symm
      right
      exact ⟨⟨a, Set.mem_univ a, ha.symm⟩, hqinf⟩
    · have h0ne : y.1 0 ≠ OnePoint.infty := by
        intro h0inf
        have : y.1 q = OnePoint.infty := y.2.absorbing 0 (Or.inl h0inf) q (zero_le : (0 : ℝ≥0) ≤ q)
        exact hqinf this
      obtain ⟨a, ha⟩ := (OnePoint.ne_infty_iff_exists.1 h0ne).imp fun _ ↦ Eq.symm
      obtain ⟨b, hb⟩ := (OnePoint.ne_infty_iff_exists.1 hqinf).imp fun _ ↦ Eq.symm
      left
      refine ⟨(a, b), ?_, Prod.ext ha.symm hb.symm⟩
      exact hq.2 a b ha hb
  · intro hmem
    rcases hmem with hleft | hright
    · rcases hleft with ⟨⟨a, b⟩, hdist, hpair⟩
      have hpair1 : (a : OnePoint S) = y.1 0 := congrArg Prod.fst hpair
      have hpair2 : (b : OnePoint S) = y.1 q := congrArg Prod.snd hpair
      constructor
      · rw [← hpair2, ← hpair1]
        intro hba
        have hba' : b = a := OnePoint.coe_injective hba
        rw [hba'] at hdist
        simp at hdist
        linarith
      · intro a' b' h0' hq'
        have ha' : a' = a := by
          apply OnePoint.coe_injective
          rw [← h0', hpair1]
        have hb' : b' = b := by
          apply OnePoint.coe_injective
          rw [← hq', hpair2]
        rw [ha', hb']
        exact hdist
    · rcases hright with ⟨⟨a, -, ha⟩, hinf⟩
      have h0 : y.1 0 = (a : OnePoint S) := ha.symm
      have hq : y.1 q = OnePoint.infty := hinf
      constructor
      · rw [hq, h0]
        exact OnePoint.infty_ne_coe a
      · intro a' b' _ hq'
        rw [hq] at hq'
        exact absurd hq' (OnePoint.infty_ne_coe b')

/-- The set `escapePairSet` is Borel. -/
private lemma measurableSet_escapePairSet {h : ℝ} : MeasurableSet (escapePairSet (S := S) h) := by
  let _ : SecondCountableTopology (OnePoint S) :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint S
  let U : Set (S × S) := {p : S × S | h < dist p.2 p.1}
  have hUopen : IsOpen U := isOpen_lt continuous_const (continuous_snd.dist continuous_fst)
  have hmap : IsOpenMap (fun p : S × S ↦ ((p.1 : OnePoint S), (p.2 : OnePoint S))) :=
    OnePoint.isOpenMap_coe.prodMap OnePoint.isOpenMap_coe
  have hD₁meas : MeasurableSet ((fun p : S × S ↦ ((p.1 : OnePoint S), (p.2 : OnePoint S))) '' U) :=
    (hmap U hUopen).measurableSet
  have hD₂meas : MeasurableSet ((((↑) : S → OnePoint S) '' Set.univ) ×ˢ ({OnePoint.infty} : Set (OnePoint S))) := by
    refine MeasurableSet.prod ?_ ?_
    · exact ((OnePoint.isOpenMap_coe (X := S)) Set.univ isOpen_univ).measurableSet
    · exact (isClosed_singleton (x := (OnePoint.infty : OnePoint S))).measurableSet
  exact hD₁meas.union hD₂meas

/-- For `q < t`, the event `{q ∈ escapeSet}` is measurable for the Feller filtration at time `t`. -/
private lemma measurableSet_mem_escapeSet_of_lt {h : ℝ} (hh : 0 < h) {t q : ℝ≥0} (hqt : q < t) :
    MeasurableSet[fellerFiltration S t] {y : FellerPath S | q ∈ escapeSet h y} := by
  have hpair : {y : FellerPath S | q ∈ escapeSet h y} =
      (fun y : FellerPath S ↦ (y.1 0, y.1 q)) ⁻¹' escapePairSet h := by
    ext y
    exact mem_escapeSet_iff_pairSet hh y q
  rw [hpair]
  have h0 : Measurable[fellerFiltration S t] (fun y : FellerPath S ↦ y.1 0) :=
    (adapted_eval (S := S)).measurable_le (zero_le : (0 : ℝ≥0) ≤ t)
  have hq : Measurable[fellerFiltration S t] (fun y : FellerPath S ↦ y.1 q) :=
    (adapted_eval (S := S)).measurable_le (le_of_lt hqt)
  exact (measurableSet_escapePairSet (h := h)).preimage (h0.prodMk hq)

-- The unused instances are kept, so that the type is that of the main statement.
set_option linter.unusedSectionVars false in
/-- [kallenberg2021], before Lemma 17.22: for `h > 0`, `τ_h` is an optional time for the
right-continuous filtration. -/
theorem isStoppingTime_escapeTime {h : ℝ} (hh : 0 < h) :
    IsStoppingTime (fellerFiltration S) fun x ↦ escapeTime h x.1 := by
  have : (fellerFiltration S).IsRightContinuous := by
    unfold fellerFiltration Filtration.pathRightCont
    infer_instance
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t ↦ ?_
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let Dt : Set ℝ≥0 := {q : ℝ≥0 | q ∈ D ∧ q < t}
  have hDt_countable : Dt.Countable := hDc.mono fun q hq ↦ hq.1
  have hset : {y : FellerPath S | escapeTime h y.1 < (t : WithTop ℝ≥0)} =
      ⋃ q ∈ Dt, {y : FellerPath S | q ∈ escapeSet h y} := by
    ext y
    constructor
    · intro hy
      rw [Set.mem_ofPred_eq] at hy
      rw [escapeTime_eq_sInf_escapeSet] at hy
      rcases sInf_lt_iff.mp hy with ⟨u, ⟨s, hsB, hsu⟩, hut⟩
      rw [← hsu] at hut
      have hst : s < t := WithTop.coe_lt_coe.mp hut
      obtain ⟨δ, hδpos, hδB⟩ := exists_pos_of_mem_escapeSet hh hsB
      have hs_min : s < min t (s + δ) := lt_min hst (lt_add_of_pos_right s hδpos)
      obtain ⟨q, hqD, hqIoo⟩ := hDd.exists_between hs_min
      have hq_t : q < t := lt_of_lt_of_le hqIoo.2 (min_le_left _ _)
      have hq_s : s < q := hqIoo.1
      have hq_delta : q < s + δ := lt_of_lt_of_le hqIoo.2 (min_le_right _ _)
      have hqB : q ∈ escapeSet h y := hδB q hq_s hq_delta
      exact Set.mem_iUnion₂.2 ⟨q, ⟨hqD, hq_t⟩, hqB⟩
    · intro hy
      rcases Set.mem_iUnion₂.mp hy with ⟨q, hqDt, hqB⟩
      rw [Set.mem_ofPred_eq]
      rw [escapeTime_eq_sInf_escapeSet]
      exact lt_of_le_of_lt (sInf_le ⟨q, hqB, rfl⟩) (WithTop.coe_lt_coe.mpr hqDt.2)
  rw [hset]
  exact MeasurableSet.biUnion hDt_countable fun q hq ↦
    measurableSet_mem_escapeSet_of_lt hh hq.2

end StoppingEscapeTime

end Kallenberg.Internal.Feller
