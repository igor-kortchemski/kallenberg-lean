/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.RationalTimes
public import Kallenberg.LevyProcesses.Definitions

/-! # Jumps and left limits of right-continuous paths with left limits

Left limits and jumps of sums, differences and limits of paths, and uniqueness of right-continuous
paths and versions which agree on a dense set of times. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- There is no jump at time `0`. -/
theorem pathJump_zero_eq {E : Type*} [NormedAddCommGroup E] (x : ℝ≥0 → E) : pathJump x 0 = 0 := by
  rw [pathJump, leftLim_eq_of_isBot (f := x) (a := (0 : ℝ≥0)) (fun b ↦ bot_le), sub_self]

/-- The left neighbourhoods of a positive time form a nontrivial filter. -/
lemma nhdsLT_neBot_of_pos {a : ℝ≥0} (ha : 0 < a) : (𝓝[<] a).NeBot :=
  nhdsLT_neBot_of_exists_lt ⟨0, ha⟩

/-- A right-continuous path with left limits tends to its value along `𝓝[≥] a`. -/
theorem tendsto_nhdsGE_of_isCadlag {E : Type*} [TopologicalSpace E] {x : ℝ≥0 → E}
    (hx : IsCadlag x) (a : ℝ≥0) : Tendsto x (𝓝[≥] a) (𝓝 (x a)) :=
  continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous a)

/-- The left limits of a constant function are equal to the constant. -/
lemma leftLim_const {α β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [TopologicalSpace β] [T2Space β] (y : β) (t : α) :
    Function.leftLim (fun _ : α => y) t = y :=
  (continuousWithinAt_const (x := t) (s := Set.Iic t) (b := y)).leftLim_eq

/-- The left limit of a sum of paths is the sum of the left limits. -/
lemma leftLim_add_of_isCadlag {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [ContinuousAdd E] [T2Space E] {f g : ℝ≥0 → E} (hf : IsCadlag f) (hg : IsCadlag g)
    (t : ℝ≥0) : Function.leftLim (fun s => f s + g s) t = Function.leftLim f t + Function.leftLim g t := by
  rcases eq_or_neBot (𝓝[<] t) with h' | h'
  · have hf0 : Function.leftLim f t = f t := leftLim_eq_of_eq_bot f h'
    have hg0 : Function.leftLim g t = g t := leftLim_eq_of_eq_bot g h'
    have hsum0 : Function.leftLim (fun s => f s + g s) t = f t + g t :=
      leftLim_eq_of_eq_bot (fun s => f s + g s) h'
    rw [hf0, hg0, hsum0]
  · exact leftLim_eq_of_tendsto (h := h') ((hf.tendsto_nhdsLT_leftLim t).add (hg.tendsto_nhdsLT_leftLim t))

/-- The left limit of a difference of paths is the difference of the left limits. -/
lemma leftLim_sub_of_isCadlag {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [ContinuousSub E] [T2Space E] {f g : ℝ≥0 → E} (hf : IsCadlag f) (hg : IsCadlag g)
    (t : ℝ≥0) : Function.leftLim (fun s => f s - g s) t = Function.leftLim f t - Function.leftLim g t := by
  rcases eq_or_neBot (𝓝[<] t) with h' | h'
  · have hf0 : Function.leftLim f t = f t := leftLim_eq_of_eq_bot f h'
    have hg0 : Function.leftLim g t = g t := leftLim_eq_of_eq_bot g h'
    have hsum0 : Function.leftLim (fun s => f s - g s) t = f t - g t :=
      leftLim_eq_of_eq_bot (fun s => f s - g s) h'
    rw [hf0, hg0, hsum0]
  · exact leftLim_eq_of_tendsto (h := h') ((hf.tendsto_nhdsLT_leftLim t).sub (hg.tendsto_nhdsLT_leftLim t))

/-- The jumps of a sum of paths are the sums of the jumps. -/
lemma pathJump_add_of_isCadlag {E : Type*} [NormedAddCommGroup E] {x y : ℝ≥0 → E}
    (hx : IsCadlag x) (hy : IsCadlag y) (t : ℝ≥0) :
    pathJump (fun s ↦ x s + y s) t = pathJump x t + pathJump y t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [pathJump_zero_eq, add_zero]
  · have htpos : 0 < t := pos_iff_ne_zero.2 ht
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have hleft : Function.leftLim (fun s ↦ x s + y s) t =
        Function.leftLim x t + Function.leftLim y t :=
      leftLim_eq_of_tendsto
        ((hx.tendsto_nhdsLT_leftLim t).add (hy.tendsto_nhdsLT_leftLim t))
    rw [pathJump, pathJump, pathJump, hleft]
    abel

/-- The jumps of a difference of paths are the differences of the jumps. -/
lemma pathJump_sub_of_isCadlag {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [ContinuousSub E] [T2Space E] {f g : ℝ≥0 → E} (hf : IsCadlag f) (hg : IsCadlag g)
    (t : ℝ≥0) : pathJump (fun s => f s - g s) t = pathJump f t - pathJump g t := by
  rw [pathJump, pathJump, pathJump, leftLim_sub_of_isCadlag hf hg]
  abel

/-- A constant path has no jumps. -/
lemma pathJump_const {E : Type*} [AddCommGroup E] [TopologicalSpace E] [T2Space E] (c : E) (t : ℝ≥0) :
    pathJump (fun _ : ℝ≥0 => c) t = 0 := by
  simp [pathJump, leftLim_const]

/-- The jumps of the opposite of a real path are the opposites of the jumps. -/
lemma pathJump_neg_of_isCadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    pathJump (fun s => -x s) t = -pathJump x t := by
  have h0 : IsCadlag (fun _ : ℝ≥0 => (0 : ℝ)) := IsCadlag.const
  have h := pathJump_sub_of_isCadlag h0 hx t
  rw [pathJump_const] at h
  simpa using h

/-- Adding a continuous path does not change the jumps. -/
lemma pathJump_add_continuous {E : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
    [T2Space E] {b f : ℝ≥0 → E} (hb : IsCadlag b) (hf : Continuous f)
    (t : ℝ≥0) : pathJump (fun s => b s + f s) t = pathJump b t := by
  have hfc : IsCadlag f := hf.isCadlag
  have hleftf : Function.leftLim f t = f t := by
    rcases eq_or_neBot (𝓝[<] t) with h' | h'
    · exact leftLim_eq_of_eq_bot f h'
    · exact leftLim_eq_of_tendsto (h := h') hf.continuousAt.continuousWithinAt
  rw [pathJump, leftLim_add_of_isCadlag hb hfc, hleftf, add_sub_add_right_eq_sub, pathJump]

/-- A path has no jump at a time where it is continuous. -/
lemma pathJump_eq_zero_of_continuousAt {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 → E} {t : ℝ≥0}
    (hf : ContinuousAt f t) : pathJump f t = 0 := by
  rcases eq_or_neBot (𝓝[<] t) with hbot | hne
  · simp [pathJump, leftLim_eq_of_eq_bot _ hbot]
  · have hleft : Function.leftLim f t = f t :=
      leftLim_eq_of_tendsto (h := hne) hf.continuousWithinAt
    rw [pathJump, hleft, sub_self]

/-- A continuous path has no jumps. -/
lemma pathJump_eq_zero_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ≥0 → E} (hf : Continuous f) (t : ℝ≥0) : pathJump f t = 0 :=
  pathJump_eq_zero_of_continuousAt hf.continuousAt

section

variable {d : ℕ}

/-- A path has no jump at `t` if and only if its left limit at `t` is its value. -/
lemma pathJump_eq_zero_iff_leftLim_eq {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    (x : ℝ≥0 → E) (t : ℝ≥0) : pathJump x t = 0 ↔ Function.leftLim x t = x t := by
  rw [pathJump, sub_eq_zero, eq_comm]

/-- A right-continuous path with left limits and without jumps is continuous. -/
lemma continuous_of_isCadlag_of_pathJump_eq_zero {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] {x : ℝ≥0 → E}
    (hcad : IsCadlag x) (hj : ∀ t : ℝ≥0, pathJump x t = 0) : Continuous x := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hright : ContinuousWithinAt x (Set.Ioi t) t := hcad.isRightContinuous t
  have hleft : ContinuousWithinAt x (Set.Iio t) t := by
    have hlim := hcad.tendsto_nhdsLT_leftLim t
    have h' : Function.leftLim x t = x t := (pathJump_eq_zero_iff_leftLim_eq x t).1 (hj t)
    rwa [h'] at hlim
  exact continuousAt_iff_continuous_left'_right'.2 ⟨hleft, hright⟩

/-- The coordinates of the left limits of a path are the left limits of its coordinate paths. -/
lemma leftLim_apply_coord {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : IsCadlag x)
    (t : ℝ≥0) (i : Fin d) :
    (Function.leftLim x t) i = Function.leftLim (fun s ↦ x s i) t := by
  rcases eq_or_neBot (𝓝[<] t) with hbot | hne
  · rw [leftLim_eq_of_eq_bot x hbot, leftLim_eq_of_eq_bot (fun s ↦ x s i) hbot]
  · have hlim : Tendsto (fun s ↦ x s i) (𝓝[<] t) (𝓝 ((Function.leftLim x t) i)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (Function.leftLim x t)).comp
        (hx.tendsto_nhdsLT_leftLim t)
    exact (leftLim_eq_of_tendsto (h := hne) hlim).symm

/-- The coordinates of the jump of a path are the jumps of its coordinate paths. -/
theorem pathJump_apply_coord {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : IsCadlag x)
    (t : ℝ≥0) (i : Fin d) :
    pathJump x t i = pathJump (fun s ↦ x s i) t := by
  simp only [pathJump, ← leftLim_apply_coord hx]
  exact PiLp.sub_apply (fun _ : Fin d => ℝ) (x t) (Function.leftLim x t) i

/-- The path `x ∘ c - v`, for a continuous monotone time change `c`, is right-continuous with left
limits. At a time `u > 0` its jump is that of `x` at `c u` if `c` takes smaller values before `u`,
and zero if `c` is constant just before `u`. -/
theorem isCadlag_comp_sub_const_and_pathJump {E : Type*} [NormedAddCommGroup E] {x : ℝ≥0 → E} (hx : IsCadlag x)
    {c : ℝ≥0 → ℝ≥0} (hc : Continuous c) (hm : Monotone c) (v : E) :
    IsCadlag (fun u ↦ x (c u) - v) ∧ ∀ u, 0 < u →
      ((∀ w < u, c w < c u) → pathJump (fun u ↦ x (c u) - v) u = pathJump x (c u)) ∧
      ((∃ w < u, c w = c u) → pathJump (fun u ↦ x (c u) - v) u = 0) := by
  have h1 : ∀ u, (∀ w < u, c w < c u) →
      Tendsto (fun u ↦ x (c u) - v) (𝓝[<] u) (𝓝 (Function.leftLim x (c u) - v)) := by
    intro u hu
    refine Tendsto.sub_const ((hx.tendsto_nhdsLT_leftLim (c u)).comp ?_) v
    exact tendsto_nhdsWithin_iff.2 ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall hu⟩
  have h2 : ∀ u, (∃ w < u, c w = c u) → Tendsto (fun u ↦ x (c u) - v) (𝓝[<] u) (𝓝 (x (c u) - v)) := by
    rintro u ⟨w, hw, hwu⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hw] with r hr
    rw [le_antisymm (hm hr.2.le) (hwu ▸ hm hr.1.le)]
  refine ⟨⟨fun u ↦ ?_, fun u ↦ ?_⟩, fun u hu ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · refine Tendsto.sub_const ((tendsto_nhdsGE_of_isCadlag hx (c u)).comp ?_) v
    exact tendsto_nhdsWithin_iff.2 ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun r hr ↦ hm (le_of_lt hr)⟩
  · by_cases h : ∀ w < u, c w < c u
    · exact ⟨_, h1 u h⟩
    · push Not at h
      obtain ⟨w, hw, hwu⟩ := h
      exact ⟨_, h2 u ⟨w, hw, le_antisymm (hm hw.le) hwu⟩⟩
  · have := nhdsLT_neBot_of_pos hu
    rw [pathJump, leftLim_eq_of_tendsto (h1 u h), pathJump]
    abel
  · have := nhdsLT_neBot_of_pos hu
    rw [pathJump, leftLim_eq_of_tendsto (h2 u h), sub_self]

end

/-- If two paths differ by at most `c` up to time `t`, their jumps at `t` differ by at most `c + c`.
-/
lemma enorm_pathJump_sub_le {E : Type*} [NormedAddCommGroup E] {x y : ℝ≥0 → E}
    (hx : IsCadlag x) (hy : IsCadlag y) {t : ℝ≥0} {c : ℝ≥0∞} (h : ∀ u ≤ t, ‖x u - y u‖ₑ ≤ c) :
    ‖pathJump x t - pathJump y t‖ₑ ≤ c + c := by
  rcases eq_or_neBot (𝓝[<] t) with hbot | hne
  · simp [pathJump, leftLim_eq_of_eq_bot _ hbot]
  · have hl : ‖Function.leftLim x t - Function.leftLim y t‖ₑ ≤ c := by
      refine le_of_tendsto ((hx.tendsto_nhdsLT_leftLim t).sub (hy.tendsto_nhdsLT_leftLim t)).enorm ?_
      filter_upwards [self_mem_nhdsWithin] with u hu using h u (le_of_lt hu)
    have hEq : pathJump x t - pathJump y t =
        (x t - y t) - (Function.leftLim x t - Function.leftLim y t) := by
      simp only [pathJump]; abel
    rw [hEq]
    exact enorm_sub_le.trans (add_le_add (h t le_rfl) hl)

/-- The jumps at `t` converge when the paths converge uniformly up to time `t`. -/
lemma tendsto_pathJump_of_tendsto_iSup {E : Type*} [NormedAddCommGroup E]
    {x : ℕ → ℝ≥0 → E} {y : ℝ≥0 → E} (hx : ∀ n, IsCadlag (x n)) (hy : IsCadlag y) {t : ℝ≥0}
    (h : Tendsto (fun n => ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), ‖x n u - y u‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun n => pathJump (x n) t) atTop (𝓝 (pathJump y t)) := by
  rw [tendsto_iff_edist_tendsto_0]
  have h2 := h.add h
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le)
    fun n => ?_
  rw [edist_eq_enorm_sub]
  exact enorm_pathJump_sub_le (hx n) hy fun u hu =>
    le_iSup₂ (f := fun u (_ : u ≤ t) => ‖x n u - y u‖ₑ) u hu

/-- Two right-continuous paths that agree on a dense set of times agree everywhere. -/
lemma eq_of_isRightContinuous_of_dense {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : ℝ≥0 → Y} (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    {D : Set ℝ≥0} (hD : Dense D) (hfg : ∀ q ∈ D, f q = g q) (t : ℝ≥0) : f t = g t := by
  obtain ⟨u, -, hu_mem, hu_tend⟩ := hD.exists_seq_strictAnti_tendsto_of_lt (x := t) (y := t + 1) (lt_add_one t)
  have hu_within : Tendsto u atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_tend, Eventually.of_forall fun n ↦ (hu_mem n).1.1⟩
  have h1 : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f t)) :=
    (show Tendsto f (𝓝[>] t) (𝓝 (f t)) from hf t).comp hu_within
  have h2 : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (g t)) :=
    (show Tendsto g (𝓝[>] t) (𝓝 (g t)) from hg t).comp hu_within |>.congr'
      (Eventually.of_forall fun n ↦ (hfg (u n) (hu_mem n).2).symm)
  exact tendsto_nhds_unique h1 h2

/-- Two right-continuous paths that agree on `ℚ≥0` are equal. -/
lemma eq_of_isRightContinuous_of_eq_on_nnrat {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℝ≥0 → E} (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    (h : ∀ q : ℚ≥0, f (q : ℝ≥0) = g (q : ℝ≥0)) : f = g :=
  funext fun t ↦ eq_of_isRightContinuous_of_dense hf hg denseRange_nnratCast
    (by rintro _ ⟨q, rfl⟩; exact h q) t

/-- Two processes with almost surely right-continuous paths which agree almost surely at each time
are indistinguishable. -/
lemma ae_eq_of_forall_ae_eq_of_isRightContinuous {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace E] [T2Space E] {M N : ℝ≥0 → Ω → E}
    (hM : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hN : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω)
    (h : ∀ t, M t =ᵐ[P] N t) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  filter_upwards [hM, hN, ae_all_iff.2 fun q : ℚ≥0 ↦ h (q : ℝ≥0)] with ω h1 h2 h3
  exact congrFun (eq_of_isRightContinuous_of_eq_on_nnrat h1 h2 h3)

/-- Two versions of a process whose paths are almost surely right-continuous with left limits are
indistinguishable. -/
lemma ae_eq_of_isVersion_of_isCadlag {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [TopologicalSpace E] [T2Space E] {X X' : ℝ≥0 → Ω → E} (hversion : IsVersion P X X')
    (hX : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hX' : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X' t ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω :=
  ae_eq_of_forall_ae_eq_of_isRightContinuous (hX.mono fun _ h ↦ h.isRightContinuous)
    (hX'.mono fun _ h ↦ h.isRightContinuous) hversion

/-- A process with almost everywhere measurable slices and almost surely right-continuous paths with
left limits admits a measurable modification with right-continuous paths with left limits. -/
lemma exists_measurable_eq_of_aemeasurable_isCadlag {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [T2Space E] [Zero E] [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    {Y : ℝ≥0 → Ω → E} (hYm : ∀ t, AEMeasurable (Y t) P)
    (hYc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) :
    ∃ Z : ℝ≥0 → Ω → E, (∀ t, Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω := by
  classical
  let Yq : ℚ≥0 → Ω → E := fun q ↦ (hYm (q : ℝ≥0)).mk (Y (q : ℝ≥0))
  have hYq_meas : ∀ q : ℚ≥0, Measurable (Yq q) := fun q ↦ (hYm (q : ℝ≥0)).measurable_mk
  have hYq_ae : ∀ q : ℚ≥0, Y (q : ℝ≥0) =ᵐ[P] Yq q := fun q ↦ (hYm (q : ℝ≥0)).ae_eq_mk
  let Nbad : Set Ω := (⋃ q : ℚ≥0, toMeasurable P {ω | Y (q : ℝ≥0) ω ≠ Yq q ω}) ∪
    toMeasurable P {ω | ¬ IsCadlag fun t ↦ Y t ω}
  have hNbad_meas : MeasurableSet Nbad := by
    refine (MeasurableSet.iUnion fun q ↦ measurableSet_toMeasurable P _).union
      (measurableSet_toMeasurable P _)
  have hNbad_zero : P Nbad = 0 := by
    have h1 : ∀ q : ℚ≥0, P (toMeasurable P {ω | Y (q : ℝ≥0) ω ≠ Yq q ω}) = 0 := by
      intro q
      rw [measure_toMeasurable]
      exact ae_iff.1 (hYq_ae q)
    have h2 : P (toMeasurable P {ω | ¬ IsCadlag fun t ↦ Y t ω}) = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.1 hYc
    rw [measure_union_null (measure_iUnion_null h1) h2]
  have hNbad_sub : ∀ ω, ω ∉ Nbad → (∀ q : ℚ≥0, Y (q : ℝ≥0) ω = Yq q ω) ∧
      IsCadlag fun t ↦ Y t ω := by
    intro ω hω
    constructor
    · intro q
      have hmem : ω ∉ toMeasurable P {ω | Y (q : ℝ≥0) ω ≠ Yq q ω} := by
        intro hmem
        exact hω (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨q, hmem⟩))
      by_contra hne
      exact hmem (subset_toMeasurable P _ hne)
    · have hmem : ω ∉ toMeasurable P {ω | ¬ IsCadlag fun t ↦ Y t ω} := fun hmem ↦
        hω (Set.mem_union_right _ hmem)
      by_contra hnot
      exact hmem (subset_toMeasurable P _ hnot)
  have hq_exists : ∀ (t : ℝ≥0) (n : ℕ), ∃ q : ℚ≥0,
      (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) := by
    intro t n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) by linarith)
    have hq0 : (0 : ℚ) ≤ q := by
      have hq0R : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt (show (0 : ℝ) ≤ (t : ℝ) from t.2) hq1)
      exact_mod_cast hq0R
    refine ⟨q.toNNRat, ?_, ?_⟩
    · have hcoe : ((q.toNNRat : ℚ≥0) : ℝ) = (q : ℝ) := by
        exact_mod_cast Rat.coe_toNNRat q hq0
      rwa [hcoe]
    · have hcoe : ((q.toNNRat : ℚ≥0) : ℝ) = (q : ℝ) := by
        exact_mod_cast Rat.coe_toNNRat q hq0
      rwa [hcoe]
  let Qseq : ℝ≥0 → ℕ → ℚ≥0 := fun t n ↦ Classical.choose (hq_exists t n)
  have hQseq : ∀ (t : ℝ≥0) (n : ℕ),
      (t : ℝ) < (Qseq t n : ℝ) ∧ (Qseq t n : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) :=
    fun t n ↦ Classical.choose_spec (hq_exists t n)
  have hQseq_tendsto : ∀ t : ℝ≥0, Tendsto (fun n => (Qseq t n : ℝ≥0)) atTop (𝓝 t) := by
    intro t
    rw [← NNReal.tendsto_coe]
    have hb : Tendsto (fun n : ℕ => (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
      have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using tendsto_const_nhds.add hzero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun n => ?_) (fun n => ?_)
    · exact_mod_cast le_of_lt (hQseq t n).1
    · exact_mod_cast le_of_lt (hQseq t n).2
  have hQseq_gt : ∀ (t : ℝ≥0) (n : ℕ), t < (Qseq t n : ℝ≥0) := by
    intro t n
    exact NNReal.coe_lt_coe.mp (hQseq t n).1
  let Z : ℝ≥0 → Ω → E := fun t ω ↦
    if ω ∈ Nbad then 0
    else if h : ∃ l : E, Tendsto (fun n => Yq (Qseq t n) ω) atTop (𝓝 l) then h.choose else 0
  have hZoff : ∀ t ω, ω ∉ Nbad → Z t ω = Y t ω := by
    intro t ω hω
    have hlim : Tendsto (fun n => Yq (Qseq t n) ω) atTop (𝓝 (Y t ω)) := by
      have hleft : Tendsto (fun n => Y (Qseq t n : ℝ≥0) ω) atTop (𝓝 (Y t ω)) := by
        have hwithin : Tendsto (fun n => (Qseq t n : ℝ≥0)) atTop (𝓝[>] t) := by
          refine tendsto_nhdsWithin_iff.2 ⟨hQseq_tendsto t, .of_forall ?_⟩
          intro n; exact Set.mem_Ioi.2 (hQseq_gt t n)
        exact ((hNbad_sub ω hω).2.isRightContinuous t).tendsto.comp hwithin
      refine hleft.congr fun n => ?_
      exact (hNbad_sub ω hω).1 (Qseq t n)
    have hex : ∃ l : E, Tendsto (fun n => Yq (Qseq t n) ω) atTop (𝓝 l) := ⟨Y t ω, hlim⟩
    simp only [Z, hω, ite_false]
    rw [dite_eq_left hex]
    exact tendsto_nhds_unique hex.choose_spec hlim
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro t
    have hfn_meas : ∀ n, Measurable (fun ω => Nbadᶜ.indicator (Yq (Qseq t n)) ω) := by
      intro n
      exact (hYq_meas (Qseq t n)).indicator hNbad_meas.compl
    have hlim : Tendsto (fun n => fun ω => Nbadᶜ.indicator (Yq (Qseq t n)) ω) atTop (𝓝 (Z t)) := by
      refine tendsto_pi_nhds.2 fun ω => ?_
      by_cases hω : ω ∈ Nbad
      · have h0 : ∀ n, Nbadᶜ.indicator (Yq (Qseq t n)) ω = 0 :=
          fun n => Set.indicator_of_notMem (show ω ∉ Nbadᶜ from by simp [hω]) _
        simp only [h0, Z, hω, ite_true]
        exact tendsto_const_nhds
      · have hlimω : Tendsto (fun n => Yq (Qseq t n) ω) atTop (𝓝 (Y t ω)) := by
          have hwithin : Tendsto (fun n => (Qseq t n : ℝ≥0)) atTop (𝓝[>] t) := by
            refine tendsto_nhdsWithin_iff.2 ⟨hQseq_tendsto t, .of_forall ?_⟩
            intro n; exact Set.mem_Ioi.2 (hQseq_gt t n)
          have hleft : Tendsto (fun n => Y (Qseq t n : ℝ≥0) ω) atTop (𝓝 (Y t ω)) :=
            ((hNbad_sub ω hω).2.isRightContinuous t).tendsto.comp hwithin
          exact hleft.congr fun n => (hNbad_sub ω hω).1 (Qseq t n)
        have h0 : ∀ n, Nbadᶜ.indicator (Yq (Qseq t n)) ω = Yq (Qseq t n) ω :=
          fun n => Set.indicator_of_mem (show ω ∈ Nbadᶜ from by simp [hω]) _
        simp_rw [h0]
        rw [hZoff t ω hω]
        exact hlimω
    exact measurable_of_tendsto_metrizable hfn_meas hlim
  · intro ω
    by_cases hω : ω ∈ Nbad
    · have : (fun t : ℝ≥0 => Z t ω) = fun _ => 0 := funext fun t => by simp [Z, hω]
      rw [this]
      exact IsCadlag.const
    · have : (fun t : ℝ≥0 => Z t ω) = fun t => Y t ω := funext fun t => hZoff t ω hω
      rw [this]
      exact (hNbad_sub ω hω).2
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hNbad_zero] with ω hω t
    exact hZoff t ω hω

/-- A path of pure jump type is right-continuous with left limits. -/
theorem isCadlag_of_isPureJumpPath {E : Type*} [TopologicalSpace E] {y : ℝ≥0 → E} (hy : IsPureJumpPath y) :
    IsCadlag y where
  isRightContinuous t := tendsto_const_nhds.congr' ((hy.eventually_right t).mono fun _ h ↦ h.symm)
  tendsto_nhdsLT t := by
    obtain ⟨a, ha⟩ := hy.eventually_left t
    exact ⟨a, tendsto_const_nhds.congr' (ha.mono fun _ h ↦ h.symm)⟩

end Kallenberg.Internal.LevyProcesses
