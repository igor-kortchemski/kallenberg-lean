/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.PathMeasurability
public import Kallenberg.Internal.Feller.StrongMarkovProperty
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results ([kallenberg2021], 17.19: optional projection)

Lemmas for the proofs of the statements of `Kallenberg.Feller.StrongMarkov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-! ### The inverse of a nondecreasing path -/

/-- Used for [kallenberg2021], Corollary 17.19: the right-continuous inverse
`γ_s = inf {t ≥ 0 ; y_{t+} - y_{0+} > s}` of a nondecreasing path `y`, equal to `⊤` if there is no
such `t`. -/
noncomputable def pathInverse (y : ℝ≥0 → ℝ) (s : ℝ≥0) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | (s : ℝ) < Function.rightLim y t - Function.rightLim y 0})

/-- The inverse `γ_s` is less than `a` iff the increment of the path over `[0, q]` exceeds `s` for
some `q < a` in a fixed countable dense set. -/
theorem pathInverse_lt_iff {y : ℝ≥0 → ℝ} (hy : Monotone y) (s : ℝ≥0) (a : WithTop ℝ≥0) :
    pathInverse y s < a ↔ ∃ n : ℕ, (TopologicalSpace.denseSeq ℝ≥0 n : WithTop ℝ≥0) < a ∧
      (s : ℝ) < Function.rightLim y (TopologicalSpace.denseSeq ℝ≥0 n) - Function.rightLim y 0 := by
  rw [pathInverse, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hta⟩
    obtain ⟨b, htb, hba⟩ : ∃ b : ℝ≥0, t < b ∧ (b : WithTop ℝ≥0) ≤ a := by
      cases a with
      | top => exact ⟨t + 1, lt_add_of_pos_right t one_pos, le_top⟩
      | coe b => exact ⟨b, WithTop.coe_lt_coe.1 hta, le_rfl⟩
    obtain ⟨_, ⟨n, rfl⟩, h1, h2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between htb
    have ht' : (s : ℝ) < Function.rightLim y t - Function.rightLim y 0 := ht
    refine ⟨n, (WithTop.coe_lt_coe.2 h2).trans_le hba, ht'.trans_le ?_⟩
    exact sub_le_sub_right (hy.rightLim h1.le) _
  · rintro ⟨n, h1, h2⟩
    exact ⟨_, ⟨_, h2, rfl⟩, h1⟩

/-- If the increment of the path over `[0, t]` exceeds `s`, then `γ_s ≤ t`. -/
private lemma pathInverse_le {y : ℝ≥0 → ℝ} {s t : ℝ≥0} (h : (s : ℝ) < Function.rightLim y t - Function.rightLim y 0) :
    pathInverse y s ≤ t :=
  sInf_le ⟨t, h, rfl⟩

/-- If `γ_s ≤ t`, then the increment of the path over `[0, t]` is at least `s`. -/
private lemma le_of_pathInverse_le {y : ℝ≥0 → ℝ} (hy : Monotone y) {s t : ℝ≥0} (h : pathInverse y s ≤ t) :
    (s : ℝ) ≤ Function.rightLim y t - Function.rightLim y 0 := by
  have hlim : Tendsto (fun u ↦ hy.stieltjesFunction u - Function.rightLim y 0) (𝓝[>] t)
      (𝓝 (hy.stieltjesFunction t - Function.rightLim y 0)) :=
    ((hy.stieltjesFunction.right_continuous t).mono Set.Ioi_subset_Ici_self).tendsto.sub_const _
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
  obtain ⟨_, ⟨r, hr, rfl⟩, hru⟩ := sInf_lt_iff.1 (h.trans_lt (WithTop.coe_lt_coe.2 (Set.mem_Ioi.1 hu)))
  have hr' : (s : ℝ) < Function.rightLim y r - Function.rightLim y 0 := hr
  exact hr'.le.trans (sub_le_sub_right (hy.rightLim (WithTop.coe_lt_coe.1 hru).le) _)

/-- The right limits of a process with nondecreasing paths are measurable for every σ-field which
contains the process just after. -/
private lemma measurable_rightLim {Ω : Type*} {m : MeasurableSpace Ω} {Y : ℝ≥0 → Ω → ℝ} (hmono : ∀ x, Monotone fun t ↦ Y t x)
    {q t : ℝ≥0} (hqt : q < t) (hY : ∀ u ≤ t, Measurable (Y u)) : Measurable fun x ↦ Function.rightLim (fun t ↦ Y t x) q := by
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hqt
  refine measurable_of_tendsto_metrizable (fun n ↦ hY (u n) (hu n).2.le) (tendsto_pi_nhds.2 fun x ↦ ?_)
  exact ((hmono x).tendsto_rightLim q).comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n ↦ (hu n).1⟩)

/-- For a measurable process with nondecreasing paths, the inverse `γ_s` is measurable in the pair
of `s` and the point of the space. -/
theorem measurable_pathInverse {Ω : Type*} {m : MeasurableSpace Ω} {Y : ℝ≥0 → Ω → ℝ} (hmono : ∀ x, Monotone fun t ↦ Y t x)
    (hY : ∀ t, Measurable (Y t)) : Measurable fun p : ℝ≥0 × Ω ↦ pathInverse (fun t ↦ Y t p.2) p.1 := by
  refine measurable_of_Iio fun a ↦ ?_
  have h : (fun p : ℝ≥0 × Ω ↦ pathInverse (fun t ↦ Y t p.2) p.1) ⁻¹' Set.Iio a =
      ⋃ (n : ℕ) (_ : (TopologicalSpace.denseSeq ℝ≥0 n : WithTop ℝ≥0) < a), {p : ℝ≥0 × Ω | (p.1 : ℝ) <
        Function.rightLim (fun t ↦ Y t p.2) (TopologicalSpace.denseSeq ℝ≥0 n) - Function.rightLim (fun t ↦ Y t p.2) 0} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iio, pathInverse_lt_iff (hmono p.2), Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  rw [h]
  have hr (q : ℝ≥0) : Measurable fun p : ℝ≥0 × Ω ↦ Function.rightLim (fun t ↦ Y t p.2) q :=
    (measurable_rightLim hmono (lt_add_of_pos_right q one_pos) fun u _ ↦ hY u).comp measurable_snd
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_lt (NNReal.continuous_coe.measurable.comp measurable_fst) ((hr _).sub (hr 0))

/-- The inverse of a fixed nondecreasing path is measurable. -/
private lemma measurable_pathInverse_path {y : ℝ≥0 → ℝ} (hy : Monotone y) : Measurable (pathInverse y) :=
  (measurable_pathInverse (Ω := Unit) (m := ⊤) (Y := fun t _ ↦ y t) (fun _ ↦ hy) fun _ ↦ measurable_const).comp
    (measurable_id.prodMk (measurable_const (a := ())))

/-- Step for [kallenberg2021], Corollary 17.19: for a nondecreasing process adapted to a
right-continuous filtration, the inverse `γ_s` is an optional time for every `s`. -/
theorem isStoppingTime_pathInverse {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {Y : ℝ≥0 → Ω → ℝ} (hY : Adapted 𝓕 Y) (hmono : ∀ x, Monotone fun t ↦ Y t x) (s : ℝ≥0) :
    IsStoppingTime 𝓕 fun x ↦ pathInverse (fun t ↦ Y t x) s := by
  have hw : IsWeaklyOptional 𝓕 fun x ↦ pathInverse (fun t ↦ Y t x) s := fun t ht ↦ by
    have h : {x | pathInverse (fun t ↦ Y t x) s < t} =
        ⋃ (n : ℕ) (_ : TopologicalSpace.denseSeq ℝ≥0 n < t), {x | (s : ℝ) <
          Function.rightLim (fun t ↦ Y t x) (TopologicalSpace.denseSeq ℝ≥0 n) - Function.rightLim (fun t ↦ Y t x) 0} := by
      ext x
      simp only [pathInverse_lt_iff (hmono x), WithTop.coe_lt_coe, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    rw [h]
    have hr {q : ℝ≥0} (hq : q < t) : Measurable[𝓕 t] fun x ↦ Function.rightLim (fun t ↦ Y t x) q :=
      measurable_rightLim (m := 𝓕 t) hmono hq fun u hu ↦ (hY u).mono (𝓕.mono hu) le_rfl
    exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun hn ↦
      ((hr hn).sub (hr ht)) (measurableSet_Ioi (a := (s : ℝ)))
  have h := Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hw
  rwa [Filtration.IsRightContinuous.eq] at h

/-! ### The time change -/

/-- The Lebesgue measure of `[0, a]` and of `[0, a)`. -/
private lemma lebesgueNNReal_Iio_and_Iic (a : ℝ≥0) : lebesgueNNReal (Set.Iio a) = a ∧ lebesgueNNReal (Set.Iic a) = a := by
  have h1 : lebesgueNNReal (Set.Iio a) = a := by
    have h := Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico 0 a
    rwa [← bot_eq_zero, Set.Ico_bot, bot_eq_zero, ENNReal.coe_zero, tsub_zero] at h
  refine ⟨h1, ?_⟩
  rw [← Set.Iio_union_right, measure_union (by simp) (measurableSet_singleton a), h1,
    Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton, add_zero]

/-- The measure of a nondecreasing path gives to `[0, t]` the increment `y_{t+} - y_{0+}`. -/
private lemma pathMeasure_Iic {y : ℝ≥0 → ℝ} (hy : Monotone y) (t : ℝ≥0) :
    pathMeasure y (Set.Iic t) = ENNReal.ofReal (Function.rightLim y t - Function.rightLim y 0) := by
  rw [pathMeasure, dite_eq_left hy, ← Set.Icc_bot, StieltjesFunction.measure_Icc, leftLim_eq_of_isBot isBot_bot]
  rfl

/-- The measure of a nondecreasing path is the image of Lebesgue measure by the inverse of the path,
where it is finite. -/
theorem pathMeasure_eq_map {y : ℝ≥0 → ℝ} (hy : Monotone y) :
    pathMeasure y = (lebesgueNNReal.restrict {s | pathInverse y s ≠ ⊤}).map fun s ↦ (pathInverse y s).untopD 0 := by
  have hγ := measurable_pathInverse_path hy
  have key (t : ℝ≥0) : pathMeasure y (Set.Iic t) =
      ((lebesgueNNReal.restrict {s | pathInverse y s ≠ ⊤}).map fun s ↦ (pathInverse y s).untopD 0) (Set.Iic t) := by
    have hset : (fun s ↦ (pathInverse y s).untopD 0) ⁻¹' Set.Iic t ∩ {s | pathInverse y s ≠ ⊤} = {s | pathInverse y s ≤ t} := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      cases h : pathInverse y s with
      | top => exact ⟨fun h ↦ absurd rfl h.2, fun h ↦ absurd h (WithTop.not_top_le_coe t)⟩
      | coe r => exact ⟨fun h ↦ WithTop.coe_le_coe.2 h.1, fun h ↦ ⟨WithTop.coe_le_coe.1 h, WithTop.coe_ne_top⟩⟩
    have h0 : 0 ≤ Function.rightLim y t - Function.rightLim y 0 := sub_nonneg.2 (hy.rightLim zero_le)
    rw [pathMeasure_Iic hy, Measure.map_apply (hγ.untopD 0) measurableSet_Iic,
      Measure.restrict_apply (hγ.untopD 0 measurableSet_Iic), hset]
    obtain ⟨h1, h2⟩ := lebesgueNNReal_Iio_and_Iic (Function.rightLim y t - Function.rightLim y 0).toNNReal
    refine le_antisymm (h1.symm.trans_le (measure_mono fun s hs ↦ ?_)) ((measure_mono fun s hs ↦ ?_).trans_eq h2)
    · exact pathInverse_le (Real.lt_toNNReal_iff_coe_lt.1 hs)
    · exact NNReal.le_toNNReal_of_coe_le (le_of_pathInverse_le hy hs)
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Iic) (fun n : ℕ ↦ Set.Iic (n : ℝ≥0)) ?_ isPiSystem_Iic ?_
    (fun n ↦ ⟨_, rfl⟩) (fun n ↦ ?_) ?_
  · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Iic]
  · exact Set.eq_univ_of_forall fun t ↦ Set.mem_iUnion.2 (exists_nat_ge t)
  · rw [pathMeasure_Iic hy]
    exact ENNReal.ofReal_ne_top
  · rintro _ ⟨t, rfl⟩
    exact key t

/-- Step for [kallenberg2021], Corollary 17.19: the integral of `g ≥ 0` for the measure of a
nondecreasing path `y` is the Lebesgue integral of `g (γ_s)` over all `s ≥ 0` with `γ_s < ∞`, where
`γ` is the right-continuous inverse of `y`. The path need not be right-continuous. -/
theorem lintegral_pathMeasure_eq {y : ℝ≥0 → ℝ} (hy : Monotone y) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂pathMeasure y =
      ∫⁻ s, {s | pathInverse y s ≠ ⊤}.indicator (fun s ↦ g ((pathInverse y s).untopD 0)) s ∂lebesgueNNReal := by
  have hγ := measurable_pathInverse_path hy
  have hE : MeasurableSet {s | pathInverse y s ≠ ⊤} := hγ (measurableSet_singleton ⊤).compl
  rw [pathMeasure_eq_map hy, lintegral_map hg (hγ.untopD 0), lintegral_indicator hE]

/-! ### Optional projection -/

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- The integrands of 17.19 are measurable in the pair of the time and the path:
`(t, x) ↦ E_{X_t} ξ` and `(t, x) ↦ ξ ∘ θ_t`. In particular both are Borel functions of `t` along
each path. -/
theorem measurable_lintegral_eval_and_comp_shift (hQ : IsFellerFamily T Q) {ξ : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ) :
    (Measurable fun p : ℝ≥0 × FellerPath S ↦ ∫⁻ y, ξ y ∂Q (p.2.1 p.1)) ∧
      Measurable fun p : ℝ≥0 × FellerPath S ↦ ξ (p.2.shift p.1) := by
  have _ := hQ
  exact ⟨hξ.lintegral_kernel.comp measurable_eval_and_fellerShift.1, hξ.comp measurable_eval_and_fellerShift.2⟩

/-- Step for [kallenberg2021], Corollary 17.19: for an optional time `τ` and an event `A` of `𝓕_τ`,
the integrals of `ξ ∘ θ_τ` and of `E_{X_τ} ξ` over `A ∩ {τ < ∞}` are equal, in `[0, ∞]`. -/
theorem setLIntegral_eval_eq_comp_fellerShift (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {τ : FellerPath S → WithTop ℝ≥0} (hτ : IsStoppingTime (fellerFiltration S) τ) {ξ : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ)
    {A : Set (FellerPath S)} (hA : MeasurableSet[hτ.ambientSpace] A) :
    ∫⁻ x in A ∩ {x | τ x ≠ ⊤}, ∫⁻ y, ξ y ∂Q (x.1 ((τ x).untopD 0)) ∂ν.bind Q =
      ∫⁻ x in A ∩ {x | τ x ≠ ⊤}, ξ (x.shift ((τ x).untopD 0)) ∂ν.bind Q := by
  have hP := (isFellerProcess_canonical hQ ν).1
  have hG : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (FellerPath S)) := fun _ h ↦ h.1
  have hs : MeasurableSet[hτ.ambientSpace] (A ∩ {x | τ x ≠ ⊤}) :=
    MeasurableSet.inter hA (measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl)
  have hσ (x : FellerPath S) (hx : τ x ≠ ⊤) : τ x = ((τ x).untopD 0 : ℝ≥0) := by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hx
    rw [← hr]
    rfl
  have h := condLExp_comp_fellerShift_ae_eq hQ ν hτ hσ hξ
  calc ∫⁻ x in A ∩ {x | τ x ≠ ⊤}, ∫⁻ y, ξ y ∂Q (x.1 ((τ x).untopD 0)) ∂ν.bind Q
      = ∫⁻ x in A ∩ {x | τ x ≠ ⊤}, ((ν.bind Q)⁻[{x | τ x ≠ ⊤}.indicator fun x ↦ ξ (x.shift ((τ x).untopD 0)) |
          hτ.ambientSpace]) x ∂ν.bind Q :=
        setLIntegral_congr_fun_ae (hG _ hs) (h.mono fun x hx hxA ↦ (hx hxA.2).symm)
    _ = ∫⁻ x in A ∩ {x | τ x ≠ ⊤}, ({x | τ x ≠ ⊤}.indicator fun x ↦ ξ (x.shift ((τ x).untopD 0))) x ∂ν.bind Q :=
        setLIntegral_condLExp hG _ _ hs
    _ = _ := setLIntegral_congr_fun (hG _ hs) fun x hx ↦ Set.indicator_of_mem (show x ∈ {x | τ x ≠ ⊤} from hx.2) _

/-- Integration along the measure of a nondecreasing process, then over the space, is integration at
the optional times `γ_s`, then over `s`. -/
private lemma lintegral_lintegral_pathMeasure {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [SFinite P] {Y : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ x, Monotone fun t ↦ Y t x) (hY : ∀ t, Measurable (Y t)) {h : ℝ≥0 × Ω → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, ∫⁻ t, h (t, x) ∂pathMeasure (fun t ↦ Y t x) ∂P =
      ∫⁻ s, ∫⁻ x in {x | pathInverse (fun t ↦ Y t x) s ≠ ⊤}, h ((pathInverse (fun t ↦ Y t x) s).untopD 0, x) ∂P
        ∂lebesgueNNReal := by
  have hσ := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hγ := measurable_pathInverse hmono hY
  have hE : MeasurableSet {p : ℝ≥0 × Ω | pathInverse (fun t ↦ Y t p.2) p.1 ≠ ⊤} := hγ (measurableSet_singleton ⊤).compl
  have hF : Measurable ({p : ℝ≥0 × Ω | pathInverse (fun t ↦ Y t p.2) p.1 ≠ ⊤}.indicator
      fun p ↦ h ((pathInverse (fun t ↦ Y t p.2) p.1).untopD 0, p.2)) :=
    (hh.comp ((hγ.untopD 0).prodMk measurable_snd)).indicator hE
  calc ∫⁻ x, ∫⁻ t, h (t, x) ∂pathMeasure (fun t ↦ Y t x) ∂P
      = ∫⁻ x, ∫⁻ s, ({p : ℝ≥0 × Ω | pathInverse (fun t ↦ Y t p.2) p.1 ≠ ⊤}.indicator
          fun p ↦ h ((pathInverse (fun t ↦ Y t p.2) p.1).untopD 0, p.2)) (s, x) ∂lebesgueNNReal ∂P :=
        lintegral_congr fun x ↦ lintegral_pathMeasure_eq (hmono x) (hh.comp (measurable_id.prodMk measurable_const))
    _ = ∫⁻ s, ∫⁻ x, ({p : ℝ≥0 × Ω | pathInverse (fun t ↦ Y t p.2) p.1 ≠ ⊤}.indicator
          fun p ↦ h ((pathInverse (fun t ↦ Y t p.2) p.1).untopD 0, p.2)) (s, x) ∂P ∂lebesgueNNReal :=
        lintegral_lintegral_swap (hF.comp measurable_swap).aemeasurable
    _ = _ := lintegral_congr fun s ↦ lintegral_indicator (measurable_prodMk_left hE) _

/-- [kallenberg2021], Corollary 17.19: let `Y` be a nondecreasing process, adapted to the
right-continuous filtration of the canonical Feller process, and `ξ ≥ 0` a random variable. Then
`E ∫ (E_{X_t} ξ) dY_t = E ∫ (ξ ∘ θ_t) dY_t`, in `[0, ∞]`, under `P_ν` for every initial law `ν`; the
book takes `ν = δ_x`. `Y` need not be right-continuous: `pathMeasure` is the measure of the
right-continuous path `t ↦ Y_{t+}`, with mass `Y_{t+} - Y_{s+}` on `(s, t]`, and no mass at time
`0`. -/
theorem lintegral_optionalProjection (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {Y : ℝ≥0 → FellerPath S → ℝ} (hY : Adapted (fellerFiltration S) Y) (hmono : ∀ x, Monotone fun t ↦ Y t x)
    {ξ : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ) :
    ∫⁻ x, ∫⁻ t, ∫⁻ y, ξ y ∂Q (x.1 t) ∂pathMeasure (fun t ↦ Y t x) ∂ν.bind Q =
      ∫⁻ x, ∫⁻ t, ξ (x.shift t) ∂pathMeasure (fun t ↦ Y t x) ∂ν.bind Q := by
  have hP := (isFellerProcess_canonical hQ ν).1
  obtain ⟨h1, h2⟩ := measurable_lintegral_eval_and_comp_shift hQ hξ
  have hYm (t : ℝ≥0) : Measurable (Y t) := (hY t).mono ((fellerFiltration S).le t) le_rfl
  have hrc : (fellerFiltration S).IsRightContinuous := by
    unfold fellerFiltration Filtration.pathRightCont
    infer_instance
  refine (lintegral_lintegral_pathMeasure _ hmono hYm h1).trans
    (Eq.trans (lintegral_congr fun s ↦ ?_) (lintegral_lintegral_pathMeasure _ hmono hYm h2).symm)
  have h := setLIntegral_eval_eq_comp_fellerShift hQ ν (isStoppingTime_pathInverse hY hmono s) hξ MeasurableSet.univ
  simpa only [Set.univ_inter] using h

/-- The Markov property at time `0`, integrated against an `𝓕_0`-measurable variable `η ≥ 0`. -/
theorem lintegral_mul_eval_zero_eq (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {η : FellerPath S → ℝ≥0∞} (hη : Measurable[fellerFiltration S 0] η) {ξ : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ) :
    ∫⁻ x, η x * ∫⁻ y, ξ y ∂Q (x.1 0) ∂ν.bind Q = ∫⁻ x, η x * ξ (x.shift 0) ∂ν.bind Q := by
  have hle := (fellerFiltration S).le 0
  have hf : Measurable fun x : FellerPath S ↦ ∫⁻ y, ξ y ∂Q (x.1 0) :=
    (measurable_lintegral_eval_and_comp_shift hQ hξ).1.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable fun x : FellerPath S ↦ ξ (x.shift 0) :=
    (measurable_lintegral_eval_and_comp_shift hQ hξ).2.comp (measurable_const.prodMk measurable_id)
  have h0 : IsStoppingTime (fellerFiltration S) fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const _ _
  have htrim : ((ν.bind Q).withDensity fun x ↦ ∫⁻ y, ξ y ∂Q (x.1 0)).trim hle =
      ((ν.bind Q).withDensity fun x ↦ ξ (x.shift 0)).trim hle := by
    refine @Measure.ext _ (fellerFiltration S 0) _ _ fun A hA ↦ ?_
    have hA0 : MeasurableSet[h0.ambientSpace] A :=
      ⟨hle _ hA, fun t ↦ MeasurableSet.inter ((fellerFiltration S).mono zero_le _ hA) (h0 t)⟩
    rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA, withDensity_apply _ (hle _ hA), withDensity_apply _ (hle _ hA)]
    have h := setLIntegral_eval_eq_comp_fellerShift hQ ν h0 hξ hA0
    simpa using h
  have h := congrArg (fun m ↦ @lintegral _ (fellerFiltration S 0) m η) htrim
  rw [lintegral_trim hle hη, lintegral_trim hle hη, lintegral_withDensity_eq_lintegral_mul _ hf (hη.mono hle le_rfl),
    lintegral_withDensity_eq_lintegral_mul _ hg (hη.mono hle le_rfl)] at h
  simpa only [Pi.mul_apply, mul_comm] using h

/-- [kallenberg2021], Corollary 17.19, with a mass `η` at time `0`, for an `𝓕_0`-measurable `η ≥ 0`.
For example `η = Y_0`, if `Y ≥ 0` is seen as starting from `0` just before time `0`, or
`η = Y_{0+} - Y_0`. -/
theorem lintegral_optionalProjection_atom (hQ : IsFellerFamily T Q) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν]
    {Y : ℝ≥0 → FellerPath S → ℝ} (hY : Adapted (fellerFiltration S) Y) (hmono : ∀ x, Monotone fun t ↦ Y t x)
    {η : FellerPath S → ℝ≥0∞} (hη : Measurable[fellerFiltration S 0] η) {ξ : FellerPath S → ℝ≥0∞} (hξ : Measurable ξ) :
    ∫⁻ x, ∫⁻ t, ∫⁻ y, ξ y ∂Q (x.1 t) ∂(pathMeasure (fun t ↦ Y t x) + η x • Measure.dirac 0) ∂ν.bind Q =
      ∫⁻ x, ∫⁻ t, ξ (x.shift t) ∂(pathMeasure (fun t ↦ Y t x) + η x • Measure.dirac 0) ∂ν.bind Q := by
  obtain ⟨h1, h2⟩ := measurable_lintegral_eval_and_comp_shift hQ hξ
  have hηm : Measurable η := hη.mono ((fellerFiltration S).le 0) le_rfl
  have h0 : Measurable fun x : FellerPath S ↦ ((0 : ℝ≥0), x) := measurable_const.prodMk measurable_id
  have h3 : Measurable fun x : FellerPath S ↦ η x * ∫⁻ y, ξ y ∂Q (x.1 0) := hηm.mul (h1.comp h0)
  have h4 : Measurable fun x : FellerPath S ↦ η x * ξ (x.shift 0) := hηm.mul (h2.comp h0)
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [lintegral_add_right _ h3, lintegral_add_right _ h4, lintegral_optionalProjection hQ ν hY hmono hξ,
    lintegral_mul_eval_zero_eq hQ ν hη hξ]

end Kallenberg.Internal.Feller
