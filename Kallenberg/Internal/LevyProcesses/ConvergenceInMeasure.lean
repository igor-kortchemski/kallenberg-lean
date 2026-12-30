/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Measure.TightNormed

/-! # Convergence in measure: sums, products and changes of space

Elementary operations on limits in measure along an arbitrary filter, used for one-dimensional Lévy
processes and for compensated sums of jumps. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- Almost sure convergence along a countably generated filter implies convergence in measure, for a
finite measure. -/
lemma tendstoInMeasure_of_ae_tendsto {Ω E ι : Type*} {m : MeasurableSpace Ω}
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι} [l.IsCountablyGenerated] {Y : ι → Ω → E} {Z : Ω → E}
    (hY : ∀ t, AEMeasurable (Y t) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Y t ω) l (𝓝 (Z ω))) :
    TendstoInMeasure P Y l Z := fun ε hε ↦
  tendsto_of_seq_tendsto fun u hu ↦ tendstoInMeasure_of_tendsto_ae (f := fun n ↦ Y (u n))
    (fun _ ↦ (hY _).aestronglyMeasurable) (h.mono fun _ hω ↦ hω.comp hu) ε hε

/-- Convergence in measure is preserved by sums. -/
lemma tendstoInMeasure_add {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup E] {P : Measure Ω} {l : Filter ι}
    {f g : ι → Ω → E} {f' g' : Ω → E} (hf : TendstoInMeasure P f l f') (hg : TendstoInMeasure P g l g') :
    TendstoInMeasure P (fun i ω => f i ω + g i ω) l (fun ω => f' ω + g' ω) := by
  rw [tendstoInMeasure_iff_enorm] at hf hg ⊢
  intro ε hε hεtop
  let δ : ℝ≥0∞ := ε / 2
  have hδ0 : δ ≠ 0 := by
    dsimp only [δ]
    exact (ENNReal.div_pos hε.ne' (by norm_num)).ne'
  have hδtop : δ ≠ ∞ := by
    dsimp only [δ]
    exact ENNReal.div_ne_top (x := ε) (y := 2) hεtop (by norm_num)
  have hδpos : 0 < δ := hδ0.bot_lt
  have hf_ev := hf δ hδpos hδtop
  have hg_ev := hg δ hδpos hδtop
  have hlimsum : Tendsto (fun i => P {ω | δ ≤ ‖f i ω - f' ω‖ₑ} + P {ω | δ ≤ ‖g i ω - g' ω‖ₑ})
      l (𝓝 (0 + 0)) := hf_ev.add hg_ev
  rw [add_zero] at hlimsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimsum
    (fun _ => bot_le) fun i => ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  have htri : ‖(f i ω + g i ω) - (f' ω + g' ω)‖ₑ ≤
      ‖f i ω - f' ω‖ₑ + ‖g i ω - g' ω‖ₑ := by
    have heq : (f i ω + g i ω) - (f' ω + g' ω) = (f i ω - f' ω) + (g i ω - g' ω) := by abel
    rw [heq]
    exact enorm_add_le _ _
  have hlt : ‖(f i ω + g i ω) - (f' ω + g' ω)‖ₑ < ε := by
    calc _ ≤ ‖f i ω - f' ω‖ₑ + ‖g i ω - g' ω‖ₑ := htri
      _ < δ + δ := ENNReal.add_lt_add hnot.1 hnot.2
      _ = ε := ENNReal.add_halves ε
  exact not_lt_of_ge hω hlt

/-- Convergence in measure is preserved by differences. -/
lemma tendstoInMeasure_sub {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [SeminormedAddCommGroup E] {P : Measure Ω} {l : Filter ι}
    {f g : ι → Ω → E} {f' g' : Ω → E} (hf : TendstoInMeasure P f l f') (hg : TendstoInMeasure P g l g') :
    TendstoInMeasure P (fun i ω => f i ω - g i ω) l (fun ω => f' ω - g' ω) := by
  simpa only [sub_eq_add_neg] using tendstoInMeasure_add hf (g := fun i ω ↦ -g i ω) (g' := fun ω ↦ -g' ω)
    fun ε hε ↦ by simpa only [edist_neg_neg] using hg ε hε

/-- Convergence in measure is preserved by subtraction of a fixed function. -/
lemma tendstoInMeasure_sub_const {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {l : Filter ι} {f : ι → Ω → E} {g L : Ω → E} (hf : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω ↦ f i ω - L ω) l (fun ω ↦ g ω - L ω) := by
  intro ε hε
  simpa only [edist_sub_right] using hf ε hε

/-- Convergence in measure of real functions is preserved by multiplication by a constant. -/
lemma tendstoInMeasure_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ} {F : Ω → ℝ}
    (hf : TendstoInMeasure P f l F) (c : ℝ) :
    TendstoInMeasure P (fun i ω ↦ c * f i ω) l (fun ω ↦ c * F ω) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  by_cases hc : c = 0
  · simp [hc, not_le_of_gt hε]
    exact tendsto_const_nhds
  have hh := hf (ε / |c|) (div_pos hε (abs_pos.mpr hc))
  apply hh.congr'
  filter_upwards with i
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [show c * f i ω - c * F ω = c * (f i ω - F ω) by ring, norm_mul, Real.norm_eq_abs]
  rw [div_le_iff₀ (abs_pos.mpr hc)]
  simp only [Real.norm_eq_abs, mul_comm]

/-- The deterministic functions `b * s` converge in measure to `b * t` when `s` tends to `t`. -/
lemma tendstoInMeasure_mul_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (b : ℝ) (t : ℝ≥0) :
    TendstoInMeasure P (fun s : ℝ≥0 ↦ fun _ : Ω ↦ b * (s : ℝ)) (𝓝 t)
      (fun _ ↦ b * (t : ℝ)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have htend : Tendsto (fun s : ℝ≥0 ↦ dist (b * (s : ℝ)) (b * (t : ℝ))) (𝓝 t) (𝓝 0) := by
    have hc : Continuous fun s : ℝ≥0 ↦ b * (s : ℝ) := continuous_const.mul continuous_induced_dom
    have ht : Tendsto (fun s : ℝ≥0 ↦ dist (b * (s : ℝ)) (b * (t : ℝ))) (𝓝 t)
        (𝓝 (dist (b * (t : ℝ)) (b * (t : ℝ)))) :=
      hc.continuousAt.dist continuous_const.continuousAt
    simpa only [dist_self] using ht
  apply tendsto_const_nhds.congr'
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with s hs
  have hset : {ω : Ω | ε ≤ dist (b * (s : ℝ)) (b * (t : ℝ))} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_le.mpr hs
  simp [hset]

/-- Convergence in measure is preserved by composition with a measure preserving map. -/
lemma tendstoInMeasure_comp_measurePreserving {Ω Ω' ι E : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} [MeasurableSpace E]
    [PseudoMetricSpace E] [SecondCountableTopology E] [BorelSpace E]
    {Q : Measure Ω'} {P : Measure Ω} {π : Ω' → Ω} (hπ : MeasurePreserving π Q P)
    {l : Filter ι} {f : ι → Ω → E} {F : Ω → E}
    (hf : ∀ i, Measurable (f i)) (hF : Measurable F) (h : TendstoInMeasure P f l F) :
    TendstoInMeasure Q (fun i z ↦ f i (π z)) l (fun z ↦ F (π z)) := by
  intro ε hε
  apply (h ε hε).congr'
  filter_upwards with i
  have hs : NullMeasurableSet {ω | ε ≤ edist (f i ω) (F ω)} P :=
    (measurableSet_le measurable_const ((hf i).edist hF)).nullMeasurableSet
  exact (hπ.measure_preimage hs).symm

/-- The limit in measure is almost surely unique, for an arbitrary non-bottom filter. -/
lemma tendstoInMeasure_ae_unique_of_neBot {α ι E : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {l : Filter ι} [NeBot l] {f : ι → α → E} {g g' : α → E}
    [MetricSpace E] (hg : TendstoInMeasure μ f l g) (hg' : TendstoInMeasure μ f l g') :
    g =ᵐ[μ] g' := by
  rw [tendstoInMeasure_iff_dist] at hg hg'
  have hzero : ∀ ε : ℝ, 0 < ε → μ {x | ε ≤ dist (g x) (g' x)} = 0 := by
    intro ε hε
    by_contra hne
    have hpos : 0 < μ {x | ε ≤ dist (g x) (g' x)} := pos_iff_ne_zero.2 hne
    have hfin : μ {x | ε ≤ dist (g x) (g' x)} ≠ ∞ := measure_ne_top μ _
    have hhalf : 0 < μ {x | ε ≤ dist (g x) (g' x)} / 2 :=
      ENNReal.div_pos hpos.ne' (by simp)
    have hδ : 0 < ε / 2 := by positivity
    have hev1 : ∀ᶠ i in l, μ {x | ε / 2 ≤ dist (f i x) (g x)} < μ {x | ε ≤ dist (g x) (g' x)} / 2 :=
      (hg (ε / 2) hδ).eventually (Iio_mem_nhds hhalf)
    have hev2 : ∀ᶠ i in l, μ {x | ε / 2 ≤ dist (f i x) (g' x)} < μ {x | ε ≤ dist (g x) (g' x)} / 2 :=
      (hg' (ε / 2) hδ).eventually (Iio_mem_nhds hhalf)
    obtain ⟨i, hi1, hi2⟩ := (hev1.and hev2).exists
    have hsub : {x | ε ≤ dist (g x) (g' x)} ⊆
        {x | ε / 2 ≤ dist (f i x) (g x)} ∪ {x | ε / 2 ≤ dist (f i x) (g' x)} := by
      intro x hx
      by_contra hx'
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hx'
      have h1 : dist (g x) (g' x) < ε := by
        calc dist (g x) (g' x) ≤ dist (g x) (f i x) + dist (f i x) (g' x) := dist_triangle _ _ _
          _ = dist (f i x) (g x) + dist (f i x) (g' x) := by rw [dist_comm (g x)]
          _ < ε / 2 + ε / 2 := add_lt_add hx'.1 hx'.2
          _ = ε := by ring
      exact (not_lt.mpr hx) h1
    have hlt : μ {x | ε ≤ dist (g x) (g' x)} < μ {x | ε ≤ dist (g x) (g' x)} := by
      calc μ {x | ε ≤ dist (g x) (g' x)}
          ≤ μ ({x | ε / 2 ≤ dist (f i x) (g x)} ∪ {x | ε / 2 ≤ dist (f i x) (g' x)}) :=
            measure_mono hsub
        _ ≤ μ {x | ε / 2 ≤ dist (f i x) (g x)} + μ {x | ε / 2 ≤ dist (f i x) (g' x)} :=
            measure_union_le _ _
        _ < μ {x | ε ≤ dist (g x) (g' x)} / 2 + μ {x | ε ≤ dist (g x) (g' x)} / 2 :=
            ENNReal.add_lt_add hi1 hi2
        _ = μ {x | ε ≤ dist (g x) (g' x)} := ENNReal.add_halves _
    exact lt_irrefl _ hlt
  change ∀ᵐ x ∂μ, g x = g' x
  rw [ae_iff]
  have hcover : {x | ¬ g x = g' x} ⊆
      ⋃ n : ℕ, {x | (1 : ℝ) / ((n : ℝ) + 1) ≤ dist (g x) (g' x)} := by
    intro x hx
    have hd : 0 < dist (g x) (g' x) := dist_pos.2 hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    simpa [one_div] using le_of_lt hn
  refine measure_mono_null hcover ?_
  rw [measure_iUnion_null_iff]
  intro n
  exact hzero (1 / ((n : ℝ) + 1)) (by positivity)

/-- If `f` and `g` have the same law, so do their symmetrizations on the product space. -/
lemma identDistrib_sub_prod {Ω E : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace E] [Sub E] [MeasurableSub₂ E] (P : Measure Ω) [SFinite P] {f g : Ω → E}
    (hf : Measurable f) (hg : Measurable g) (h : IdentDistrib f g P P) :
    IdentDistrib (fun z : Ω × Ω ↦ f z.1 - f z.2) (fun z : Ω × Ω ↦ g z.1 - g z.2)
      (P.prod P) (P.prod P) := by
  have hp : IdentDistrib (Prod.map f f) (Prod.map g g) (P.prod P) (P.prod P) :=
    { aemeasurable_fst := (hf.prodMap hf).aemeasurable
      aemeasurable_snd := (hg.prodMap hg).aemeasurable
      map_eq := by
        rw [← Measure.map_prod_map P P hf hf, ← Measure.map_prod_map P P hg hg, h.map_eq] }
  simpa [Function.comp_def, Prod.map] using
    hp.comp (measurable_fst.sub measurable_snd)

/-- The tail probabilities of a real random variable tend to `0`. -/
lemma tendsto_measure_norm_gt {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z P) : Tendsto (fun r : ℝ ↦ P {ω | r < ‖Z ω‖}) atTop (𝓝 0) := by
  refine (tendsto_measure_norm_gt_of_isTightMeasureSet (isTightMeasureSet_singleton (μ := P.map Z))).congr fun r ↦ ?_
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left]
  rw [Measure.map_apply_of_aemeasurable hZ (measurableSet_lt measurable_const (by fun_prop))]
  rfl

end Kallenberg.Internal.LevyProcesses
