/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
public import Kallenberg.Internal.OneDimensionalDiffusions.ProductStopping
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Martingale.HittingTimes
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue

/-! # Auxiliary results: Independent stopped martingales and their gap

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`: two
independent copies of a recurrent diffusion on the line, on a natural scale, meet almost surely. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace GapEstimate

/-- The projection of the extended line on `[-N, N]`, as a real number. -/
private noncomputable def clamp (N : ℝ) (z : EReal) : ℝ := (max ((-N : ℝ) : EReal) (min (N : EReal) z)).toReal

private lemma coe_clamp (N : ℝ) (z : EReal) : (clamp N z : EReal) = max ((-N : ℝ) : EReal) (min (N : EReal) z) := by
  refine EReal.coe_toReal ?_ ?_
  · exact ne_of_lt (max_lt (EReal.coe_lt_top _) ((min_le_left _ _).trans_lt (EReal.coe_lt_top _)))
  · exact ne_of_gt ((EReal.bot_lt_coe _).trans_le (le_max_left _ _))

private lemma coe_clamp_of_mem {N : ℝ} {z : EReal} (h1 : ((-N : ℝ) : EReal) ≤ z) (h2 : z ≤ (N : EReal)) : (clamp N z : EReal) = z := by
  rw [coe_clamp, min_eq_right h2, max_eq_right h1]

private lemma clamp_coe {N r : ℝ} (h1 : -N ≤ r) (h2 : r ≤ N) : clamp N (r : EReal) = r :=
  EReal.coe_injective (coe_clamp_of_mem (EReal.coe_le_coe_iff.2 h1) (EReal.coe_le_coe_iff.2 h2))

private lemma continuous_clamp (N : ℝ) : Continuous (clamp N) := by
  have h : Continuous fun z : EReal ↦ max ((-N : ℝ) : EReal) (min (N : EReal) z) :=
    continuous_const.max (continuous_const.min continuous_id)
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  refine ContinuousAt.comp (g := EReal.toReal) (EReal.tendsto_toReal ?_ ?_) h.continuousAt
  · rw [← coe_clamp]; exact EReal.coe_ne_top _
  · rw [← coe_clamp]; exact EReal.coe_ne_bot _

/-- The pair of the projections of two paths. -/
private noncomputable def pair (N : ℝ) (t : ℝ≥0) (p : ContinuousPath EReal × ContinuousPath EReal) : ℝ × ℝ :=
  (clamp N (p.1.1 t), clamp N (p.2.1 t))

/-- The set where the pair is stopped: a barrier, the diagonal, or the gap `R`. -/
private def target (N R : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 = -N ∨ z.1 = N ∨ z.2 = -N ∨ z.2 = N ∨ z.2 - z.1 = 0 ∨ z.2 - z.1 = R}

private lemma isClosed_target (N R : ℝ) : IsClosed (target N R) := by
  have h (f : ℝ × ℝ → ℝ) (hf : Continuous f) (c : ℝ) : IsClosed {z | f z = c} := isClosed_eq hf continuous_const
  exact (h _ continuous_fst _).union ((h _ continuous_fst _).union ((h _ continuous_snd _).union ((h _ continuous_snd _).union
    ((h _ (continuous_snd.sub continuous_fst) _).union (h _ (continuous_snd.sub continuous_fst) _)))))

private lemma continuous_pair (N : ℝ) (p : ContinuousPath EReal × ContinuousPath EReal) : Continuous fun t ↦ pair N t p :=
  ((continuous_clamp N).comp p.1.2).prodMk ((continuous_clamp N).comp p.2.2)

/-- A continuous path in the extended line which does not reach `±N` before `t` is in `[-N, N]` at
`t`. -/
private lemma mem_Icc_of_forall_lt {w : ContinuousPath EReal} {a b : EReal} {t : ℝ≥0} (h0 : w.1 0 ∈ Set.Icc a b)
    (h : ∀ s < t, w.1 s ≠ a ∧ w.1 s ≠ b) : w.1 t ∈ Set.Icc a b := by
  have key (c : EReal) (hc : c ∈ Set.uIcc (w.1 0) (w.1 t)) (hne : w.1 t ≠ c) : ∃ s < t, w.1 s = c := by
    obtain ⟨s, hs, hsc⟩ := intermediate_value_uIcc (w.2.continuousOn (s := Set.uIcc 0 t)) hc
    rw [Set.uIcc_of_le (zero_le : (0 : ℝ≥0) ≤ t)] at hs
    exact ⟨s, lt_of_le_of_ne hs.2 fun he ↦ hne (he ▸ hsc), hsc⟩
  constructor
  · by_contra! hlt
    obtain ⟨s, hs, hsa⟩ := key a (Set.mem_uIcc.2 (Or.inr ⟨hlt.le, h0.1⟩)) hlt.ne
    exact (h s hs).1 hsa
  · by_contra! hlt
    obtain ⟨s, hs, hsb⟩ := key b (Set.mem_uIcc.2 (Or.inl ⟨h0.2, hlt.le⟩)) hlt.ne'
    exact (h s hs).2 hsb

/-- Up to the first visit of the barriers, the process stopped at the barriers is the projection of
the path. -/
private lemma scaledExitProcess_eq_clamp {w : ContinuousPath EReal} {N : ℝ} {t : ℝ≥0}
    (h0 : w.1 0 ∈ Set.Icc ((-N : ℝ) : EReal) (N : EReal))
    (h : ∀ s < t, w.1 s ≠ ((-N : ℝ) : EReal) ∧ w.1 s ≠ (N : EReal)) : scaledExitProcess id (-N) N t w = clamp N (w.1 t) := by
  have hle : (t : WithTop ℝ≥0) ≤ firstHitTimePair ((-N : ℝ) : EReal) (N : EReal) w.1 := by
    refine le_min (le_sInf ?_) (le_sInf ?_)
    · rintro _ ⟨s, hs, rfl⟩
      exact WithTop.coe_le_coe.2 (not_lt.1 fun hst ↦ (h s hst).1 hs)
    · rintro _ ⟨s, hs, rfl⟩
      exact WithTop.coe_le_coe.2 (not_lt.1 fun hst ↦ (h s hst).2 hs)
  have hmem := mem_Icc_of_forall_lt h0 h
  have hc := coe_clamp_of_mem hmem.1 hmem.2
  have hst : stoppedProcess (fun s (ω : ContinuousPath EReal) ↦ ω.1 s)
      (fun ω ↦ firstHitTimePair ((-N : ℝ) : EReal) (N : EReal) ω.1) t w = w.1 t := stoppedProcess_eq_of_le hle
  have h1 : -N ≤ clamp N (w.1 t) := EReal.coe_le_coe_iff.1 (hc.symm ▸ hmem.1)
  have h2 : clamp N (w.1 t) ≤ N := EReal.coe_le_coe_iff.1 (hc.symm ▸ hmem.2)
  unfold scaledExitProcess
  rw [hst, ← hc, EReal.toReal_coe, id, min_eq_right h2, max_eq_right h1]
  rw [hc]

/-- The process stopped at the barriers has continuous paths, for a path started between them. -/
private lemma continuous_scaledExitProcess {w : ContinuousPath EReal} {N : ℝ}
    (h0 : w.1 0 ∈ Set.Icc ((-N : ℝ) : EReal) (N : EReal)) : Continuous fun t ↦ scaledExitProcess id (-N) N t w := by
  set σ := firstHitTimePair ((-N : ℝ) : EReal) (N : EReal) w.1 with hσ
  have hne (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) < σ) : w.1 s ≠ ((-N : ℝ) : EReal) ∧ w.1 s ≠ (N : EReal) := by
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hs
    exact ⟨fun h ↦ h1.not_ge (sInf_le ⟨s, h, rfl⟩), fun h ↦ h2.not_ge (sInf_le ⟨s, h, rfl⟩)⟩
  cases hc : σ with
  | top =>
    have heq : (fun t ↦ scaledExitProcess id (-N) N t w) = fun t ↦ clamp N (w.1 t) :=
      funext fun t ↦ scaledExitProcess_eq_clamp h0 fun s _ ↦ hne s (hc ▸ WithTop.coe_lt_top s)
    rw [heq]
    exact (continuous_clamp N).comp w.2
  | coe r =>
    have heq : (fun t ↦ scaledExitProcess id (-N) N t w) = fun t ↦ clamp N (w.1 (min t r)) := by
      funext t
      rw [← scaledExitProcess_eq_clamp h0 fun s hs ↦ hne s (hc ▸ WithTop.coe_lt_coe.2 (hs.trans_le (min_le_right t r)))]
      unfold scaledExitProcess stoppedProcess
      simp only [← hσ, hc, ← WithTop.coe_min, min_assoc, min_self]
    rw [heq]
    exact (continuous_clamp N).comp (w.2.comp (continuous_id.min continuous_const))

private lemma abs_scaledExitProcess_le {N : ℝ} (hN : 0 ≤ N) (t : ℝ≥0) (w : ContinuousPath EReal) :
    |scaledExitProcess id (-N) N t w| ≤ N := by
  unfold scaledExitProcess
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- The position of two paths at the first visit of the target by the pair. -/
private lemma stopped_position {p : ContinuousPath EReal × ContinuousPath EReal} {x y N R : ℝ} (hx0 : p.1.1 0 = x) (hy0 : p.2.1 0 = y)
    (hx : |x| < N) (hy : |y| < N) (hxy : x < y) (hR : y - x < R) (hτ : hittingPos (pair N) (target N R) p < ⊤) :
    let t := (hittingPos (pair N) (target N R) p).untopD 0
    let A := scaledExitProcess id (-N) N t p.1
    let B := scaledExitProcess id (-N) N t p.2
    A = clamp N (p.1.1 t) ∧ B = clamp N (p.2.1 t) ∧ 0 ≤ B - A ∧ B - A ≤ R ∧
      (B - A = R ∨ |A| = N ∨ |B| = N ∨ ∃ s, p.1.1 s = p.2.1 s) := by
  intro t A B
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  have hz0 : pair N 0 p = (x, y) := by
    simp only [pair, hx0, hy0, clamp_coe hx1.le hx2.le, clamp_coe hy1.le hy2.le]
  have hnot0 : pair N 0 p ∉ target N R := by
    rw [hz0]
    rintro (h | h | h | h | h | h) <;> simp only at h <;> linarith
  have ht : hittingPos (pair N) (target N R) p = t := by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hτ.ne
    simp only [t, ← hr, WithTop.untopD_coe]
  have hbefore (s : ℝ≥0) (hs : s < t) : pair N s p ∉ target N R := by
    intro hmem
    have hs0 : 0 < s := pos_iff_ne_zero.2 fun h ↦ hnot0 (h ▸ hmem)
    have hle : hittingPos (pair N) (target N R) p ≤ s := sInf_le ⟨s, ⟨hs0, hmem⟩, rfl⟩
    rw [ht] at hle
    exact hs.not_ge (WithTop.coe_le_coe.1 hle)
  have hat : pair N t p ∈ target N R := by
    by_contra hmem
    have hopen : IsOpen {s | pair N s p ∉ target N R} := ((isClosed_target N R).preimage (continuous_pair N p)).isOpen_compl
    obtain ⟨u, htu, hu⟩ := exists_Ico_subset_of_mem_nhds (hopen.mem_nhds hmem) (exists_gt t)
    have hlt : hittingPos (pair N) (target N R) p < (u : WithTop ℝ≥0) := ht ▸ WithTop.coe_lt_coe.2 htu
    obtain ⟨r, -, hr, hru⟩ := Kallenberg.Internal.Martingale.hittingPos_lt_iff.1 hlt
    rcases lt_or_ge r t with hrt | hrt
    · exact hbefore r hrt hr
    · exact hu ⟨hrt, WithTop.coe_lt_coe.1 hru⟩ hr
  have hNN : -N ≤ N := by linarith
  have hb1 (s : ℝ≥0) (hs : s < t) : p.1.1 s ≠ ((-N : ℝ) : EReal) ∧ p.1.1 s ≠ (N : EReal) := by
    refine ⟨fun h ↦ hbefore s hs (Or.inl ?_), fun h ↦ hbefore s hs (Or.inr (Or.inl ?_))⟩
    · simp only [pair, h, clamp_coe le_rfl hNN]
    · simp only [pair, h, clamp_coe hNN le_rfl]
  have hb2 (s : ℝ≥0) (hs : s < t) : p.2.1 s ≠ ((-N : ℝ) : EReal) ∧ p.2.1 s ≠ (N : EReal) := by
    refine ⟨fun h ↦ hbefore s hs (Or.inr (Or.inr (Or.inl ?_))), fun h ↦ hbefore s hs (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
    · simp only [pair, h, clamp_coe le_rfl hNN]
    · simp only [pair, h, clamp_coe hNN le_rfl]
  have h10 : p.1.1 0 ∈ Set.Icc ((-N : ℝ) : EReal) (N : EReal) := by
    rw [hx0]; exact ⟨EReal.coe_le_coe_iff.2 hx1.le, EReal.coe_le_coe_iff.2 hx2.le⟩
  have h20 : p.2.1 0 ∈ Set.Icc ((-N : ℝ) : EReal) (N : EReal) := by
    rw [hy0]; exact ⟨EReal.coe_le_coe_iff.2 hy1.le, EReal.coe_le_coe_iff.2 hy2.le⟩
  have hA : A = clamp N (p.1.1 t) := scaledExitProcess_eq_clamp h10 hb1
  have hB : B = clamp N (p.2.1 t) := scaledExitProcess_eq_clamp h20 hb2
  let f : ℝ≥0 → ℝ := fun s ↦ (pair N s p).2 - (pair N s p).1
  have hf : Continuous f := (continuous_pair N p).snd.sub (continuous_pair N p).fst
  have hf0 : f 0 = y - x := by simp only [f, hz0]
  have hft : f t = B - A := by rw [hA, hB]; rfl
  have key (c : ℝ) (hc : c ∈ Set.uIcc (f 0) (f t)) (hne : f t ≠ c) : ∃ s < t, f s = c := by
    obtain ⟨s, hs, hsc⟩ := intermediate_value_uIcc (hf.continuousOn (s := Set.uIcc 0 t)) hc
    rw [Set.uIcc_of_le (zero_le : (0 : ℝ≥0) ≤ t)] at hs
    exact ⟨s, lt_of_le_of_ne hs.2 fun he ↦ hne (he ▸ hsc), hsc⟩
  refine ⟨hA, hB, ?_, ?_, ?_⟩
  · rw [← hft]
    by_contra! hlt
    obtain ⟨s, hs, hsc⟩ := key 0 (Set.mem_uIcc.2 (Or.inr ⟨hlt.le, by rw [hf0]; linarith⟩)) hlt.ne
    exact hbefore s hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsc)))))
  · rw [← hft]
    by_contra! hlt
    obtain ⟨s, hs, hsc⟩ := key R (Set.mem_uIcc.2 (Or.inl ⟨by rw [hf0]; linarith, hlt.le⟩)) hlt.ne'
    exact hbefore s hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsc)))))
  · have hN : 0 ≤ N := by linarith
    have hat' : A = -N ∨ A = N ∨ B = -N ∨ B = N ∨ B - A = 0 ∨ B - A = R := by rw [hA, hB]; exact hat
    rcases hat' with h | h | h | h | h | h
    · exact Or.inr (Or.inl (by rw [h, abs_neg, abs_of_nonneg hN]))
    · exact Or.inr (Or.inl (by rw [h, abs_of_nonneg hN]))
    · exact Or.inr (Or.inr (Or.inl (by rw [h, abs_neg, abs_of_nonneg hN])))
    · exact Or.inr (Or.inr (Or.inl (by rw [h, abs_of_nonneg hN])))
    · refine Or.inr (Or.inr (Or.inr ⟨t, ?_⟩))
      have hm1 := mem_Icc_of_forall_lt h10 hb1
      have hm2 := mem_Icc_of_forall_lt h20 hb2
      rw [← coe_clamp_of_mem hm1.1 hm1.2, ← coe_clamp_of_mem hm2.1 hm2.2, ← hA, ← hB, sub_eq_zero.1 h]
    · exact Or.inl h

/-- The product filtration of two copies of the path space. -/
private noncomputable abbrev joinFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath EReal × ContinuousPath EReal)) :=
  (Filtration.pathRightCont (S := EReal) Continuous).comap Prod.fst measurable_fst ⊔
    (Filtration.pathRightCont (S := EReal) Continuous).comap Prod.snd measurable_snd

private lemma adapted_eval : Adapted (Filtration.pathRightCont (S := EReal) Continuous) fun t ω ↦ ω.1 t := by
  intro t
  refine Measurable.mono ?_ (Filtration.le_rightCont (𝓕 := Filtration.induced
    (fun (t : ℝ≥0) (ω : ContinuousPath EReal) ↦ ω.1 t) fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe) t) le_rfl
  exact measurable_iff_comap_le.2 (le_iSup₂_of_le t le_rfl le_rfl)

/-- The first visit of the target by the pair is weakly optional in the product filtration. -/
private lemma isWeaklyOptional_hit (N R : ℝ) : IsWeaklyOptional joinFiltration (hittingPos (pair N) (target N R)) := by
  refine Kallenberg.isWeaklyOptional_hittingPos_of_isClosed (fun t ↦ ?_) (continuous_pair N) (isClosed_target N R)
  have h1 : Measurable[joinFiltration t] fun p : ContinuousPath EReal × ContinuousPath EReal ↦ p.1.1 t :=
    (adapted_eval t).comp (Measurable.of_comap_le le_sup_left)
  have h2 : Measurable[joinFiltration t] fun p : ContinuousPath EReal × ContinuousPath EReal ↦ p.2.1 t :=
    (adapted_eval t).comp (Measurable.of_comap_le le_sup_right)
  exact ((continuous_clamp N).measurable.comp h1).prodMk ((continuous_clamp N).measurable.comp h2)

private lemma measurable_of_isWeaklyOptional {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (h : IsWeaklyOptional 𝓕 τ) : Measurable τ := by
  have hcoe (t : ℝ≥0) : MeasurableSet {ω | τ ω < t} := by
    rcases eq_or_ne t 0 with rfl | ht
    · convert MeasurableSet.empty (α := Ω)
      ext ω
      simp
    · exact 𝓕.le t _ (h t (pos_iff_ne_zero.2 ht))
  refine measurable_of_Iio fun t ↦ ?_
  cases t with
  | coe t => exact hcoe t
  | top =>
    have heq : τ ⁻¹' Set.Iio ⊤ = ⋃ n : ℕ, {ω | τ ω < ((n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun hω ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans (WithTop.coe_lt_top _)⟩
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω.ne
      obtain ⟨n, hn⟩ := exists_nat_gt r
      exact ⟨n, hr ▸ WithTop.coe_lt_coe.2 hn⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦ hcoe n

variable {P : Kernel EReal (ContinuousPath EReal)}

/-- Let two independent copies of a regular, recurrent diffusion on `ℝ` on a natural scale start at
`x < y`. For `R > y - x`, the probability that they never meet is at most `2 (y - x) / R`. -/
private lemma measure_not_meet_le (hp : IsRegularDiffusion Set.univ P) (hs : IsOnNaturalScale Set.univ P)
    (hr : IsRecurrentDiffusion Set.univ P) {x y R : ℝ} (hxy : x < y) (hR : y - x < R) :
    (P (x : EReal)).prod (P (y : EReal)) {p | ¬ ∃ t, p.1.1 t = p.2.1 t} ≤ ENNReal.ofReal (2 * (y - x) / R) := by
  have := hp.isMarkovKernel
  have hR0 : 0 < R := by linarith
  set N : ℝ := max |x| |y| + R with hNdef
  have hxN : |x| + R ≤ N := by have := le_max_left |x| |y|; linarith
  have hyN : |y| + R ≤ N := by have := le_max_right |x| |y|; linarith
  have hx : |x| < N := by linarith
  have hy : |y| < N := by linarith
  have hN0 : 0 ≤ N := (abs_nonneg x).trans hx.le
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  let μ := (P (x : EReal)).prod (P (y : EReal))
  let τ := hittingPos (pair N) (target N R)
  let X : ℝ≥0 → ContinuousPath EReal → ℝ := scaledExitProcess id (-N) N
  let one : ℝ≥0 → ContinuousPath EReal → ℝ := fun _ _ ↦ 1
  have e1 : ∀ᵐ w ∂P (x : EReal), w.1 0 = (x : EReal) := hp.ae_eval_zero x
  have e2 : ∀ᵐ w ∂P (y : EReal), w.1 0 = (y : EReal) := hp.ae_eval_zero y
  have E1 : ∀ᵐ p ∂μ, p.1.1 0 = (x : EReal) := Measure.quasiMeasurePreserving_fst.ae e1
  have E2 : ∀ᵐ p ∂μ, p.2.1 0 = (y : EReal) := Measure.quasiMeasurePreserving_snd.ae e2
  have hfin : ∀ᵐ p ∂μ, τ p < ⊤ := by
    have h1 : ∀ᵐ p ∂μ, firstHitTime (N : EReal) p.1.1 < ⊤ :=
      Measure.quasiMeasurePreserving_fst.ae (hr x (Set.mem_univ x) N (Set.mem_univ N))
    filter_upwards [h1, E1] with p hp1 hp0
    obtain ⟨_, ⟨t, ht, rfl⟩, -⟩ := sInf_lt_iff.1 hp1
    have ht' : p.1.1 t = (N : EReal) := ht
    refine Kallenberg.Internal.Martingale.hittingPos_lt_iff.2 ⟨t, pos_iff_ne_zero.2 ?_, Or.inr (Or.inl ?_), WithTop.coe_lt_top t⟩
    · rintro rfl
      exact hx2.ne (EReal.coe_injective (hp0.symm.trans ht'))
    · simp only [pair, ht', clamp_coe (by linarith : -N ≤ N) le_rfl]
  have m1 : Martingale X (Filtration.pathRightCont Continuous) (P (x : EReal)) :=
    hs.martingale (-N) (Set.mem_univ _) N (Set.mem_univ _) x ⟨hx1.le, hx2.le⟩
  have m2 : Martingale X (Filtration.pathRightCont Continuous) (P (y : EReal)) :=
    hs.martingale (-N) (Set.mem_univ _) N (Set.mem_univ _) y ⟨hy1.le, hy2.le⟩
  have mem0 {z : ℝ} (h1 : -N < z) (h2 : z < N) {w : ContinuousPath EReal} (hw : w.1 0 = z) :
      w.1 0 ∈ Set.Icc ((-N : ℝ) : EReal) (N : EReal) := by
    rw [hw]; exact ⟨EReal.coe_le_coe_iff.2 h1.le, EReal.coe_le_coe_iff.2 h2.le⟩
  have c1 : ∀ᵐ w ∂P (x : EReal), Continuous fun t ↦ X t w := e1.mono fun w hw ↦ continuous_scaledExitProcess (mem0 hx1 hx2 hw)
  have c2 : ∀ᵐ w ∂P (y : EReal), Continuous fun t ↦ X t w := e2.mono fun w hw ↦ continuous_scaledExitProcess (mem0 hy1 hy2 hw)
  have start {z : ℝ} (h1 : -N < z) (h2 : z < N) (hw : ∀ᵐ w ∂P (z : EReal), w.1 0 = (z : EReal)) : ∫ w, X 0 w ∂P (z : EReal) = z := by
    have h : X 0 =ᵐ[P (z : EReal)] fun _ ↦ z := hw.mono fun w hw ↦ by
      have h := scaledExitProcess_eq_clamp (t := 0) (mem0 h1 h2 hw) (fun s hs ↦ absurd hs not_lt_zero)
      rw [hw, clamp_coe h1.le h2.le] at h
      exact h
    rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]
  have s1 : ∫ w, X 0 w ∂P (x : EReal) = x := start hx1 hx2 e1
  have s2 : ∫ w, X 0 w ∂P (y : EReal) = y := start hy1 hy2 e2
  have bX (t : ℝ≥0) (w : ContinuousPath EReal) : |X t w| ≤ max N 1 := (abs_scaledExitProcess_le hN0 t w).trans (le_max_left _ _)
  have b1 (t : ℝ≥0) (w : ContinuousPath EReal) : |one t w| ≤ max N 1 := by simp [one]
  have cone (ν : Measure (ContinuousPath EReal)) : ∀ᵐ w ∂ν, Continuous fun t ↦ one t w := Eventually.of_forall fun _ ↦ continuous_const
  have mone (z : EReal) : Martingale one (Filtration.pathRightCont Continuous) (P z) := martingale_const _ _ 1
  have hopt : IsWeaklyOptional joinFiltration τ := isWeaklyOptional_hit N R
  let T : ContinuousPath EReal × ContinuousPath EReal → ℝ≥0 := fun p ↦ (τ p).untopD 0
  let A : ContinuousPath EReal × ContinuousPath EReal → ℝ := fun p ↦ X (T p) p.1
  let B : ContinuousPath EReal × ContinuousPath EReal → ℝ := fun p ↦ X (T p) p.2
  have IAB : ∫ p, A p * B p ∂μ = x * y := by
    have h := ProductStopping.sample m1 m2 c1 c2 bX bX hopt hfin
    rwa [s1, s2] at h
  have IA : ∫ p, A p ∂μ = x := by
    have h := ProductStopping.sample m1 (mone y) c1 (cone _) bX b1 hopt hfin
    simpa [one, s1] using h
  have IB : ∫ p, B p ∂μ = y := by
    have h := ProductStopping.sample (mone x) m2 (cone _) c2 b1 bX hopt hfin
    simpa [one, s2] using h
  have hpos : ∀ᵐ p ∂μ, A p = clamp N (p.1.1 (T p)) ∧ B p = clamp N (p.2.1 (T p)) ∧ 0 ≤ B p - A p ∧ B p - A p ≤ R ∧
      (B p - A p = R ∨ |A p| = N ∨ |B p| = N ∨ ∃ s, p.1.1 s = p.2.1 s) := by
    filter_upwards [hfin, E1, E2] with p h h1 h2
    exact stopped_position h1 h2 hx hy hxy hR h
  have hT : Measurable T := (measurable_of_isWeaklyOptional hopt).untopD 0
  have mA : AEStronglyMeasurable A μ := by
    have h : Measurable fun p : ContinuousPath EReal × ContinuousPath EReal ↦ clamp N (p.1.1 (T p)) :=
      (continuous_clamp N).measurable.comp (TimeValues.joint.comp (hT.prodMk measurable_fst))
    exact h.aestronglyMeasurable.congr (hpos.mono fun p hp ↦ hp.1.symm)
  have mB : AEStronglyMeasurable B μ := by
    have h : Measurable fun p : ContinuousPath EReal × ContinuousPath EReal ↦ clamp N (p.2.1 (T p)) :=
      (continuous_clamp N).measurable.comp (TimeValues.joint.comp (hT.prodMk measurable_snd))
    exact h.aestronglyMeasurable.congr (hpos.mono fun p hp ↦ hp.2.1.symm)
  have bA (p : ContinuousPath EReal × ContinuousPath EReal) : |A p| ≤ N := abs_scaledExitProcess_le hN0 _ _
  have bB (p : ContinuousPath EReal × ContinuousPath EReal) : |B p| ≤ N := abs_scaledExitProcess_le hN0 _ _
  have iA : Integrable A μ := Integrable.of_bound mA N (Eventually.of_forall bA)
  have iB : Integrable B μ := Integrable.of_bound mB N (Eventually.of_forall bB)
  have iAB : Integrable (fun p ↦ A p * B p) μ := by
    refine Integrable.of_bound (mA.mul mB) (N * N) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bA p) (bB p) (abs_nonneg _) hN0
  -- the bound `2 R (B - A) + 2 A B - 2 x A - 2 y B + x² + y²` of `R (B - A) + (A - x)² + (B - y)²`
  let Ψ : ContinuousPath EReal × ContinuousPath EReal → ℝ :=
    fun p ↦ (2 * R - 2 * y) * B p + (-2 * R - 2 * x) * A p + 2 * (A p * B p) + (x ^ 2 + y ^ 2)
  have i1 : Integrable (fun p ↦ (2 * R - 2 * y) * B p + (-2 * R - 2 * x) * A p) μ := (iB.const_mul _).add (iA.const_mul _)
  have i2 : Integrable (fun p ↦ (2 * R - 2 * y) * B p + (-2 * R - 2 * x) * A p + 2 * (A p * B p)) μ := i1.add (iAB.const_mul _)
  have iΨ : Integrable Ψ μ := i2.add (integrable_const _)
  have IΨ : ∫ p, Ψ p ∂μ = 2 * R * (y - x) - (y - x) ^ 2 := by
    change ∫ p, ((2 * R - 2 * y) * B p + (-2 * R - 2 * x) * A p + 2 * (A p * B p) + (x ^ 2 + y ^ 2)) ∂μ = _
    rw [integral_add i2 (integrable_const _), integral_add i1 (iAB.const_mul _), integral_add (iB.const_mul _) (iA.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, IA, IB, IAB, integral_const, probReal_univ, one_smul]
    ring
  have hΨ (p : ContinuousPath EReal × ContinuousPath EReal) (h0 : 0 ≤ B p - A p) (h1 : B p - A p ≤ R) :
      R * (B p - A p) + (A p - x) ^ 2 + (B p - y) ^ 2 ≤ Ψ p := by
    have := mul_nonneg h0 (sub_nonneg.2 h1)
    simp only [Ψ]
    nlinarith
  have far {a z : ℝ} (ha : |a| = N) (hz : |z| + R ≤ N) : R ^ 2 ≤ (a - z) ^ 2 := by
    rw [← sq_abs (a - z)]
    have := abs_sub_abs_le_abs_sub a z
    exact pow_le_pow_left₀ hR0.le (by linarith) 2
  have hnonneg : 0 ≤ᵐ[μ] Ψ := by
    filter_upwards [hpos] with p hp
    exact le_trans (by have := mul_nonneg hR0.le hp.2.2.1; positivity) (hΨ p hp.2.2.1 hp.2.2.2.1)
  have hsub : ∀ᵐ p ∂μ, p ∈ {p : ContinuousPath EReal × ContinuousPath EReal | ¬ ∃ t, p.1.1 t = p.2.1 t} → p ∈ {p | R ^ 2 ≤ Ψ p} := by
    filter_upwards [hpos] with p ⟨_, _, h0, h1, h2⟩ hnot
    refine le_trans ?_ (hΨ p h0 h1)
    have hg := mul_nonneg hR0.le h0
    rcases h2 with h | h | h | h
    · rw [h]; nlinarith [sq_nonneg (A p - x), sq_nonneg (B p - y)]
    · nlinarith [far h hxN, sq_nonneg (B p - y)]
    · nlinarith [far h hyN, sq_nonneg (A p - x)]
    · exact absurd h hnot
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg iΨ (R ^ 2)
  rw [IΨ] at hmarkov
  calc μ {p | ¬ ∃ t, p.1.1 t = p.2.1 t} ≤ μ {p | R ^ 2 ≤ Ψ p} := measure_mono_ae hsub
    _ = ENNReal.ofReal (μ.real {p | R ^ 2 ≤ Ψ p}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (2 * (y - x) / R) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hR0]
      refine le_of_mul_le_mul_left ?_ hR0
      nlinarith [sq_nonneg (y - x)]

/-- Two independent copies of the diffusion, started at `x < y`, meet almost surely. -/
private lemma meet_of_lt (hp : IsRegularDiffusion Set.univ P) (hs : IsOnNaturalScale Set.univ P)
    (hr : IsRecurrentDiffusion Set.univ P) {x y : ℝ} (hxy : x < y) :
    ∀ᵐ p ∂(P (x : EReal)).prod (P (y : EReal)), ∃ t, p.1.1 t = p.2.1 t := by
  have hlim : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (2 * (y - x) / R)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ) (x := atTop)) (a := 2 * (y - x)))
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [eventually_gt_atTop (y - x)] with R hR
  exact measure_not_meet_le hp hs hr hxy hR

/-- Two independent copies of a recurrent diffusion on the line, on a natural scale, started at any
two points, meet almost surely. -/
theorem meet (hp : IsRegularDiffusion Set.univ P) (hs : IsOnNaturalScale Set.univ P) (hr : IsRecurrentDiffusion Set.univ P) (x y : ℝ) :
    ∀ᵐ p ∂(P (x : EReal)).prod (P (y : EReal)), ∃ t, p.1.1 t = p.2.1 t := by
  have := hp.isMarkovKernel
  rcases lt_trichotomy x y with h | rfl | h
  · exact meet_of_lt hp hs hr h
  · have h0 := hp.ae_eval_zero (x : EReal)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0, Measure.quasiMeasurePreserving_snd.ae h0] with p h1 h2
    exact ⟨0, h1.trans h2.symm⟩
  · have h0 := (Measure.measurePreserving_swap (μ := P (x : EReal)) (ν := P (y : EReal))).quasiMeasurePreserving.ae
      (meet_of_lt hp hs hr h)
    exact h0.mono fun p ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩

end GapEstimate

end Kallenberg.Internal.OneDimensionalDiffusions
