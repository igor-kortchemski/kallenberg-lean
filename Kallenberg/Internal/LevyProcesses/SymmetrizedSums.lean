/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.IndependentIncrements

/-! # Symmetrized sums of independent random vectors

Let `ξ_s`, `s ∈ D`, be independent random vectors.

* `iIndepFun_restrict_of_disjoint`: the families of the `ξ_s` over disjoint finite blocks are
  independent.
* `tsum_lintegral_symmetrized_sq_lt_top`: if the symmetrized laws of the partial sums are tight, the
  truncated second moments of the symmetrized summands have a finite sum.
* `tsum_measure_one_lt_norm_lt_top`: if almost surely only finitely many `ξ_s` have norm larger than
  `1`, the probabilities `P(|ξ_s| > 1)` have a finite sum. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-- If a countable infinite linear order is exhausted by a monotone sequence of finite sets, it can
be enumerated so that each finite set is an initial segment. -/
private lemma exists_equiv_of_monotone_finset {α : Type*} [LinearOrder α] [Infinite α]
    (F : ℕ → Finset α) (hmono : Monotone F) (hcover : ∀ a, ∃ n, a ∈ F n) :
    ∃ e : ℕ ≃ α, ∀ n k, e k ∈ F n ↔ k < (F n).card := by
  classical
  let m : α → ℕ := fun a => Nat.find (hcover a)
  have hm_mem (a : α) : a ∈ F (m a) := Nat.find_spec (hcover a)
  have hm_le {a : α} {n : ℕ} (h : a ∈ F n) : m a ≤ n := Nat.find_min' (hcover a) h
  have mem_iff (a : α) (n : ℕ) : a ∈ F n ↔ m a ≤ n :=
    ⟨hm_le, fun h => hmono h (hm_mem a)⟩
  let off : ℕ → ℕ := fun n => if n = 0 then 0 else (F (n - 1)).card
  have off_zero : off 0 = 0 := by simp [off]
  have off_succ (n : ℕ) : off (n + 1) = (F n).card := by simp [off]
  have off_mono : Monotone off := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha; simp [off_zero]
    · have ha' : 1 ≤ a := Nat.one_le_iff_ne_zero.2 ha
      have hb' : 1 ≤ b := le_trans ha' hab
      have hsub : F (a - 1) ⊆ F (b - 1) := hmono (by omega)
      simp [off, ha, Nat.ne_of_gt hb', Finset.card_le_card hsub]
  let within : α → ℕ := fun a => ((F (m a)).filter (fun b => m b = m a ∧ b < a)).card
  let rank : α → ℕ := fun a => off (m a) + within a
  have hblock_eq (a : α) :
      (F (m a)).filter (fun b => m b = m a) =
        if m a = 0 then F 0 else F (m a) \ F (m a - 1) := by
    by_cases hm0 : m a = 0
    · rw [hm0]
      ext b
      simp only [Finset.mem_filter, ite_true]
      constructor
      · exact fun h => h.1
      · intro hb
        exact ⟨hb, Nat.le_zero.mp ((mem_iff b 0).1 hb)⟩
    · rw [show (if m a = 0 then F 0 else F (m a) \ F (m a - 1)) =
          F (m a) \ F (m a - 1) from by simp [hm0]]
      ext b
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hbF, hmb⟩
        have hnot : b ∉ F (m a - 1) := by
          intro hmem
          have := (mem_iff b (m a - 1)).1 hmem
          omega
        exact ⟨hbF, hnot⟩
      · rintro ⟨hbF, hnot⟩
        refine ⟨hbF, ?_⟩
        have hle : m b ≤ m a := (mem_iff b (m a)).1 hbF
        have hnotle : ¬ m b ≤ m a - 1 := fun h => hnot ((mem_iff b (m a - 1)).2 h)
        omega
  have hwithin_lt (a : α) : within a < ((F (m a)).filter (fun b => m b = m a)).card := by
    have hsub : (F (m a)).filter (fun b => m b = m a ∧ b < a) ⊂
        (F (m a)).filter (fun b => m b = m a) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun b hb => ?_, ?_⟩
      · simp only [Finset.mem_filter] at hb ⊢
        exact ⟨hb.1, hb.2.1⟩
      · intro heq
        have ha_mem : a ∈ (F (m a)).filter (fun b => m b = m a) := by
          simp [hm_mem]
        rw [← heq] at ha_mem
        simp at ha_mem
    exact Finset.card_lt_card hsub
  have hrank_lt_succ (a : α) : rank a < off (m a + 1) := by
    have hcard : ((F (m a)).filter (fun b => m b = m a)).card =
        off (m a + 1) - off (m a) := by
      rw [hblock_eq a]
      by_cases hm0 : m a = 0
      · simp [hm0, off_zero, off_succ]
      · rw [show (if m a = 0 then F 0 else F (m a) \ F (m a - 1)) =
          F (m a) \ F (m a - 1) from by simp [hm0]]
        have hle : F (m a - 1) ⊆ F (m a) := hmono (by omega)
        rw [Finset.card_sdiff_of_subset hle]
        have hoff : off (m a) = (F (m a - 1)).card := by simp [off, hm0]
        have hoff' : off (m a + 1) = (F (m a)).card := off_succ (m a)
        rw [hoff, hoff']
    have hlt : within a < off (m a + 1) - off (m a) := by
      rw [← hcard]; exact hwithin_lt a
    have hmono_off := off_mono (Nat.le_succ (m a))
    simp only [rank]
    omega
  have hrank_lt_of_m_lt {a b : α} (h : m a < m b) : rank a < rank b := by
    calc rank a < off (m a + 1) := hrank_lt_succ a
      _ ≤ off (m b) := off_mono (Nat.succ_le_of_lt h)
      _ ≤ rank b := Nat.le_add_right _ _
  have hrank_lt_of_same_m {a b : α} (hm : m a = m b) (hab : a < b) : rank a < rank b := by
    have hsub : (F (m a)).filter (fun c => m c = m a ∧ c < a) ⊂
        (F (m b)).filter (fun c => m c = m b ∧ c < b) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun c hc => ?_, ?_⟩
      · simp only [Finset.mem_filter] at hc ⊢
        exact ⟨(hmono (le_of_eq hm) hc.1), hc.2.1.trans hm, hc.2.2.trans hab⟩
      · intro heq
        have ha_mem : a ∈ (F (m b)).filter (fun c => m c = m b ∧ c < b) := by
          refine Finset.mem_filter.2 ⟨?_, ?_⟩
          · rw [← hm]; exact hm_mem a
          · exact ⟨hm, hab⟩
        rw [← heq] at ha_mem
        simp only [Finset.mem_filter] at ha_mem
        exact lt_irrefl a ha_mem.2.2
    have hcard : within a < within b := Finset.card_lt_card hsub
    simp only [rank, hm] at hcard ⊢
    omega
  have rank_inj : Function.Injective rank := by
    intro a b hab
    rcases lt_trichotomy (m a) (m b) with hlt | heq | hgt
    · have := hrank_lt_of_m_lt hlt; omega
    · rcases lt_trichotomy a b with hab' | rfl | hba
      · have := hrank_lt_of_same_m heq hab'; omega
      · rfl
      · have := hrank_lt_of_same_m heq.symm hba; omega
    · have := hrank_lt_of_m_lt hgt; omega
  have hF_image (n : ℕ) : (F n).image rank = Finset.range (F n).card := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rw [Finset.mem_range]
      obtain ⟨a, haF, rfl⟩ := Finset.mem_image.1 hr
      have hlt : rank a < off (m a + 1) := hrank_lt_succ a
      have hmle : m a ≤ n := (mem_iff a n).1 haF
      calc rank a < off (m a + 1) := hlt
        _ ≤ off (n + 1) := off_mono (Nat.succ_le_succ hmle)
        _ = (F n).card := off_succ n
    · simp [Finset.card_image_of_injective _ rank_inj]
  let A : Set ℕ := Set.range rank
  have hA_inf : A.Infinite := Set.infinite_range_of_injective rank_inj
  have : Infinite A := hA_inf.to_subtype
  let rankEquiv : α ≃ A :=
    Equiv.ofBijective (fun a : α => (⟨rank a, ⟨a, rfl⟩⟩ : A))
      ⟨fun a b h => rank_inj (congrArg Subtype.val h),
        by rintro ⟨r, a, rfl⟩; exact ⟨a, rfl⟩⟩
  let ord : ℕ ≃o A := Nat.Subtype.orderIsoOfNat A
  let e : ℕ ≃ α := ord.toEquiv.trans rankEquiv.symm
  have hinit_set : ∀ n : ℕ, Set.Iio (F n).card ⊆ A := by
    intro n k hk
    have hk' : k ∈ Finset.range (F n).card := Finset.mem_range.2 hk
    rw [← hF_image n] at hk'
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hk'
    exact ⟨a, rfl⟩
  have hord_lt_iff (n : ℕ) (k : ℕ) : (ord k).val < (F n).card ↔ k < (F n).card := by
    let c := (F n).card
    have hsub : Set.Iio c ⊆ A := hinit_set n
    have hordfix : ∀ i < c, (ord i).val = i := by
      intro i hi
      induction i with
      | zero =>
        by_contra hne
        have hmem0 : (0 : ℕ) ∈ A := hsub (Set.mem_Iio.2 hi)
        obtain ⟨j, hj0⟩ := ord.surjective ⟨0, hmem0⟩
        have hle : (ord 0).val ≤ (ord j).val := ord.monotone (Nat.zero_le j)
        rw [show (ord j).val = 0 from congrArg Subtype.val hj0] at hle
        have hpos : 0 < (ord 0).val := Nat.pos_of_ne_zero hne
        omega
      | succ i ih =>
        have hic : i < c := by omega
        have hih := ih hic
        have hleq : (ord i).val ≤ (ord (i + 1)).val := ord.monotone (Nat.le_succ i)
        rw [hih] at hleq
        by_contra hne
        have hstrict : i < (ord (i + 1)).val := by
          have hlt : (ord i).val < (ord (i + 1)).val := ord.strictMono (Nat.lt_succ_self i)
          rw [hih] at hlt
          exact hlt
        have hgt : i + 1 < (ord (i + 1)).val := by
          have hne' : i + 1 ≠ (ord (i + 1)).val := by
            intro h; exact hne h.symm
          omega
        have hmem_next : (i + 1 : ℕ) ∈ A := hsub (Set.mem_Iio.2 (by omega))
        obtain ⟨j, hj⟩ := ord.surjective ⟨i + 1, hmem_next⟩
        have hji : j < i + 1 := by
          by_contra hge
          have hvalle : (ord (i + 1)).val ≤ (ord j).val :=
            ord.monotone (show i + 1 ≤ j from le_of_not_gt hge)
          rw [show (ord j).val = i + 1 from congrArg Subtype.val hj] at hvalle
          omega
        have hij : i < j := by
          by_contra hle
          have hvalle : (ord j).val ≤ (ord i).val :=
            ord.monotone (show j ≤ i from le_of_not_gt hle)
          rw [show (ord j).val = i + 1 from congrArg Subtype.val hj, hih] at hvalle
          omega
        omega
    constructor
    · intro hlt
      by_contra hk
      have hkc : c ≤ k := le_of_not_gt hk
      have hmaps : ∀ j ∈ Finset.range (k + 1), (ord j).val ∈ Finset.range c := by
        intro j hj
        rw [Finset.mem_range] at hj ⊢
        exact lt_of_le_of_lt (ord.monotone (Nat.lt_succ_iff.1 hj)) hlt
      have hcard := Finset.card_le_card_of_injOn (fun j => (ord j).val) hmaps
        (fun j _ l _ h => ord.injective (Subtype.ext h))
      rw [Finset.card_range, Finset.card_range] at hcard
      omega
    · intro hk
      rw [hordfix k hk]
      exact hk
  have he_prop (k : ℕ) (n : ℕ) : e k ∈ F n ↔ k < (F n).card := by
    have hrank_e : rank (e k) = (ord k).val := by
      have h1 : rankEquiv (e k) = ord k := by
        change rankEquiv (rankEquiv.symm (ord k)) = ord k
        exact Equiv.apply_symm_apply _ _
      exact congrArg Subtype.val h1
    have hmem_rank : e k ∈ F n ↔ rank (e k) < off (n + 1) := by
      constructor
      · intro h
        have hmle : m (e k) ≤ n := (mem_iff (e k) n).1 h
        calc rank (e k) < off (m (e k) + 1) := hrank_lt_succ _
          _ ≤ off (n + 1) := off_mono (Nat.succ_le_succ hmle)
      · intro h
        have hmle : m (e k) ≤ n := by
          by_contra hgt
          have hle : n + 1 ≤ m (e k) := Nat.succ_le_of_lt (lt_of_not_ge hgt)
          have hoff := off_mono hle
          have hlow : off (m (e k)) ≤ rank (e k) := Nat.le_add_right _ _
          omega
        exact (mem_iff (e k) n).2 hmle
    rw [hmem_rank, hrank_e, off_succ]
    exact hord_lt_iff n k
  refine ⟨e, fun n k => he_prop k n⟩

section Truncation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- For independent random vectors `f i` and pairwise disjoint finite sets `B k` of indices, the
families `(f i)_{i ∈ B k}` are independent. -/
lemma iIndepFun_restrict_of_disjoint {κ ι : Type*} [Fintype κ]
    {f : ι → Ω → EuclideanSpace ℝ (Fin d)} (hf : ∀ i, Measurable (f i)) (hind : iIndepFun f P)
    {B : κ → Finset ι} (hdisj : ∀ k l, k ≠ l → Disjoint (B k : Set ι) (B l : Set ι)) :
    iIndepFun (fun (k : κ) (ω : Ω) (s : {s : ι // s ∈ B k}) => f s.1 ω) P := by
  classical
  let μ : ι → Measure (EuclideanSpace ℝ (Fin d)) := fun s => P.map (f s)
  let T : Ω → (ι → EuclideanSpace ℝ (Fin d)) := fun ω s => f s ω
  have hTmeas : Measurable T := measurable_pi_iff.2 hf
  have hTlaw : P.map T = Measure.infinitePi μ := by
    simpa [T, μ] using (ProbabilityTheory.iIndepFun.map_fun_eq_infinitePi_map (P := P) hf hind)
  let Y : (k : κ) → Ω → ({s : ι // s ∈ B k} → EuclideanSpace ℝ (Fin d)) :=
    fun k ω s => f s.1 ω
  have hYmeas : ∀ k, Measurable (Y k) := fun k => measurable_pi_iff.2 fun s => hf s.1
  let π : (Σ k : κ, {s : ι // s ∈ B k}) → ι := fun p => p.2.1
  have hπinj : Function.Injective π := by
    rintro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ hpq
    dsimp [π] at hpq
    have hk : k₁ = k₂ := by
      by_contra hne
      exact (Set.disjoint_left.mp (hdisj k₁ k₂ hne)) s₁.2 (hpq ▸ s₂.2)
    subst hk
    congr 1
    exact Subtype.ext hpq
  let Xtype : (k : κ) → {s : ι // s ∈ B k} → Type _ := fun _ _ => EuclideanSpace ℝ (Fin d)
  let pc : ((p : (k : κ) × {s : ι // s ∈ B k}) → EuclideanSpace ℝ (Fin d)) ≃ᵐ
      ((k : κ) → {s : ι // s ∈ B k} → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEquiv.piCurry Xtype
  let restr : (ι → EuclideanSpace ℝ (Fin d)) →
      ((p : (k : κ) × {s : ι // s ∈ B k}) → EuclideanSpace ℝ (Fin d)) :=
    fun x p => x (π p)
  let Ψ : (ι → EuclideanSpace ℝ (Fin d)) →
      ((k : κ) → {s : ι // s ∈ B k} → EuclideanSpace ℝ (Fin d)) := fun x k s => x s.1
  have hΨ : Ψ = pc ∘ restr := by
    funext x k s
    rfl
  have hrestr_meas : Measurable restr :=
    measurable_pi_iff.2 fun p => (measurable_pi_apply (π p)).comp measurable_id
  have hpc_meas : Measurable pc := pc.measurable
  have hYcomp : (fun ω k => Y k ω) = Ψ ∘ T := by
    funext ω k s
    rfl
  have hrestr_law : (Measure.infinitePi μ).map restr =
      Measure.infinitePi (fun p : (k : κ) × {s : ι // s ∈ B k} => μ p.2.1) := by
    simpa [restr, π, μ] using
      (Measure.map_infinitePi_infinitePi_of_inj (P := μ) (f := π) hπinj)
  have hcurry_law : Measure.map pc
      (Measure.infinitePi (fun p : (k : κ) × {s : ι // s ∈ B k} => μ p.2.1)) =
      Measure.infinitePi (fun k : κ =>
        Measure.infinitePi (fun s : {s : ι // s ∈ B k} => μ s.1)) := by
    simpa [pc, Xtype] using
      (Measure.infinitePi_map_piCurry (X := Xtype) (μ := fun k (s : {s : ι // s ∈ B k}) => μ s.1))
  have hLHS : (P.map fun ω k => Y k ω) =
      Measure.infinitePi (fun k : κ =>
        Measure.infinitePi (fun s : {s : ι // s ∈ B k} => μ s.1)) := by
    have hΨmeas : Measurable Ψ := by
      refine measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun s => ?_
      exact measurable_pi_apply s.1
    calc (P.map fun ω k => Y k ω) = (P.map T).map Ψ := by
          rw [hYcomp]
          rw [← Measure.map_map hΨmeas hTmeas]
      _ = (Measure.infinitePi μ).map Ψ := by rw [hTlaw]
      _ = ((Measure.infinitePi μ).map restr).map pc := by
          rw [hΨ, ← Measure.map_map hpc_meas hrestr_meas]
      _ = (Measure.infinitePi (fun p : (k : κ) × {s : ι // s ∈ B k} => μ p.2.1)).map pc := by
          rw [hrestr_law]
      _ = Measure.infinitePi (fun k : κ =>
            Measure.infinitePi (fun s : {s : ι // s ∈ B k} => μ s.1)) := hcurry_law
  have hRHS_k (k : κ) : P.map (Y k) =
      Measure.infinitePi (fun s : {s : ι // s ∈ B k} => μ s.1) := by
    let ev : (ι → EuclideanSpace ℝ (Fin d)) → ({s : ι // s ∈ B k} → EuclideanSpace ℝ (Fin d)) :=
      fun x s => x s.1
    have hev_meas : Measurable ev := measurable_pi_iff.2 fun s => measurable_pi_apply s.1
    have hYk : Y k = ev ∘ T := by
      funext ω s
      rfl
    calc P.map (Y k) = (P.map T).map ev := by
          rw [hYk, ← Measure.map_map hev_meas hTmeas]
      _ = (Measure.infinitePi μ).map ev := by rw [hTlaw]
      _ = Measure.infinitePi (fun s : {s : ι // s ∈ B k} => μ s.1) := by
          simpa [ev] using
            (Measure.map_infinitePi_infinitePi_of_inj (P := μ) (f := Subtype.val) Subtype.val_injective)
  have hRHS : Measure.pi (fun k => P.map (Y k)) =
      Measure.infinitePi (fun k : κ =>
        Measure.infinitePi (fun s : {s : ι // s ∈ B k} => μ s.1)) := by
    rw [show Measure.pi (fun k => P.map (Y k)) =
        Measure.pi (fun k : κ => Measure.infinitePi (fun s : {s : ι // s ∈ B k} => μ s.1)) by
      congr 1; funext k; exact hRHS_k k]
    exact (Measure.infinitePi_eq_pi (fun k : κ => Measure.infinitePi (fun s : {s : ι // s ∈ B k} => μ s.1))).symm
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hYmeas k).aemeasurable)).2 ?_
  rw [hLHS, hRHS]

/-- Reindex a sum over a filter of a finset as a sum over the subtype finset. -/
private lemma sum_filter_eq_sum_subtype {α M : Type*} [AddCommMonoid M] {p : α → Prop}
    [DecidablePred p] (s : Finset α) (f : α → M) :
    ∑ x ∈ s.filter p, f x = ∑ x ∈ s.subtype p, f x.1 := by
  rw [← Finset.subtype_map (s := s) p, Finset.sum_map]
  rfl

/-- Reindex a sum over `Finset.range (F n).card` by an enumeration whose initial segments are the
`F n`. -/
private lemma sum_range_card_eq_sum_finset {S M : Type*} [AddCommMonoid M] {F : ℕ → Finset S}
    {e : ℕ ≃ S} (he : ∀ n k, e k ∈ F n ↔ k < (F n).card) (n : ℕ) (f : S → M) :
    ∑ k ∈ Finset.range (F n).card, f (e k) = ∑ s ∈ F n, f s := by
  refine Finset.sum_bij (fun k _ => e k) ?_ ?_ ?_ ?_
  · intro k hk
    exact (he n k).2 (Finset.mem_range.1 hk)
  · intro k₁ _ k₂ _ h
    exact e.injective h
  · intro s hs
    refine ⟨e.symm s, ?_, by simp⟩
    rw [Finset.mem_range]
    have : e (e.symm s) ∈ F n := by simpa using hs
    exact (he n (e.symm s)).1 this
  · intro k _
    rfl

/-- Projecting a symmetrized law onto a coordinate equals the law of the coordinate difference on
the product space. -/
private lemma symmetrizedLaw_map_coord {μ : Measure (EuclideanSpace ℝ (Fin d))} (i : Fin d) :
    (symmetrizedLaw μ).map (fun x : EuclideanSpace ℝ (Fin d) => x i) =
      (μ.prod μ).map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 i - p.2 i) := by
  unfold symmetrizedLaw
  have hsub : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 - p.2 := by
    fun_prop
  have hproj : Measurable fun x : EuclideanSpace ℝ (Fin d) => x i :=
    (show Continuous fun x : EuclideanSpace ℝ (Fin d) => x i from by fun_prop).measurable
  rw [Measure.map_map hproj hsub]
  congr 1

/-- The coordinate projection of the symmetrized law of a finite sum is the law of the ordered
coordinate sum over the corresponding initial segment. -/
private lemma symmetrizedLaw_sum_map_coord {D : Set ℝ≥0} {p : D → Prop} [DecidablePred p]
    {ξ : D → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ s, Measurable (ξ s))
    {Dn : ℕ → Finset D} {n : ℕ} {e : ℕ ≃ {s : D // p s}}
    (he : ∀ n k, e k ∈ (Dn n).subtype p ↔ k < ((Dn n).subtype p).card) (i : Fin d) :
    (symmetrizedLaw (P.map fun ω ↦
      ∑ s ∈ (Dn n).filter p, (ξ s ω - truncMeanOf (ξ s) P 1))).map
        (fun x : EuclideanSpace ℝ (Fin d) => x i) =
      (P.prod P).map (fun r : Ω × Ω =>
        ∑ k ∈ Finset.range (((Dn n).subtype p).card),
          (ξ (e k).1 r.1 i - ξ (e k).1 r.2 i)) := by
  classical
  let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    ∑ s ∈ (Dn n).filter p, (ξ s ω - truncMeanOf (ξ s) P 1)
  have hYmeas : Measurable Y := by
    refine Finset.measurable_sum _ fun s _ => ?_
    exact (hξ s).sub measurable_const
  have hYcoord (ω : Ω) :
      Y ω i = ∑ k ∈ Finset.range (((Dn n).subtype p).card),
        (ξ (e k).1 ω i - truncMeanOf (ξ (e k).1) P 1 i) := by
    have h1 : Y ω = ∑ s ∈ (Dn n).subtype p,
        (ξ s.1 ω - truncMeanOf (ξ s.1) P 1) := by
      unfold Y
      rw [sum_filter_eq_sum_subtype]
    rw [h1]
    change EuclideanSpace.proj (𝕜 := ℝ) i
      (∑ s ∈ Finset.subtype p (Dn n), (ξ s.1 ω - truncMeanOf (ξ s.1) P 1)) = _
    rw [map_sum]
    simpa [EuclideanSpace.coe_proj] using
      (sum_range_card_eq_sum_finset he n
        (fun s : {s : D // p s} => (ξ s.1 ω - truncMeanOf (ξ s.1) P 1) i)).symm
  rw [symmetrizedLaw_map_coord i]
  change Measure.map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 i - p.2 i)
    ((P.map Y).prod (P.map Y)) = _
  rw [Measure.map_prod_map P P hYmeas hYmeas]
  have hsubcoord : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      p.1 i - p.2 i := by
    have hproj : Measurable fun x : EuclideanSpace ℝ (Fin d) => x i :=
      (show Continuous fun x : EuclideanSpace ℝ (Fin d) => x i from by fun_prop).measurable
    exact (hproj.comp measurable_fst).sub (hproj.comp measurable_snd)
  rw [Measure.map_map hsubcoord (hYmeas.prodMap hYmeas)]
  congr 1
  funext r
  change Y r.1 i - Y r.2 i = _
  rw [hYcoord r.1, hYcoord r.2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

/-- Let `ξ_s` be independent random vectors. If the symmetrized laws of the centered partial sums up
to time `t` are tight, then the expectations of `(ξ_s i - ξ'_s i)² ∧ 1`, for an independent copy
`ξ'`, have a finite sum over the sites `s ≤ t`. -/
lemma tsum_lintegral_symmetrized_sq_lt_top {D : Set ℝ≥0}
    {ξ : D → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ s, Measurable (ξ s)) (hindep : iIndepFun ξ P)
    {Dn : ℕ → Finset D} (hmono : Monotone Dn) (hDn : ∀ s, ∃ n, s ∈ Dn n) (t : ℝ≥0)
    (htight : IsTightMeasureSet (Set.range fun n ↦ symmetrizedLaw
      (P.map fun ω ↦ ∑ s ∈ (Dn n).filter fun s : D ↦ (s : ℝ≥0) ≤ t,
        (ξ s ω - truncMeanOf (ξ s) P 1)))) (i : Fin d) :
    (∑' s : {s : D // (s : ℝ≥0) ≤ t},
      ENNReal.ofReal (∫ r : Ω × Ω, min ((ξ s.1 r.1 i - ξ s.1 r.2 i) ^ 2) 1 ∂(P.prod P))) < ∞ := by
  classical
  let p : D → Prop := fun s => (s : ℝ≥0) ≤ t
  let S : Set D := {s : D | p s}
  let Q := P.prod P
  let F : ℕ → Finset S := fun n => (Dn n).subtype p
  have hFmono : Monotone F := fun m n h => Finset.subtype_mono (hmono h)
  have hFcover : ∀ s : S, ∃ n, s ∈ F n := fun s => by
    obtain ⟨n, hn⟩ := hDn s.1
    exact ⟨n, Finset.mem_subtype.2 hn⟩
  by_cases hSfin : S.Finite
  · have : Fintype S := hSfin.fintype
    change ∑' s : S, ENNReal.ofReal
      (∫ r : Ω × Ω, min ((ξ s.1 r.1 i - ξ s.1 r.2 i) ^ 2) 1 ∂Q) < ∞
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun s _ => ENNReal.ofReal_lt_top
  · have hSinf : S.Infinite := Set.not_finite.1 hSfin
    have : Infinite S := hSinf.to_subtype
    obtain ⟨e, he⟩ := exists_equiv_of_monotone_finset F hFmono hFcover
    let η : ℕ → Ω × Ω → ℝ := fun k r => ξ (e k).1 r.1 i - ξ (e k).1 r.2 i
    have hcoord_meas (s : D) : Measurable fun ω : Ω => ξ s ω i :=
      (show Continuous fun x : EuclideanSpace ℝ (Fin d) => x i from by fun_prop).measurable.comp (hξ s)
    have hηmeas : ∀ k, Measurable (η k) := by
      intro k
      exact (hcoord_meas (e k).1).comp measurable_fst |>.sub
        ((hcoord_meas (e k).1).comp measurable_snd)
    have hseq_ind : iIndepFun (fun k : ℕ => fun ω : Ω => ξ (e k).1 ω) P := by
      refine hindep.precomp ?_
      intro k₁ k₂ h
      have : e k₁ = e k₂ := Subtype.ext h
      exact e.injective this
    have hηind : iIndepFun η Q := by
      rw [iIndepFun_iff_finset]
      intro s
      have hs : iIndepFun (fun k : s => fun ω : Ω => ξ (e k.1).1 ω) P := hseq_ind.restrict s
      have hsub := iIndepFun_sub_prod (fun k : s => (hξ (e k.1).1).aemeasurable) hs
      refine hsub.comp (fun _ (x : EuclideanSpace ℝ (Fin d)) => x i) ?_
      intro k
      exact (show Continuous fun x : EuclideanSpace ℝ (Fin d) => x i from by fun_prop).measurable
    have hηsymm : ∀ k, IdentDistrib (η k) (fun r : Ω × Ω => -η k r) Q Q := by
      intro k
      refine IdentDistrib.mk (hηmeas k).aemeasurable (hηmeas k).neg.aemeasurable ?_
      have hswap : MeasurePreserving Prod.swap Q Q := by
        simpa [Q] using Measure.measurePreserving_swap (μ := P) (ν := P)
      have h2 : Measure.map (fun r : Ω × Ω => η k (Prod.swap r)) Q = Measure.map (η k) Q := by
        change Measure.map (η k ∘ Prod.swap) Q = Measure.map (η k) Q
        rw [← Measure.map_map (hηmeas k) measurable_swap, hswap.map_eq]
      have h3 : (fun r : Ω × Ω => η k (Prod.swap r)) = fun r => -η k r := by
        funext r
        simp [η]
      rw [h3] at h2
      exact h2.symm
    by_contra hnot
    have htop : (∑' s : S, ENNReal.ofReal
        (∫ r : Ω × Ω, min ((ξ s.1 r.1 i - ξ s.1 r.2 i) ^ 2) 1 ∂Q)) = ⊤ :=
      top_unique (le_of_not_gt hnot)
    let a : ℕ → ℝ := fun k => ∫ r : Ω × Ω, min ((η k r) ^ 2) 1 ∂Q
    have hnotsum : ¬ Summable a := by
      intro hsum
      have hsum_nn : ∀ k, 0 ≤ a k :=
        fun k => integral_nonneg fun r => le_min (sq_nonneg _) zero_le_one
      have hfin : (∑' k, ENNReal.ofReal (a k)) < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hsum_nn hsum]
        exact ENNReal.ofReal_lt_top
      have hreindex : (∑' k, ENNReal.ofReal (a k)) =
          ∑' s : S, ENNReal.ofReal
            (∫ r : Ω × Ω, min ((ξ s.1 r.1 i - ξ s.1 r.2 i) ^ 2) 1 ∂Q) := by
        rw [← e.tsum_eq (fun s : S => ENNReal.ofReal
          (∫ r : Ω × Ω, min ((ξ s.1 r.1 i - ξ s.1 r.2 i) ^ 2) 1 ∂Q))]
      rw [hreindex, htop] at hfin
      exact lt_irrefl _ hfin
    have hiff := Kallenberg.ae_square_sum_finite_iff_summable_truncated_second_moments
      hηmeas hηind hηsymm
    have hfail : ¬ ∀ᵐ r ∂Q, (∑' k, ENNReal.ofReal ((η k r) ^ 2)) < ∞ := by
      intro h
      exact hnotsum (by simpa [a] using hiff.1 h)
    let Ysum : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω =>
      ∑ s ∈ (Dn n).filter p, (ξ s ω - truncMeanOf (ξ s) P 1)
    let μn : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun n => P.map (Ysum n)
    have htight' : IsTightMeasureSet (Set.range fun n => symmetrizedLaw (μn n)) := by
      simpa [μn, Ysum, p] using htight
    let proj : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x i
    have hproj_cont : Continuous proj := by fun_prop
    have htight_coord : IsTightMeasureSet (Set.range fun n => (symmetrizedLaw (μn n)).map proj) := by
      refine (htight'.map hproj_cont).subset ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨symmetrizedLaw (μn n), ⟨n, rfl⟩, rfl⟩
    obtain ⟨K, hKcompact, hK⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight_coord)
        ((1 : ℝ≥0∞) / 2) (by norm_num)
    obtain ⟨R, hKR⟩ := hKcompact.isBounded.subset_closedBall (0 : ℝ)
    let r0 : ℝ := |R| + 1
    have hr0_pos : 0 < r0 := by positivity
    have hdiv := Kallenberg.symmetric_partial_sums_diverge_in_probability
      hηmeas hηind hηsymm hfail r0 hr0_pos
    obtain ⟨N0, hN0⟩ := eventually_atTop.1
      (hdiv.eventually (Ioi_mem_nhds (show ((1 : ℝ≥0∞) / 2) < 1 by norm_num)))
    have hc_unbounded : ∀ M, ∃ n, M ≤ (F n).card := by
      intro M
      choose nf hnf using fun k : Fin (M + 1) => hFcover (e k)
      let N := Finset.univ.sup nf
      refine ⟨N, ?_⟩
      have hsub : (Finset.univ.image (fun k : Fin (M + 1) => e k)) ⊆ F N := by
        intro s hs
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hs
        exact hFmono (Finset.le_sup (f := nf) (Finset.mem_univ k)) (hnf k)
      have hcard := Finset.card_le_card hsub
      have hinj : Function.Injective (fun k : Fin (M + 1) => e (k : ℕ)) :=
        fun a b h => Fin.ext (e.injective h)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨n, hn⟩ := hc_unbounded (N0 + 1)
    have hcpos : 0 < (F n).card := by omega
    let m := (F n).card - 1
    have hmN : N0 ≤ m := by omega
    have hcard_eq : m + 1 = (F n).card := by omega
    have hprob_gt : ((1 : ℝ≥0∞) / 2) <
        Q {r : Ω × Ω | r0 < |∑ k ∈ Finset.range ((F n).card), η k r|} := by
      have := hN0 m hmN
      simpa [hcard_eq] using this
    have hmapeq := symmetrizedLaw_sum_map_coord (P := P) (p := p) hξ (Dn := Dn) (n := n) he i
    have hmapeq' : (symmetrizedLaw (μn n)).map proj =
        Q.map (fun r : Ω × Ω => ∑ k ∈ Finset.range ((F n).card), η k r) := by
      simpa [μn, Ysum, proj, η, Q, F] using hmapeq
    have hmeas_sum : Measurable fun r : Ω × Ω => ∑ k ∈ Finset.range ((F n).card), η k r :=
      Finset.measurable_sum _ fun k _ => hηmeas k
    have hmeas_set : MeasurableSet {x : ℝ | r0 < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hprob_n_gt : ((1 : ℝ≥0∞) / 2) <
        (symmetrizedLaw (μn n)).map proj {x : ℝ | r0 < |x|} := by
      rw [hmapeq', Measure.map_apply hmeas_sum hmeas_set]
      exact hprob_gt
    have hsubset : {x : ℝ | r0 < |x|} ⊆ Kᶜ := by
      intro x hx hxK
      have hdist : dist x 0 ≤ R := by
        have := hKR hxK
        simpa [Metric.mem_closedBall] using this
      rw [Real.dist_eq, sub_zero] at hdist
      have hle : |x| ≤ R := hdist
      have hRle : R ≤ |R| := le_abs_self R
      have : r0 < |x| := hx
      dsimp [r0] at this
      linarith
    have hprob_le : (symmetrizedLaw (μn n)).map proj {x : ℝ | r0 < |x|} ≤
        ((1 : ℝ≥0∞) / 2) := by
      refine (measure_mono hsubset).trans ?_
      exact hK ((symmetrizedLaw (μn n)).map proj) ⟨n, rfl⟩
    exact (not_lt_of_ge hprob_le) hprob_n_gt

/-- If almost surely only finitely many of the independent random vectors `ξ_s`, `s ≤ t`, have norm
larger than `1`, then the probabilities `P(|ξ_s| > 1)`, `s ≤ t`, have a finite sum. -/
lemma tsum_measure_one_lt_norm_lt_top {D : Set ℝ≥0} (hD : D.Countable)
    {ξ : D → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ s, Measurable (ξ s)) (hindep : iIndepFun ξ P)
    (hlarge : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, {s : D | (s : ℝ≥0) ≤ t ∧ 1 < ‖ξ s ω‖}.Finite) (t : ℝ≥0) :
    ∑' s : {s : D // (s : ℝ≥0) ≤ t}, P {ω | 1 < ‖ξ s.1 ω‖} < ∞ := by
  classical
  let S : Set D := {s : D | (s : ℝ≥0) ≤ t}
  have : Countable D := hD
  by_cases hSfin : S.Finite
  · have : Fintype S := hSfin.fintype
    change ∑' s : S, P {ω | 1 < ‖ξ s.1 ω‖} < ∞
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun s _ => lt_top_iff_ne_top.2 (measure_ne_top P _)
  · have hSinf : S.Infinite := Set.not_finite.1 hSfin
    have : Infinite S := hSinf.to_subtype
    let : Denumerable S := Classical.choice (nonempty_denumerable S)
    let e : S ≃ ℕ := Denumerable.eqv S
    let site : ℕ → D := fun n => (e.symm n).1
    have hd_inj : Function.Injective site := by
      intro m n hmn
      have : e.symm m = e.symm n := Subtype.ext hmn
      exact e.symm.injective this
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n => ξ (site n)
    have hXmeas : ∀ n, Measurable (X n) := fun n => hξ (site n)
    have hXind : iIndepFun X P := hindep.precomp hd_inj
    let B : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < ‖x‖}
    have hB : MeasurableSet B := measurableSet_lt measurable_const continuous_norm.measurable
    let A : ℕ → Set Ω := fun n => X n ⁻¹' B
    have hAmeas : ∀ n, MeasurableSet (A n) := fun n => hXmeas n hB
    have hAind : iIndepSet A P :=
      ProbabilityTheory.iIndepFun.iIndepSet_preimage hXmeas hXind (fun _ => hB)
    have hseq_lt : (∑' n, P (A n)) < ∞ := by
      by_contra hnot
      have htop : (∑' n, P (A n)) = ∞ := top_unique (le_of_not_gt hnot)
      have hone := measure_limsup_eq_one hAmeas hAind htop
      have hzero : P (limsup A atTop) = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hlarge] with ω hω
        intro hmem
        have hF : {s : D | (s : ℝ≥0) ≤ t ∧ 1 < ‖ξ s ω‖}.Finite := hω t
        let I : Set ℕ := {n | ω ∈ A n}
        have hI_sub : I ⊆ site ⁻¹' (hF.toFinset : Set D) := by
          intro n hn
          rw [Set.mem_preimage]
          have hmemF : site n ∈ ({s : D | (s : ℝ≥0) ≤ t ∧ 1 < ‖ξ s ω‖} : Set D) :=
            ⟨(e.symm n).2, hn⟩
          simpa [Set.Finite.mem_toFinset] using hmemF
        have hI_fin : I.Finite :=
          (hF.toFinset.finite_toSet.preimage (fun x _ y _ h => hd_inj h)).subset hI_sub
        have hfreq : ∃ᶠ n in atTop, n ∈ I := by
          rw [limsup_eq_iInf_iSup_of_nat] at hmem
          simp only [Set.iInf_eq_iInter, Set.mem_iInter, Set.iSup_eq_iUnion,
            Set.mem_iUnion] at hmem
          rw [Filter.frequently_atTop]
          intro a
          obtain ⟨b, hb, hbI⟩ := hmem a
          exact ⟨b, hb, hbI⟩
        obtain ⟨M, hM⟩ := hI_fin.bddAbove
        obtain ⟨n, hnM, hnI⟩ := Filter.frequently_atTop.1 hfreq (M + 1)
        exact not_lt_of_ge hnM (Nat.lt_succ_of_le (hM hnI))
      rw [hzero] at hone
      exact zero_ne_one hone
    -- reindex the sum over S by ℕ
    have hsum_eq : (∑' n, P (A n)) =
        ∑' s : S, P {ω | 1 < ‖ξ s.1 ω‖} := by
      have h := e.tsum_eq (fun n : ℕ => P {ω | 1 < ‖ξ (e.symm n).1 ω‖})
      have hleft : (fun c : S => P {ω | 1 < ‖ξ (e.symm (e c)).1 ω‖}) =
          fun c : S => P {ω | 1 < ‖ξ c.1 ω‖} := by
        funext c; rw [Equiv.symm_apply_apply]
      rw [hleft] at h
      simpa [A, X, site, B] using h.symm
    change ∑' s : S, P {ω | 1 < ‖ξ s.1 ω‖} < ∞
    rw [← hsum_eq]
    exact hseq_lt

end Truncation

end Kallenberg.Internal.LevyProcesses
