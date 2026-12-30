/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions

/-! # DyadicGrid

The dyadic grid partition of the unit interval, its pullback to measurable spaces, and the resulting
cell measures, refinements, and combinatorial counts. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval Asymptotics

namespace Kallenberg.Internal.PointProcesses

/-- The `i`-th partition point of the unit interval lies in the unit interval. -/
private lemma gridPoint_le_one {N i : ℕ} [NeZero N] (hi : i ≤ N) :
    (i : ℝ) / N ≤ 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  rw [div_le_one hNpos]
  exact_mod_cast hi

/-- The `i`-th point of the equal partition of the unit interval into `N` parts. -/
noncomputable def gridPoint (N : ℕ) [NeZero N] (i : ℕ) (hi : i ≤ N) : I :=
  ⟨(i : ℝ) / N, div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N), by
    rw [div_le_one (by exact_mod_cast (NeZero.pos N))]
    exact_mod_cast hi⟩

@[local simp] private lemma gridPoint_val {N i : ℕ} [NeZero N] (hi : i ≤ N) :
    (gridPoint N i hi : ℝ) = (i : ℝ) / N := rfl

/-- The `i`-th interval of the equal partition of the unit interval into `N` parts. -/
noncomputable def gridInterval (N : ℕ) [NeZero N] (i : Fin N) : Set I :=
  if h : i.val + 1 < N then
    Set.Ico (gridPoint N i.val (le_of_lt i.isLt))
      (gridPoint N (i.val + 1) (le_of_lt h))
  else
    Set.Ici (gridPoint N i.val (le_of_lt i.isLt))

private lemma measurableSet_gridInterval (N : ℕ) [NeZero N] (i : Fin N) :
    MeasurableSet (gridInterval N i) := by
  by_cases h : i.val + 1 < N
  · simp only [gridInterval, h, dite_true]
    exact measurableSet_Ico
  · simp only [gridInterval, h, dite_false]
    exact measurableSet_Ici

private lemma volume_gridInterval (N : ℕ) [NeZero N] (i : Fin N) :
    volume (gridInterval N i) = ENNReal.ofReal (1 / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
    linarith
  have hcast : ((i.val + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1 := by norm_num
  by_cases h : i.val + 1 < N
  · simp only [gridInterval, h, dite_true]
    rw [unitInterval.volume_Ico, gridPoint_val, gridPoint_val, hcast]
    congr 1
    field_simp
    ring
  · have hi_eq : i.val + 1 = N := by omega
    simp only [gridInterval, h, dite_false]
    rw [unitInterval.volume_Ici, gridPoint_val]
    congr 1
    have hNcast : ((i.val + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hi_eq
    rw [hcast] at hNcast
    field_simp
    linarith

/-- The index of the partition interval of the unit interval containing a point. -/
noncomputable def gridIndex (N : ℕ) [NeZero N] (u : I) : Fin N :=
  ⟨min (N - 1) ⌊(u : ℝ) * N⌋₊, by
    have hN : 0 < N := NeZero.pos N
    omega⟩

private lemma mem_gridInterval_gridIndex (N : ℕ) [NeZero N] (u : I) :
    u ∈ gridInterval N (gridIndex N u) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have hNnat : 0 < N := NeZero.pos N
  let i : ℕ := min (N - 1) ⌊(u : ℝ) * N⌋₊
  have hi_lt : i < N := by dsimp [i]; have := min_le_left (N - 1) ⌊(u : ℝ) * N⌋₊; omega
  have hi_le_floor : i ≤ ⌊(u : ℝ) * N⌋₊ := min_le_right _ _
  have hi_le : i ≤ N - 1 := min_le_left _ _
  have hidx : gridIndex N u = ⟨i, hi_lt⟩ := Fin.ext rfl
  rw [hidx]
  by_cases htop : (u : ℝ) = 1
  · have hi_eq : i = N - 1 := by
      have hfloor : ⌊(u : ℝ) * N⌋₊ = N := by
        rw [htop, one_mul, Nat.floor_natCast]
      dsimp [i]
      omega
    have hnot : ¬ (⟨i, hi_lt⟩ : Fin N).val + 1 < N := by
      change ¬ (i + 1 < N); omega
    rw [gridInterval, dite_eq_right hnot]
    simp only [Set.mem_Ici]
    change (gridPoint N i (by omega) : ℝ) ≤ (u : ℝ)
    rw [gridPoint_val, htop]
    have hNcast : (i : ℝ) = (N : ℝ) - 1 := by
      rw [hi_eq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [hNcast, div_le_one hNpos]
    have hNge : (1 : ℝ) ≤ N := by exact_mod_cast hNnat
    linarith
  · have hu_lt : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 htop
    have hk_le : (⌊(u : ℝ) * N⌋₊ : ℝ) ≤ (u : ℝ) * N :=
      Nat.floor_le (mul_nonneg u.2.1 hNpos.le)
    have hk_gt : (u : ℝ) * N < (⌊(u : ℝ) * N⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one ((u : ℝ) * N)
    by_cases hlast : (⟨i, hi_lt⟩ : Fin N).val + 1 < N
    · have hlast' : i + 1 < N := hlast
      rw [gridInterval, dite_eq_left hlast]
      simp only [Set.mem_Ico]
      constructor
      · change (gridPoint N i (by omega) : ℝ) ≤ (u : ℝ)
        rw [gridPoint_val, div_le_iff₀ hNpos]
        have hile : (i : ℝ) ≤ (⌊(u : ℝ) * N⌋₊ : ℝ) := by exact_mod_cast hi_le_floor
        linarith
      · change (u : ℝ) < (gridPoint N (i + 1) (by omega) : ℝ)
        rw [gridPoint_val, lt_div_iff₀ hNpos]
        push_cast
        by_cases hmin : N - 1 ≤ ⌊(u : ℝ) * N⌋₊
        · have hi_eq : i = N - 1 := by dsimp [i]; omega
          have hfloor_ge : ((N - 1 : ℕ) : ℝ) ≤ (⌊(u : ℝ) * N⌋₊ : ℝ) := by exact_mod_cast hmin
          have hNge : (1 : ℝ) ≤ N := by exact_mod_cast hNnat
          have hN1' : (i : ℝ) = (N : ℝ) - 1 := by
            rw [hi_eq, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          nlinarith [hNpos, hu_lt]
        · have hi_eq : i = ⌊(u : ℝ) * N⌋₊ := by dsimp [i]; omega
          rw [hi_eq]
          exact hk_gt
    · have hnot : ¬ (⟨i, hi_lt⟩ : Fin N).val + 1 < N := hlast
      have hi_eq : i + 1 = N := by change ¬ (i + 1 < N) at hnot; omega
      rw [gridInterval, dite_eq_right hnot]
      simp only [Set.mem_Ici]
      change (gridPoint N i (by omega) : ℝ) ≤ (u : ℝ)
      rw [gridPoint_val, div_le_iff₀ hNpos]
      have hile : (i : ℝ) ≤ (⌊(u : ℝ) * N⌋₊ : ℝ) := by exact_mod_cast hi_le_floor
      linarith

private lemma gridIndex_eq_of_mem {N : ℕ} [NeZero N] {u : I} {i : Fin N}
    (hu : u ∈ gridInterval N i) : gridIndex N u = i := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have hNnat : 0 < N := NeZero.pos N
  ext
  dsimp [gridIndex]
  by_cases h : i.val + 1 < N
  · rw [gridInterval, dite_eq_left h] at hu
    simp only [Set.mem_Ico] at hu
    have h1 : (i.val : ℝ) / N ≤ (u : ℝ) := by
      have := hu.1
      have h1' : (gridPoint N i.val (by omega) : ℝ) ≤ (u : ℝ) := this
      rwa [gridPoint_val] at h1'
    have h2 : (u : ℝ) < ((i.val + 1 : ℕ) : ℝ) / N := by
      have := hu.2
      have h2' : (u : ℝ) < (gridPoint N (i.val + 1) (by omega) : ℝ) := this
      rwa [gridPoint_val] at h2' 
    have hle : (i.val : ℝ) ≤ (u : ℝ) * N := by
      rwa [div_le_iff₀ hNpos] at h1
    have hlt : (u : ℝ) * N < (i.val : ℝ) + 1 := by
      have h2' := (lt_div_iff₀ hNpos).mp h2
      push_cast at h2'
      simpa using h2'
    have hfloor : ⌊(u : ℝ) * N⌋₊ = i.val := by
      exact (Nat.floor_eq_iff (mul_nonneg u.2.1 hNpos.le)).mpr ⟨hle, hlt⟩
    rw [hfloor]
    omega
  · have hi_eq : i.val + 1 = N := by omega
    rw [gridInterval, dite_eq_right h] at hu
    simp only [Set.mem_Ici] at hu
    have h1 : (i.val : ℝ) / N ≤ (u : ℝ) := by
      change (gridPoint N i.val (by omega) : ℝ) ≤ (u : ℝ) at hu
      have := hu
      rwa [gridPoint_val] at this
    have hle : ((N - 1 : ℕ) : ℝ) ≤ (u : ℝ) * N := by
      have hdiv : (i.val : ℝ) ≤ (u : ℝ) * N := (div_le_iff₀ hNpos).mp h1
      have hi_eq' : i.val = N - 1 := by omega
      rwa [hi_eq'] at hdiv
    have hfloor_ge : N - 1 ≤ ⌊(u : ℝ) * N⌋₊ := by
      rw [Nat.le_floor_iff (mul_nonneg u.2.1 hNpos.le)]
      exact hle
    have hi_eq'' : i.val = N - 1 := by omega
    rw [hi_eq'']
    have : min (N - 1) ⌊(u : ℝ) * N⌋₊ = N - 1 := Nat.min_eq_left hfloor_ge
    exact this

/-- A point of the unit interval belongs to the `i`-th partition interval if and only if `i` is its
index. -/
lemma mem_gridInterval_iff {N : ℕ} [NeZero N] (u : I) (i : Fin N) :
    u ∈ gridInterval N i ↔ i = gridIndex N u := by
  constructor
  · intro hu
    exact (gridIndex_eq_of_mem hu).symm
  · rintro rfl
    exact mem_gridInterval_gridIndex N u

private lemma gridInterval_disjoint (N : ℕ) [NeZero N] :
    Pairwise fun i j : Fin N => Disjoint (gridInterval N i) (gridInterval N j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro u hu_i hu_j
  apply hij
  rw [mem_gridInterval_iff] at hu_i hu_j
  exact hu_i.trans hu_j.symm

private lemma gridInterval_cover (N : ℕ) [NeZero N] :
    (⋃ i : Fin N, gridInterval N i) = Set.univ := by
  ext u
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨gridIndex N u, mem_gridInterval_gridIndex N u⟩

/-- The `i`-th cell at level `j` of the grid induced by `g` on `K'` is the preimage of the
corresponding grid interval, intersected with `K'`. -/
noncomputable def gridCell {S : Type*} (K' : Set S) (g : S → I)
    (j : ℕ) (i : Fin (2 ^ j)) : Set S :=
  K' ∩ g ⁻¹' gridInterval (2 ^ j) i

/-- Grid cells are measurable. -/
lemma measurableSet_gridCell {S : Type*} [MeasurableSpace S] {K' : Set S} {g : S → I}
    (hK'm : MeasurableSet K') (hg : Measurable g) (j : ℕ) (i : Fin (2 ^ j)) :
    MeasurableSet (gridCell K' g j i) :=
  hK'm.inter (hg (measurableSet_gridInterval (2 ^ j) i))

/-- Grid cells at the same level are pairwise disjoint. -/
lemma gridCell_disjoint {S : Type*} (K' : Set S) (g : S → I) (j : ℕ) :
    Pairwise fun i k : Fin (2 ^ j) => Disjoint (gridCell K' g j i) (gridCell K' g j k) := by
  intro i k hik
  rw [Set.disjoint_left]
  intro x hxi hxk
  exact Set.disjoint_left.mp (gridInterval_disjoint (2 ^ j) hik) hxi.2 hxk.2

/-- The grid cells at a fixed level cover the underlying set. -/
lemma gridCell_union {S : Type*} (K' : Set S) (g : S → I) (j : ℕ) :
    (⋃ i : Fin (2 ^ j), gridCell K' g j i) = K' := by
  ext x
  simp only [Set.mem_iUnion, gridCell, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨i, hx, _⟩; exact hx
  · intro hx
    have hmem : g x ∈ ⋃ i : Fin (2 ^ j), gridInterval (2 ^ j) i := by
      rw [gridInterval_cover]; exact Set.mem_univ _
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    exact ⟨i, hx, hi⟩

/-- The ancestor at level `j0` of a level-`j0 + d` grid index. -/
noncomputable def gridAncestor (j0 d : ℕ) (i : Fin (2 ^ (j0 + d))) : Fin (2 ^ j0) :=
  ⟨i.val / 2 ^ d, by
    have hi := i.isLt
    have hpow : 2 ^ (j0 + d) = 2 ^ j0 * 2 ^ d := by rw [pow_add]
    have hpos : 0 < 2 ^ d := by positivity
    rw [Nat.div_lt_iff_lt_mul hpos]
    calc i.val < 2 ^ (j0 + d) := hi
      _ = 2 ^ j0 * 2 ^ d := hpow⟩

private lemma floor_mul_div_eq (D : ℕ) (hD : 0 < D) (x : ℝ) (hx : 0 ≤ x) :
    ⌊(D : ℝ) * x⌋₊ / D = ⌊x⌋₊ := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hq1 : ⌊x⌋₊ * D ≤ ⌊(D : ℝ) * x⌋₊ := by
    rw [Nat.le_floor_iff (mul_nonneg hDpos.le hx)]
    have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    have hcast : ((⌊x⌋₊ * D : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) * (D : ℝ) := by push_cast; ring
    rw [hcast]
    nlinarith
  have hq2 : ⌊(D : ℝ) * x⌋₊ < (⌊x⌋₊ + 1) * D := by
    rw [Nat.floor_lt (mul_nonneg hDpos.le hx)]
    have hle : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hcast : (((⌊x⌋₊ + 1) * D : ℕ) : ℝ) = ((⌊x⌋₊ : ℝ) + 1) * (D : ℝ) := by
      push_cast; ring
    rw [hcast]
    nlinarith
  exact Nat.div_eq_of_lt_le (k := ⌊x⌋₊) (n := D) hq1 hq2

private lemma min_mul_sub_one_div (N0 D : ℕ) (hN0 : 0 < N0) (hD : 0 < D) {x : ℝ}
    (hx0 : 0 ≤ x) (hxN : x ≤ (N0 : ℝ)) :
    min (N0 * D - 1) ⌊(D : ℝ) * x⌋₊ / D = min (N0 - 1) ⌊x⌋₊ := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  by_cases htop : x = (N0 : ℝ)
  · subst htop
    have hfloorD : ⌊(D : ℝ) * (N0 : ℝ)⌋₊ = D * N0 := by
      have hcast : (D : ℝ) * (N0 : ℝ) = ((D * N0 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Nat.floor_natCast]
    have hfloorN : ⌊(N0 : ℝ)⌋₊ = N0 := Nat.floor_natCast N0
    rw [hfloorD, hfloorN]
    have hmin1 : min (N0 * D - 1) (D * N0) = N0 * D - 1 := by
      apply Nat.min_eq_left
      have : D * N0 = N0 * D := Nat.mul_comm D N0
      omega
    have hmin2 : min (N0 - 1) N0 = N0 - 1 := Nat.min_eq_left (by omega)
    rw [hmin1, hmin2]
    have hlo : (N0 - 1) * D ≤ N0 * D - 1 := by
      have hsum : (N0 - 1) * D + D = N0 * D := by
        calc (N0 - 1) * D + D = (N0 - 1) * D + 1 * D := by rw [one_mul]
          _ = ((N0 - 1) + 1) * D := by rw [add_mul]
          _ = N0 * D := by rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hN0)]
      have hmulpos : 0 < N0 * D := Nat.mul_pos hN0 hD
      omega
    have hhi : N0 * D - 1 < ((N0 - 1) + 1) * D := by
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hN0)]
      have hmulpos : 0 < N0 * D := Nat.mul_pos hN0 hD
      omega
    exact Nat.div_eq_of_lt_le (k := N0 - 1) (n := D) hlo hhi
  · have hxlt : x < (N0 : ℝ) := lt_of_le_of_ne hxN htop
    have hfloorx_le : ⌊x⌋₊ ≤ N0 - 1 := by
      have : ⌊x⌋₊ < N0 := by
        rw [Nat.floor_lt hx0]
        exact hxlt
      omega
    have hfloorD_le : ⌊(D : ℝ) * x⌋₊ ≤ N0 * D - 1 := by
      have : ⌊(D : ℝ) * x⌋₊ < N0 * D := by
        rw [Nat.floor_lt (mul_nonneg hDpos.le hx0)]
        have hcast : ((N0 * D : ℕ) : ℝ) = (N0 : ℝ) * (D : ℝ) := by push_cast; ring
        rw [hcast]
        nlinarith
      omega
    rw [Nat.min_eq_right hfloorD_le, Nat.min_eq_right hfloorx_le]
    exact floor_mul_div_eq D hD x hx0

private lemma gridInterval_ancestor (j0 d : ℕ) (i : Fin (2 ^ (j0 + d))) :
    gridInterval (2 ^ (j0 + d)) i ⊆ gridInterval (2 ^ j0) (gridAncestor j0 d i) := by
  intro u hu
  have hku : i = gridIndex (2 ^ (j0 + d)) u := (gridIndex_eq_of_mem hu).symm
  rw [mem_gridInterval_iff]
  apply Fin.ext
  have hN0 : 0 < 2 ^ j0 := by positivity
  have hD : 0 < 2 ^ d := by positivity
  let N0 : ℕ := 2 ^ j0
  let D : ℕ := 2 ^ d
  have hNpow : ((2 ^ (j0 + d) : ℕ) : ℝ) = (N0 : ℝ) * (D : ℝ) := by
    dsimp [N0, D]; rw [pow_add]; push_cast; ring
  let x : ℝ := (u : ℝ) * (N0 : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg u.2.1 (by positivity)
  have hxN : x ≤ (N0 : ℝ) := by
    have hNpos : (0 : ℝ) < (N0 : ℝ) := by positivity
    have h1 : (u : ℝ) * (N0 : ℝ) ≤ 1 * (N0 : ℝ) :=
      mul_le_mul_of_nonneg_right u.2.2 hNpos.le
    simpa [x] using h1
  have hkuval : i.val = min (2 ^ (j0 + d) - 1) ⌊(u : ℝ) * ((2 ^ (j0 + d) : ℕ) : ℝ)⌋₊ := by
    rw [hku]; rfl
  have hfloor_eq : ⌊(u : ℝ) * ((2 ^ (j0 + d) : ℕ) : ℝ)⌋₊ = ⌊(D : ℝ) * x⌋₊ := by
    rw [hNpow]
    change ⌊(u : ℝ) * ((N0 : ℝ) * (D : ℝ))⌋₊ = ⌊(D : ℝ) * ((u : ℝ) * (N0 : ℝ))⌋₊
    congr 1
    ring
  have hmin_eq : min (2 ^ (j0 + d) - 1) ⌊(u : ℝ) * ((2 ^ (j0 + d) : ℕ) : ℝ)⌋₊ =
      min (N0 * D - 1) ⌊(D : ℝ) * x⌋₊ := by
    rw [hfloor_eq]
    congr 1
    dsimp [N0, D]
    rw [pow_add]
  have hquot : (gridAncestor j0 d i).val = min (N0 - 1) ⌊x⌋₊ := by
    show i.val / 2 ^ d = min (N0 - 1) ⌊x⌋₊
    rw [hkuval, hmin_eq]
    have := min_mul_sub_one_div N0 D hN0 hD hx0 hxN
    simpa [D] using this
  have hgi : (gridIndex (2 ^ j0) u).val = min (N0 - 1) ⌊x⌋₊ := rfl
  rw [hquot, hgi]

private lemma gridCell_ancestor {S : Type*} (K' : Set S) (g : S → I) (j0 d : ℕ)
    (i : Fin (2 ^ (j0 + d))) :
    gridCell K' g (j0 + d) i ⊆ gridCell K' g j0 (gridAncestor j0 d i) := by
  intro x hx
  exact ⟨hx.1, gridInterval_ancestor j0 d i hx.2⟩

/-- Under a measure-preserving map to the unit interval, a grid cell has measure equal to its grid
interval times the total mass. -/
lemma measure_gridCell {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {K K' : Set S} {g : S → I}
    (hK'm : MeasurableSet K') (hK'sub : K' ⊆ K) (hK'μ : μ K' = μ K) (hg : Measurable g)
    (hKne : μ K ≠ 0) (hKtop : μ K ≠ ∞)
    (hgmp : MeasurePreserving g ((μ K)⁻¹ • μ.restrict K) volume)
    (j : ℕ) (i : Fin (2 ^ j)) :
    μ (gridCell K' g j i) = μ K * (2 ^ j : ℝ≥0∞)⁻¹ := by
  let m : Measure S := (μ K)⁻¹ • μ.restrict K
  have hmKc : m K'ᶜ = 0 := by
    dsimp [m]
    rw [Measure.restrict_apply hK'm.compl]
    have hK_sub : K'ᶜ ∩ K = K \ K' := by
      ext x; simp [and_comm]
    rw [hK_sub]
    have hdiff : μ (K \ K') = 0 := by
      rw [measure_sdiff hK'sub hK'm.nullMeasurableSet (by rw [hK'μ]; exact hKtop), hK'μ, tsub_self]
    rw [hdiff, mul_zero]
  have hvol : volume (gridInterval (2 ^ j) i) = (2 ^ j : ℝ≥0∞)⁻¹ := by
    rw [volume_gridInterval]
    have hNpos : (0 : ℝ) < (2 ^ j : ℕ) := by positivity
    rw [one_div, ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast, Nat.cast_pow]
    norm_num
  have hgridm : m (gridCell K' g j i) = volume (gridInterval (2 ^ j) i) := by
    have hsub : gridCell K' g j i ⊆ g ⁻¹' gridInterval (2 ^ j) i := Set.inter_subset_right
    have hnull : m (g ⁻¹' gridInterval (2 ^ j) i \ gridCell K' g j i) = 0 := by
      have hss : g ⁻¹' gridInterval (2 ^ j) i \ gridCell K' g j i ⊆ K'ᶜ := by
        intro x hx
        rcases hx with ⟨hxI, hxnot⟩
        intro hxK'
        exact hxnot ⟨hxK', hxI⟩
      exact measure_mono_null hss hmKc
    have hunion : g ⁻¹' gridInterval (2 ^ j) i =
        gridCell K' g j i ∪ (g ⁻¹' gridInterval (2 ^ j) i \ gridCell K' g j i) :=
      (Set.union_sdiff_cancel hsub).symm
    have hdisj : Disjoint (gridCell K' g j i)
        (g ⁻¹' gridInterval (2 ^ j) i \ gridCell K' g j i) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx2.2 hx1
    have hmeas_cell : MeasurableSet (gridCell K' g j i) :=
      measurableSet_gridCell hK'm hg j i
    have hmeas_diff : MeasurableSet (g ⁻¹' gridInterval (2 ^ j) i \ gridCell K' g j i) :=
      (hg (measurableSet_gridInterval (2 ^ j) i)).diff hmeas_cell
    calc m (gridCell K' g j i)
        = m (gridCell K' g j i) + 0 := by rw [add_zero]
      _ = m (gridCell K' g j i) + m (g ⁻¹' gridInterval (2 ^ j) i \ gridCell K' g j i) := by
          rw [hnull]
      _ = m (gridCell K' g j i ∪ (g ⁻¹' gridInterval (2 ^ j) i \ gridCell K' g j i)) :=
          (measure_union hdisj hmeas_diff).symm
      _ = m (g ⁻¹' gridInterval (2 ^ j) i) := by rw [← hunion]
      _ = volume (gridInterval (2 ^ j) i) := by
          have hmap : m.map g = volume := by simpa [m] using hgmp.map_eq
          rw [← hmap, Measure.map_apply hg (measurableSet_gridInterval _ _)]
  have hmul : μ K * m (gridCell K' g j i) = μ (gridCell K' g j i) := by
    dsimp [m]
    have hmeas_cell : MeasurableSet (gridCell K' g j i) :=
      measurableSet_gridCell hK'm hg j i
    rw [← mul_assoc, ENNReal.mul_inv_cancel hKne hKtop, one_mul, Measure.restrict_apply hmeas_cell]
    congr 1
    exact Set.inter_eq_left.mpr (Set.inter_subset_left.trans hK'sub)
  rw [← hmul, hgridm, hvol]

/-- Under a measure-preserving map to the unit interval, a finite union of grid cells has measure
given by the sum of its grid interval lengths. -/
lemma measure_biUnion_gridCell {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {K K' : Set S} {g : S → I}
    (hK'm : MeasurableSet K') (hK'sub : K' ⊆ K) (hK'μ : μ K' = μ K) (hg : Measurable g)
    (hKne : μ K ≠ 0) (hKtop : μ K ≠ ∞)
    (hgmp : MeasurePreserving g ((μ K)⁻¹ • μ.restrict K) volume)
    {j : ℕ} (A : Finset (Fin (2 ^ j))) :
    μ (⋃ i ∈ A, gridCell K' g j i) = (A.card : ℝ≥0∞) * (μ K * (2 ^ j : ℝ≥0∞)⁻¹) := by
  rw [measure_biUnion_finset (f := fun i => gridCell K' g j i)
    (fun i _ k _ hik => gridCell_disjoint K' g j hik)
    (fun i _ => measurableSet_gridCell hK'm hg j i)]
  rw [Finset.sum_congr rfl (fun i _ => measure_gridCell hK'm hK'sub hK'μ hg hKne hKtop hgmp j i)]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The set of level-`j0 + d` grid indices whose ancestor at level `j0` lies in a given finite set.
-/
noncomputable def refinedSet (j0 : ℕ) (A0 : Finset (Fin (2 ^ j0))) (d : ℕ) :
    Finset (Fin (2 ^ (j0 + d))) :=
  Finset.univ.filter (fun i => gridAncestor j0 d i ∈ A0)

private lemma mem_refinedSet {j0 : ℕ} {A0 : Finset (Fin (2 ^ j0))} {d : ℕ}
    {i : Fin (2 ^ (j0 + d))} :
    i ∈ refinedSet j0 A0 d ↔ gridAncestor j0 d i ∈ A0 := by
  simp [refinedSet]

/-- Refining a finite union of grid cells to a deeper level leaves the union unchanged. -/
lemma gridCell_union_refinedSet {S : Type*} (K' : Set S) (g : S → I)
    (j0 : ℕ) (A0 : Finset (Fin (2 ^ j0))) (d : ℕ) :
    (⋃ i ∈ refinedSet j0 A0 d, gridCell K' g (j0 + d) i) =
      (⋃ a ∈ A0, gridCell K' g j0 a) := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    have hanc : gridAncestor j0 d i ∈ A0 := mem_refinedSet.mp hi
    exact Set.mem_iUnion₂.mpr ⟨gridAncestor j0 d i, hanc,
      gridCell_ancestor K' g j0 d i hxi⟩
  · intro hx
    rcases Set.mem_iUnion₂.mp hx with ⟨a, ha, hxa⟩
    have hxK' : x ∈ K' := hxa.1
    have hxg : g x ∈ gridInterval (2 ^ j0) a := hxa.2
    let i : Fin (2 ^ (j0 + d)) := gridIndex (2 ^ (j0 + d)) (g x)
    have hxi : x ∈ gridCell K' g (j0 + d) i :=
      ⟨hxK', mem_gridInterval_gridIndex (2 ^ (j0 + d)) (g x)⟩
    have hmem_fine : g x ∈ gridInterval (2 ^ (j0 + d)) i :=
      mem_gridInterval_gridIndex (2 ^ (j0 + d)) (g x)
    have hmem_anc : g x ∈ gridInterval (2 ^ j0) (gridAncestor j0 d i) :=
      gridInterval_ancestor j0 d i hmem_fine
    have heq : gridAncestor j0 d i = a := by
      rw [mem_gridInterval_iff] at hmem_anc hxg
      exact hmem_anc.trans hxg.symm
    have hi : i ∈ refinedSet j0 A0 d := mem_refinedSet.mpr (by rw [heq]; exact ha)
    exact Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩

/-- The number of refined grid cells is `2^d` times the number of original cells. -/
lemma card_refinedSet {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {K K' : Set S} {g : S → I}
    (hK'm : MeasurableSet K') (hK'sub : K' ⊆ K) (hK'μ : μ K' = μ K) (hg : Measurable g)
    (hKne : μ K ≠ 0) (hKtop : μ K ≠ ∞)
    (hgmp : MeasurePreserving g ((μ K)⁻¹ • μ.restrict K) volume)
    (j0 : ℕ) (A0 : Finset (Fin (2 ^ j0))) (d : ℕ) :
    (refinedSet j0 A0 d).card = A0.card * 2 ^ d := by
  have h1 := measure_biUnion_gridCell hK'm hK'sub hK'μ hg hKne hKtop hgmp (refinedSet j0 A0 d)
  have h2 := measure_biUnion_gridCell hK'm hK'sub hK'μ hg hKne hKtop hgmp A0
  have heq : μ (⋃ i ∈ refinedSet j0 A0 d, gridCell K' g (j0 + d) i) =
      μ (⋃ a ∈ A0, gridCell K' g j0 a) := by rw [gridCell_union_refinedSet]
  rw [heq] at h1
  have hmass : ((refinedSet j0 A0 d).card : ℝ≥0∞) * (μ K * (2 ^ (j0 + d) : ℝ≥0∞)⁻¹) =
      (A0.card : ℝ≥0∞) * (μ K * (2 ^ j0 : ℝ≥0∞)⁻¹) := h1.symm.trans h2
  have hreal : ((refinedSet j0 A0 d).card : ℝ) * ((μ K).toReal * ((2 : ℝ) ^ (j0 + d))⁻¹) =
      (A0.card : ℝ) * ((μ K).toReal * ((2 : ℝ) ^ j0)⁻¹) := by
    have := congrArg ENNReal.toReal hmass
    simpa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, Nat.cast_pow]
      using this
  have hμpos : (0 : ℝ) < (μ K).toReal := ENNReal.toReal_pos hKne hKtop
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ j0 := by positivity
  have h2dpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hpow : (2 : ℝ) ^ (j0 + d) = (2 : ℝ) ^ j0 * (2 : ℝ) ^ d := by rw [pow_add]
  have htmp := hreal
  field_simp [hμpos.ne'] at htmp
  have htmp2 : ((refinedSet j0 A0 d).card : ℝ) * (2 : ℝ) ^ j0 =
      ((A0.card : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ j0 := by
    calc ((refinedSet j0 A0 d).card : ℝ) * (2 : ℝ) ^ j0
        = (2 : ℝ) ^ (j0 + d) * (A0.card : ℝ) := htmp
      _ = ((2 : ℝ) ^ j0 * (2 : ℝ) ^ d) * (A0.card : ℝ) := by rw [hpow]
      _ = ((A0.card : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ j0 := by ring
  have hreal2 : ((refinedSet j0 A0 d).card : ℝ) = (A0.card : ℝ) * (2 : ℝ) ^ d :=
    mul_right_cancel₀ h2pos.ne' htmp2
  exact_mod_cast hreal2

end Kallenberg.Internal.PointProcesses
