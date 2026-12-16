import Target

open SimpleGraph
open scoped BigOperators

/-- Adjacent cells have Manhattan distance one. -/
private def GuptaMedianBand.Adjacent {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) +
      Int.natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)) = 1

/-- The sum of the two one-based grid coordinates. -/
private def GuptaMedianBand.antidiagonal {m n : ℕ} (v : Fin m × Fin n) : ℤ :=
  ((v.1.val : ℤ) + 1) + ((v.2.val : ℤ) + 1)

/-- An integer median has at most half the cells strictly on either side. -/
private def GuptaMedianBand.IsMedian {m n : ℕ} (f : Fin m × Fin n → ℤ) (k : ℤ) : Prop :=
  2 * (Finset.univ.filter (fun v => f v < k)).card ≤ m * n ∧
    2 * (Finset.univ.filter (fun v => k < f v)).card ≤ m * n

/-- Count cells within integer distance at most t − 1 of the chosen centre. -/
private def GuptaMedianBand.band {m n : ℕ} (f : Fin m × Fin n → ℤ) (k : ℤ) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => Int.natAbs (f v - k) ≤ t - 1)).card

/-- Gupta's band inequality from the paragraph after Conjecture 4.6. -/
private def median_band_proposition : Prop :=
  ∀ (m n : ℕ), 1 ≤ n → n ≤ m →
    ∀ (φ : Fin m × Fin n → ℤ),
      (∀ u v, GuptaMedianBand.Adjacent u v → Int.natAbs (φ u - φ v) ≤ 1) →
      ∀ (kφ ka : ℤ), GuptaMedianBand.IsMedian φ kφ →
        GuptaMedianBand.IsMedian (GuptaMedianBand.antidiagonal (m := m) (n := n)) ka →
        ∀ (t : ℕ), 1 ≤ t →
          GuptaMedianBand.band (GuptaMedianBand.antidiagonal (m := m) (n := n)) ka t ≤
            GuptaMedianBand.band φ kφ t



-- Closed neighborhoods on paths and rectangular grids.
private def consecutive {n : ℕ} (x y : Fin n) : Prop :=
  x.val + 1 = y.val ∨ y.val + 1 = x.val

private instance {n : ℕ} : DecidableRel (consecutive (n := n)) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private def pathGrowth {n : ℕ} (s : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun y => y ∈ s ∨ ∃ x ∈ s, consecutive x y)

private theorem mem_pathGrowth {n : ℕ} (s : Finset (Fin n)) (y : Fin n) :
    y ∈ pathGrowth s ↔ y ∈ s ∨ ∃ x ∈ s, consecutive x y := by
  simp [pathGrowth]

private theorem pathGrowth_has_new {n : ℕ} (s : Finset (Fin n))
    (hs : s.Nonempty) (ht : s ≠ Finset.univ) :
    ∃ y, y ∈ pathGrowth s ∧ y ∉ s := by
  classical
  by_contra! h
  have step (x y : Fin n) (hx : x ∈ s) (hxy : consecutive x y) : y ∈ s :=
    h y ((mem_pathGrowth s y).mpr (Or.inr ⟨x, hx, hxy⟩))
  have hmono (i : ℕ) (hi : i < n) (x : Fin n) (hx : x ∈ s) (hxi : x.val ≤ i) :
      (⟨i, hi⟩ : Fin n) ∈ s := by
    induction i with
    | zero =>
      have : x = ⟨0, hi⟩ := Fin.ext (Nat.eq_zero_of_le_zero hxi)
      simpa only [← this] using hx
    | succ i ih =>
      by_cases he : x.val = i + 1
      · have : x = ⟨i + 1, hi⟩ := Fin.ext he
        simpa only [← this] using hx
      · exact step ⟨i, by omega⟩ _ (ih (by omega) (by omega)) (Or.inl rfl)
  obtain ⟨x, hx⟩ := hs
  have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
  have x₀ : (⟨0, hn⟩ : Fin n) ∈ s := by
    have descend (d : ℕ) (hd : d ≤ x.val) : (⟨x.val - d, by have := x.isLt; omega⟩ : Fin n) ∈ s := by
      induction d with
      | zero => simpa using hx
      | succ d ih =>
        refine step ⟨x.val - d, by have := x.isLt; omega⟩ _ (ih (by omega)) (Or.inr ?_)
        change x.val - (d+1) + 1 = x.val - d
        omega
    simpa using descend x.val le_rfl
  apply ht
  ext y
  refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
  exact hmono y.val y.isLt ⟨0, hn⟩ x₀ (Nat.zero_le _)

private theorem pathGrowth_card {n : ℕ} (s : Finset (Fin n)) :
    (if s.card = 0 then 0 else min n (s.card + 1)) ≤ (pathGrowth s).card := by
  classical
  by_cases he : s.card = 0
  · simp [he]
  rw [ite_eq_right he]
  by_cases ht : s = Finset.univ
  · subst s
    have hFull : pathGrowth (Finset.univ : Finset (Fin n)) = Finset.univ := by
      ext x
      simp [mem_pathGrowth]
    simp [hFull]
  have hs : s.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero he)
  obtain ⟨y, hy, hyn⟩ := pathGrowth_has_new s hs ht
  have hsub : insert y s ⊆ pathGrowth s := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hy
    · exact (mem_pathGrowth s z).mpr (Or.inl hz)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hyn] at hcard
  exact (min_le_right _ _).trans hcard

private def gridRow {m n : ℕ} (s : Finset (Fin m × Fin n)) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (i, j) ∈ s)

private theorem mem_gridRow {m n : ℕ} (s : Finset (Fin m × Fin n)) (i : Fin m) (j : Fin n) :
    j ∈ gridRow s i ↔ (i, j) ∈ s := by
  simp [gridRow]

private theorem grid_card_rows {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    s.card = ∑ i, (gridRow s i).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (by intro x _; exact Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  let emb : Fin n ↪ Fin m × Fin n := ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩
  have he : (gridRow s i).map emb = s.filter (fun x => x.1 = i) := by
    ext ⟨k, j⟩
    simp only [Finset.mem_map, Finset.mem_filter, mem_gridRow]
    constructor
    · rintro ⟨u, hu, h⟩
      have he' : (i, u) = (k, j) := h
      cases he'
      exact ⟨hu, rfl⟩
    · rintro ⟨hm, rfl⟩
      exact ⟨j, hm, rfl⟩
  rw [← he, Finset.card_map]

private def gridGrowth {m n : ℕ} (s : Finset (Fin m × Fin n)) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (fun x =>
    x.2 ∈ pathGrowth (gridRow s x.1) ∨ ∃ i, consecutive i x.1 ∧ (i, x.2) ∈ s)

private theorem mem_gridGrowth {m n : ℕ} (s : Finset (Fin m × Fin n)) (i : Fin m) (j : Fin n) :
    (i,j) ∈ gridGrowth s ↔ j ∈ pathGrowth (gridRow s i) ∨ ∃ k, consecutive k i ∧ (k,j) ∈ s := by
  simp [gridGrowth]

-- Replacing each row by an initial segment preserves size and can only shrink the neighborhood.
private def compressRows {m n : ℕ} (s : Finset (Fin m × Fin n)) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (fun x => x.2.val < (gridRow s x.1).card)

private theorem card_compressRows {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    (compressRows s).card = s.card := by
  rw [grid_card_rows (compressRows s), grid_card_rows s]
  apply Finset.sum_congr rfl
  intro i _
  have he : gridRow (compressRows s) i =
      Finset.univ.filter (fun j : Fin n => j.val < (gridRow s i).card) := by
    ext j
    simp [mem_gridRow, compressRows]
  rw [he, Fin.card_filter_val_lt, min_eq_right]
  simpa using Finset.card_le_univ (gridRow s i)

private theorem compressRows_growth {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    (gridGrowth (compressRows s)).card ≤ (gridGrowth s).card := by
  rw [grid_card_rows (gridGrowth (compressRows s)), grid_card_rows (gridGrowth s)]
  apply Finset.sum_le_sum
  intro i _
  let k := (gridRow (gridGrowth s) i).card
  let cap : Finset (Fin n) := Finset.univ.filter (fun j => j.val < k)
  have hg : pathGrowth (gridRow s i) ⊆ gridRow (gridGrowth s) i := by
    intro j hj
    exact (mem_gridRow _ _ _).mpr ((mem_gridGrowth _ _ _).mpr (Or.inl hj))
  have hk₁ := (pathGrowth_card (gridRow s i)).trans (Finset.card_le_card hg)
  have hk₂ (l : Fin m) (hl : consecutive l i) : (gridRow s l).card ≤ k := by
    apply Finset.card_le_card
    intro j hj
    exact (mem_gridRow _ _ _).mpr ((mem_gridGrowth _ _ _).mpr
      (Or.inr ⟨l, hl, (mem_gridRow _ _ _).mp hj⟩))
  have hCompressed (i : Fin m) (j : Fin n) :
      j ∈ gridRow (compressRows s) i ↔ j.val < (gridRow s i).card := by
    simp [mem_gridRow, compressRows]
  have hSub : gridRow (gridGrowth (compressRows s)) i ⊆ cap := by
    intro j hj
    have hj' := (mem_gridGrowth _ _ _).mp ((mem_gridRow _ _ _).mp hj)
    simp only [cap, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj' with hj' | ⟨l, hl, hlj⟩
    · have hp : 0 < (gridRow s i).card ∧ j.val < (gridRow s i).card + 1 := by
        rcases (mem_pathGrowth _ _).mp hj' with h | ⟨u, hu, huv⟩
        · have hlt := (hCompressed i j).mp h
          omega
        · have hlt := (hCompressed i u).mp hu
          unfold consecutive at huv
          omega
      have hlt : j.val < min n ((gridRow s i).card + 1) :=
        lt_min j.isLt hp.2
      apply hlt.trans_le
      simpa only [ite_eq_right (Nat.ne_of_gt hp.1)] using hk₁
    · exact ((hCompressed l j).mp ((mem_gridRow _ _ _).mpr hlj)).trans_le (hk₂ l hl)
  have hcard := Finset.card_le_card hSub
  have hn : k ≤ n := by simpa [k] using Finset.card_le_univ (gridRow (gridGrowth s) i)
  rw [show cap.card = k by simp [cap, Fin.card_filter_val_lt, min_eq_right hn]] at hcard
  exact hcard

private def transposeGrid {m n : ℕ} (s : Finset (Fin m × Fin n)) : Finset (Fin n × Fin m) :=
  s.map (Equiv.prodComm _ _).toEmbedding

private theorem mem_transposeGrid {m n : ℕ} (s : Finset (Fin m × Fin n)) (i : Fin m) (j : Fin n) :
    (j,i) ∈ transposeGrid s ↔ (i,j) ∈ s := by
  simp only [transposeGrid, Finset.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩, h, he⟩
    change (y,x) = (j,i) at he
    cases he
    exact h
  · intro h
    exact ⟨(i,j), h, rfl⟩

private theorem transposeGrid_card {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    (transposeGrid s).card = s.card := Finset.card_map _

private theorem gridGrowth_transpose {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    gridGrowth (transposeGrid s) = transposeGrid (gridGrowth s) := by
  ext ⟨j,i⟩
  simp only [mem_gridGrowth, mem_transposeGrid, mem_pathGrowth, mem_gridRow]
  constructor
  · rintro ((h | ⟨u,hu,hur⟩) | ⟨v,hvr,hv⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨u,hur,hu⟩
    · exact Or.inl (Or.inr ⟨v,hv,hvr⟩)
  · rintro ((h | ⟨u,hu,hur⟩) | ⟨v,hvr,hv⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨u,hur,hu⟩
    · exact Or.inl (Or.inr ⟨v,hv,hvr⟩)

-- Two coordinate compressions produce a set closed under decreasing either coordinate.
private def compressBoth {m n : ℕ} (s : Finset (Fin m × Fin n)) : Finset (Fin m × Fin n) :=
  transposeGrid (compressRows (transposeGrid (compressRows s)))

private theorem compressBoth_card {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    (compressBoth s).card = s.card := by
  simp only [compressBoth, transposeGrid_card, card_compressRows]

private theorem compressBoth_growth {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    (gridGrowth (compressBoth s)).card ≤ (gridGrowth s).card := by
  rw [compressBoth, gridGrowth_transpose, transposeGrid_card]
  calc
    _ ≤ (gridGrowth (transposeGrid (compressRows s))).card := compressRows_growth _
    _ = (gridGrowth (compressRows s)).card := by rw [gridGrowth_transpose, transposeGrid_card]
    _ ≤ _ := compressRows_growth _

private theorem compressBoth_lower {m n : ℕ} (s : Finset (Fin m × Fin n))
    (i i' : Fin m) (j j' : Fin n) (hi : i'.val ≤ i.val) (hj : j'.val ≤ j.val) :
    (i,j) ∈ compressBoth s → (i',j') ∈ compressBoth s := by
  let r := transposeGrid (compressRows s)
  have hc : (gridRow r j).card ≤ (gridRow r j').card := by
    apply Finset.card_le_card
    intro k hk
    have hk' := (mem_gridRow _ _ _).mp hk
    unfold r at hk'
    rw [mem_transposeGrid] at hk'
    have hlt : j.val < (gridRow s k).card := by
      simpa [compressRows] using hk'
    exact (mem_gridRow _ _ _).mpr ((mem_transposeGrid _ _ _).mpr (by
      simpa [compressRows] using hj.trans_lt hlt))
  intro h
  change (i,j) ∈ transposeGrid (compressRows r) at h
  rw [mem_transposeGrid] at h
  have hp : i.val < (gridRow r j).card := by simpa [compressRows] using h
  change (i',j') ∈ transposeGrid (compressRows r)
  rw [mem_transposeGrid]
  simpa [compressRows] using hi.trans_lt (hp.trans_le hc)

private def gridDownward {m n : ℕ} (s : Finset (Fin m × Fin n)) : Prop :=
  ∀ i i' : Fin m, ∀ j j' : Fin n, i'.val ≤ i.val → j'.val ≤ j.val →
    (i,j) ∈ s → (i',j') ∈ s

private theorem gridRow_width {m n : ℕ} {s : Finset (Fin m × Fin n)} (hs : gridDownward s)
    (i : Fin m) (j : Fin n) : (i,j) ∈ s ↔ j.val < (gridRow s i).card := by
  classical
  have hrow : ∀ a b : Fin n, a.val ≤ b.val → b ∈ gridRow s i → a ∈ gridRow s i := by
    intro a b hab hb
    exact (mem_gridRow _ _ _).mpr (hs i i b a le_rfl hab ((mem_gridRow _ _ _).mp hb))
  constructor
  · intro hj
    have hsub : (Finset.univ.filter fun k : Fin n => k.val < j.val + 1) ⊆ gridRow s i := by
      intro k hk
      have hlt : k.val < j.val + 1 := (Finset.mem_filter.mp hk).2
      exact hrow k j (by omega) ((mem_gridRow _ _ _).mpr hj)
    have hc := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt, min_eq_right (by have := j.isLt; omega)] at hc
    omega
  · intro h
    by_contra hn
    have hsub : gridRow s i ⊆ (Finset.univ.filter fun k : Fin n => k.val < j.val) := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra! hkj
      exact hn ((mem_gridRow _ _ _).mp (hrow j k hkj hk))
    have hc := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt j.isLt)] at hc
    omega

private theorem gridRow_antitone {m n : ℕ} {s : Finset (Fin m × Fin n)} (hs : gridDownward s)
    (i i' : Fin m) (hi : i'.val ≤ i.val) :
    (gridRow s i).card ≤ (gridRow s i').card := by
  apply Finset.card_le_card
  intro j hj
  exact (mem_gridRow _ _ _).mpr (hs i i' j j hi le_rfl ((mem_gridRow _ _ _).mp hj))

private def boundary {m n : ℕ} (s : Finset (Fin m × Fin n)) : Finset (Fin m × Fin n) :=
  gridGrowth s \ s

private theorem boundary_card {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    (boundary s).card = (gridGrowth s).card - s.card := by
  have h : s ⊆ gridGrowth s := by
    rintro ⟨i,j⟩ hx
    exact (mem_gridGrowth _ _ _).mpr (Or.inl ((mem_pathGrowth _ _).mpr
      (Or.inl ((mem_gridRow _ _ _).mpr hx))))
  exact Finset.card_sdiff_of_subset h

private theorem rowBoundary_drop {m n : ℕ} {s : Finset (Fin m × Fin n)} (hs : gridDownward s)
    (i j : Fin m) (hij : consecutive i j) :
    (gridRow s i).card - (gridRow s j).card ≤ (gridRow (boundary s) j).card := by
  have hsubset : gridRow s i \ gridRow s j ⊆ gridRow (boundary s) j := by
    intro k hk
    rw [Finset.mem_sdiff, mem_gridRow, mem_gridRow] at hk
    exact (mem_gridRow _ _ _).mpr (Finset.mem_sdiff.mpr
      ⟨(mem_gridGrowth _ _ _).mpr (Or.inr ⟨i, hij, hk.1⟩), hk.2⟩)
  have hb := Finset.card_le_card hsubset
  by_cases hij' : j.val ≤ i.val
  · obtain h | h := hij
    · omega
    · have he : gridRow s i ⊆ gridRow s j := fun k hk =>
        (mem_gridRow _ _ _).mpr (hs i j k k hij' le_rfl ((mem_gridRow _ _ _).mp hk))
      simp [Nat.sub_eq_zero_of_le (Finset.card_le_card he)]
  · have he : gridRow s j ⊆ gridRow s i := fun k hk =>
      (mem_gridRow _ _ _).mpr (hs j i k k (by omega) le_rfl ((mem_gridRow _ _ _).mp hk))
    simpa [Finset.card_sdiff_of_subset he] using hb

private theorem rowBoundary_positive {m n : ℕ}
    {s : Finset (Fin m × Fin n)} (hs : gridDownward s) (i : Fin m)
    (h₁ : 0 < (gridRow s i).card) (h₂ : (gridRow s i).card < n) :
    1 ≤ (gridRow (boundary s) i).card := by
  let j : Fin n := ⟨(gridRow s i).card, h₂⟩
  let prev : Fin n := ⟨(gridRow s i).card - 1, by omega⟩
  apply Finset.card_pos.mpr
  refine ⟨j, (mem_gridRow _ _ _).mpr (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)⟩
  · apply (mem_gridGrowth _ _ _).mpr
    apply Or.inl
    apply (mem_pathGrowth _ _).mpr
    refine Or.inr ⟨prev, (mem_gridRow _ _ _).mpr ((gridRow_width hs i prev).mpr (by dsimp [prev]; omega)), ?_⟩
    exact Or.inl (by dsimp [prev,j]; omega)
  · rw [gridRow_width hs]
    exact Nat.lt_irrefl _

private theorem sum_range_tail_le {f : ℕ → ℕ} {k m : ℕ} (hkm : k ≤ m) :
    (∑ i ∈ Finset.range k, f i) ≤ ∑ i ∈ Finset.range m, f i := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkm) (by
    intro i _ _
    exact Nat.zero_le _)

private theorem telescoping_row_drops {a b : ℕ → ℕ} {m : ℕ}
    (h : ∀ i < m, a i ≤ a (i+1) + b (i+1)) (i : ℕ) (hi : i ≤ m) :
    a i + (∑ j ∈ Finset.range (i+1), b j) ≤
      a m + ∑ j ∈ Finset.range (m+1), b j := by
  have step (j : ℕ) (hj : j < m) :
      a j + (∑ l ∈ Finset.range (j+1), b l) ≤
        a (j+1) + ∑ l ∈ Finset.range (j+1+1), b l := by
    rw [Finset.sum_range_succ (f := b) (j+1)]
    have := h j hj
    omega
  obtain ⟨k, hk⟩ : ∃ k, m = i + k := ⟨m-i, by omega⟩
  suffices hh : ∀ k, i + k ≤ m →
      a i + (∑ j ∈ Finset.range (i+1), b j) ≤
        a (i+k) + ∑ j ∈ Finset.range (i+k+1), b j by
    simpa only [← hk] using hh k (by omega)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hkm
    exact (ih (by omega)).trans (step (i+k) (by omega))

private theorem row_boundary_triangle_lower {a b : ℕ → ℕ} {k : ℕ}
    (hend : a k = 0)
    (hdrop : ∀ i < k, a i ≤ a (i+1) + b (i+1)) (hpos : ∀ i < k, 1 ≤ b i) :
    ∑ i ∈ Finset.range k, a i ≤ ∑ i ∈ Finset.range (∑ j ∈ Finset.range (k+1), b j), i := by
  let B := ∑ j ∈ Finset.range (k+1), b j
  have hsum (i : ℕ) (hi : i ≤ k) : i ≤ ∑ j ∈ Finset.range i, b j := by
    simpa using (Finset.sum_le_sum (fun j hj => hpos j
      (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hi)) :
      (∑ j ∈ Finset.range i, (1 : ℕ)) ≤ ∑ j ∈ Finset.range i, b j)
  have hkb : k ≤ B := (hsum k le_rfl).trans (sum_range_tail_le (by omega))
  have hAi (i : ℕ) (hi : i < k) : a i ≤ B-1-i := by
    have hm := telescoping_row_drops hdrop i (Nat.le_of_lt hi)
    rw [hend, Nat.zero_add] at hm
    have hh := hsum (i+1) (by omega)
    change a i + (∑ j ∈ Finset.range (i+1), b j) ≤ B at hm
    omega
  calc
    _ ≤ ∑ i ∈ Finset.range k, (B-1-i) :=
      Finset.sum_le_sum fun i hi => hAi i (Finset.mem_range.mp hi)
    _ ≤ ∑ i ∈ Finset.range B, (B-1-i) := sum_range_tail_le hkb
    _ = ∑ i ∈ Finset.range B, i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => B - 1 - i),
        ← Fin.sum_univ_eq_sum_range (fun i => i)]
      simpa [Fin.rev, Nat.sub_sub, Nat.add_comm] using (Equiv.sum_comp (Fin.revPerm (n := B)) (fun i : Fin B => i.val))

private theorem row_boundary_triangle_upper {a b : ℕ → ℕ} {k : ℕ}
    (hend : a k = 0)
    (hdrop : ∀ i < k, a i ≤ a (i+1) + b i) (hpos : ∀ i < k, 1 ≤ b i) :
    ∑ i ∈ Finset.range k, a i ≤ ∑ i ∈ Finset.range ((∑ j ∈ Finset.range k, b j)+1), i := by
  let B := ∑ j ∈ Finset.range k, b j
  have hsum (i : ℕ) (hi : i ≤ k) : i ≤ ∑ j ∈ Finset.range i, b j := by
    simpa using (Finset.sum_le_sum (fun j hj => hpos j
      (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hi)) :
      (∑ j ∈ Finset.range i, (1 : ℕ)) ≤ ∑ j ∈ Finset.range i, b j)
  have hstep (j : ℕ) (hj : j < k) :
      a j + (∑ l ∈ Finset.range j, b l) ≤
        a (j+1) + ∑ l ∈ Finset.range (j+1), b l := by
    rw [Finset.sum_range_succ]
    have := hdrop j hj
    omega
  have hAi (i : ℕ) (hi : i < k) : a i ≤ B-i := by
    have hh (j : ℕ) (hj : i+j ≤ k) :
        a i + (∑ l ∈ Finset.range i, b l) ≤
          a (i+j) + ∑ l ∈ Finset.range (i+j), b l := by
      induction j with
      | zero => simp
      | succ j ih =>
        exact (ih (by omega)).trans (hstep (i+j) (by omega))
    have h := hh (k-i) (by omega)
    rw [show i+(k-i)=k by omega, hend, Nat.zero_add] at h
    have hs := hsum i (Nat.le_of_lt hi)
    change a i + (∑ l ∈ Finset.range i, b l) ≤ B at h
    omega
  have hkb : k ≤ B := hsum k le_rfl
  calc
    _ ≤ ∑ i ∈ Finset.range k, (B-i) :=
      Finset.sum_le_sum fun i hi => hAi i (Finset.mem_range.mp hi)
    _ ≤ ∑ i ∈ Finset.range (B+1), (B-i) := sum_range_tail_le (by omega)
    _ = ∑ i ∈ Finset.range (B+1), i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => B - i),
        ← Fin.sum_univ_eq_sum_range (fun i => i)]
      simpa [Fin.rev] using
        (Equiv.sum_comp (Fin.revPerm (n := B+1)) (fun i : Fin (B+1) => i.val))

private def widthAt {m n : ℕ} (s : Finset (Fin m × Fin n)) (i : ℕ) : ℕ :=
  if hi : i < m then (gridRow s ⟨i,hi⟩).card else 0

private theorem widthAt_fin {m n : ℕ} (s : Finset (Fin m × Fin n)) (i : Fin m) :
    widthAt s i.val = (gridRow s i).card := by
  simp [widthAt, i.isLt]

private theorem grid_card_widthAt {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    s.card = ∑ i ∈ Finset.range m, widthAt s i := by
  rw [grid_card_rows, ← Fin.sum_univ_eq_sum_range]
  simp only [widthAt_fin]

private theorem widthAt_antitone {m n : ℕ} {s : Finset (Fin m × Fin n)}
    (hs : gridDownward s) : Antitone (widthAt s) := by
  intro i j hij
  by_cases hj : j < m
  · simpa only [widthAt_fin s (⟨i, lt_of_le_of_lt hij hj⟩ : Fin m),
      widthAt_fin s (⟨j, hj⟩ : Fin m)] using
      gridRow_antitone hs (⟨j,hj⟩ : Fin m) ⟨i, lt_of_le_of_lt hij hj⟩ hij
  · simp [widthAt, hj]

private theorem widthAt_drop {m n : ℕ} {s : Finset (Fin m × Fin n)} (hs : gridDownward s)
    (i : ℕ) (h : i+1 < m) :
    widthAt s i ≤ widthAt s (i+1) + widthAt (boundary s) (i+1) := by
  have hi : i < m := by omega
  have hb := rowBoundary_drop hs (⟨i, hi⟩ : Fin m) ⟨i+1,h⟩ (Or.inl rfl)
  simp only [← widthAt_fin] at hb
  omega

private theorem smallFerrers_card_le {m n : ℕ} {s : Finset (Fin m × Fin n)}
    (hs : gridDownward s) (hn : widthAt s 0 < n) (hempty : ∃ i < m, widthAt s i = 0) :
    s.card ≤ ∑ i ∈ Finset.range (boundary s).card, i := by
  classical
  let k := Nat.find hempty
  have hk : k < m ∧ widthAt s k = 0 := Nat.find_spec hempty
  have hwidth (i : ℕ) (hi : i < k) : 0 < widthAt s i := by
    by_contra! he
    exact (Nat.find_min hempty hi) ⟨by omega, Nat.eq_zero_of_le_zero he⟩
  have hboundary (i : ℕ) (hi : i < k) : 1 ≤ widthAt (boundary s) i := by
    let j : Fin m := ⟨i, by omega⟩
    have h0 := hwidth i hi
    have hu := (widthAt_antitone hs (Nat.zero_le i)).trans_lt hn
    rw [widthAt_fin s j] at h0 hu
    rw [widthAt_fin (boundary s) j]
    exact rowBoundary_positive hs j h0 hu
  have htriangle := row_boundary_triangle_lower hk.2
    (fun i hi => widthAt_drop hs i (by omega)) hboundary
  have hsum : s.card = ∑ i ∈ Finset.range k, widthAt s i := by
    rw [grid_card_widthAt s]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro x _ hx
    have hx' : k ≤ x := by simpa using hx
    have hw := widthAt_antitone hs hx'
    omega
  rw [hsum]
  refine htriangle.trans (sum_range_tail_le ?_)
  rw [grid_card_widthAt (boundary s)]
  exact sum_range_tail_le (by omega)

private def repeatedGrowth {m n : ℕ} (s : Finset (Fin m × Fin n)) : ℕ → Finset (Fin m × Fin n)
  | 0 => s
  | k+1 => gridGrowth (repeatedGrowth s k)

private theorem mem_gridGrowth_exists {m n : ℕ} (s : Finset (Fin m × Fin n)) (v : Fin m × Fin n) :
    v ∈ gridGrowth s ↔ ∃ u ∈ s, u = v ∨ GuptaMedianBand.Adjacent u v := by
  rcases v with ⟨i,j⟩
  rw [mem_gridGrowth, mem_pathGrowth]
  simp only [mem_gridRow]
  constructor
  · rintro ((h | ⟨y, hy, h⟩) | ⟨x, h, hx⟩)
    · exact ⟨(i,j), h, Or.inl rfl⟩
    · refine ⟨(i,y), hy, Or.inr ?_⟩
      unfold consecutive at h
      rcases h with h | h
      · have hh : ((y.val : ℤ) - (j.val : ℤ)) = -1 := by omega
        simp [GuptaMedianBand.Adjacent, hh]
      · have hh : ((y.val : ℤ) - (j.val : ℤ)) = 1 := by omega
        simp [GuptaMedianBand.Adjacent, hh]
    · refine ⟨(x,j), hx, Or.inr ?_⟩
      unfold consecutive at h
      rcases h with h | h
      · have hh : ((x.val : ℤ) - (i.val : ℤ)) = -1 := by omega
        simp [GuptaMedianBand.Adjacent, hh]
      · have hh : ((x.val : ℤ) - (i.val : ℤ)) = 1 := by omega
        simp [GuptaMedianBand.Adjacent, hh]
  · rintro ⟨⟨x,y⟩, hxy, h | h⟩
    · cases h
      exact Or.inl (Or.inl hxy)
    · change Int.natAbs ((x.val : ℤ) - (i.val : ℤ)) +
        Int.natAbs ((y.val : ℤ) - (j.val : ℤ)) = 1 at h
      by_cases hxi : x = i
      · subst x
        exact Or.inl (Or.inr ⟨y, hxy, by
          unfold consecutive
          simp only [Int.sub_self, Int.natAbs_zero, Nat.zero_add] at h
          omega⟩)
      · have he : x.val ≠ i.val := fun hv => hxi (Fin.ext hv)
        have hyj : y = j := by apply Fin.ext; omega
        subst y
        right
        refine ⟨x, ?_, hxy⟩
        unfold consecutive
        simp only [Int.sub_self, Int.natAbs_zero, Nat.add_zero] at h
        omega

private theorem repeatedGrowth_lower {m n : ℕ} (s : Finset (Fin m × Fin n))
    (φ : Fin m × Fin n → ℤ) (hφ : ∀ x y, GuptaMedianBand.Adjacent x y → Int.natAbs (φ x - φ y) ≤ 1)
    (k : ℤ) (hs : ∀ x ∈ s, φ x ≤ k)
    (r : ℕ) (y : Fin m × Fin n) (hy : y ∈ repeatedGrowth s r) :
    φ y ≤ k + r := by
  induction r generalizing y with
  | zero =>
    exact by simpa using hs y hy
  | succ r ih =>
    obtain ⟨x, hx, hxy⟩ := (mem_gridGrowth_exists _ _).mp hy
    have hx' := ih x hx
    rcases hxy with rfl | h
    · omega
    · have := hφ x y h
      omega

private theorem repeatedGrowth_upper {m n : ℕ} (s : Finset (Fin m × Fin n))
    (φ : Fin m × Fin n → ℤ) (hφ : ∀ x y, GuptaMedianBand.Adjacent x y → Int.natAbs (φ x - φ y) ≤ 1)
    (k : ℤ) (hs : ∀ x ∈ s, k ≤ φ x)
    (r : ℕ) (y : Fin m × Fin n) (hy : y ∈ repeatedGrowth s r) :
    k - r ≤ φ y := by
  have hn : ∀ x y, GuptaMedianBand.Adjacent x y → Int.natAbs (-φ x - -φ y) ≤ 1 := by
    intro x y h
    rw [show -φ x - -φ y = -(φ x - φ y) by ring, Int.natAbs_neg]
    exact hφ x y h
  have he := repeatedGrowth_lower s (fun x => -φ x) hn (-k) (fun x hx => by
    have := hs x hx
    omega) r y hy
  omega

private def reflectCell {m n : ℕ} : (Fin m × Fin n) ≃ (Fin m × Fin n) :=
  Equiv.prodCongr Fin.revPerm Fin.revPerm

private theorem reflectCell_val {m n : ℕ} (v : Fin m × Fin n) :
    ((reflectCell v).1.val = m - (v.1.val+1)) ∧
    ((reflectCell v).2.val = n - (v.2.val+1)) :=
  ⟨rfl,rfl⟩

private theorem reflectCell_involutive {m n : ℕ} (v : Fin m × Fin n) :
    reflectCell (reflectCell v) = v := by
  rcases v with ⟨i,j⟩
  exact Prod.ext (Fin.rev_rev i) (Fin.rev_rev j)

private theorem adjacent_reflectCell {m n : ℕ} (u v : Fin m × Fin n) :
    GuptaMedianBand.Adjacent (reflectCell u) (reflectCell v) ↔ GuptaMedianBand.Adjacent u v := by
  have h₁ : (((reflectCell u).1.val : ℕ) : ℤ) - ((reflectCell v).1.val : ℤ) =
      -((u.1.val : ℤ) - (v.1.val : ℤ)) := by
    rw [(reflectCell_val u).1, (reflectCell_val v).1]
    have := u.1.isLt
    have := v.1.isLt
    omega
  have h₂ : (((reflectCell u).2.val : ℕ) : ℤ) - ((reflectCell v).2.val : ℤ) =
      -((u.2.val : ℤ) - (v.2.val : ℤ)) := by
    rw [(reflectCell_val u).2, (reflectCell_val v).2]
    have := u.2.isLt
    have := v.2.isLt
    omega
  unfold GuptaMedianBand.Adjacent
  rw [h₁,h₂,Int.natAbs_neg,Int.natAbs_neg]

private def reflectGrid {m n : ℕ} (s : Finset (Fin m × Fin n)) : Finset (Fin m × Fin n) :=
  s.map reflectCell.toEmbedding

private theorem mem_reflectGrid {m n : ℕ} (s : Finset (Fin m × Fin n)) (v : Fin m × Fin n) :
    v ∈ reflectGrid s ↔ reflectCell v ∈ s := by
  unfold reflectGrid
  rw [Finset.mem_map]
  constructor
  · rintro ⟨u, hu, h⟩
    change reflectCell u = v at h
    simpa only [← h, reflectCell_involutive] using hu
  · intro h
    exact ⟨reflectCell v, h, reflectCell_involutive v⟩

private theorem gridGrowth_reflectGrid {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    gridGrowth (reflectGrid s) = reflectGrid (gridGrowth s) := by
  ext v
  rw [mem_gridGrowth_exists, mem_reflectGrid, mem_gridGrowth_exists]
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨reflectCell u, (mem_reflectGrid _ _).mp hu, ?_⟩
    exact h.imp (congrArg reflectCell) ((adjacent_reflectCell _ _).mpr)
  · rintro ⟨u,hu,h⟩
    refine ⟨reflectCell u, (mem_reflectGrid _ _).mpr (by simpa only [reflectCell_involutive]), ?_⟩
    have hh : reflectCell (reflectCell u) = reflectCell v ∨
      GuptaMedianBand.Adjacent (reflectCell (reflectCell u)) (reflectCell v) := by
      simpa only [reflectCell_involutive] using h
    exact hh.imp (fun he => reflectCell.injective he) ((adjacent_reflectCell _ _).mp)

private theorem reflectGrid_complement {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    reflectGrid (Finset.univ \ s) = Finset.univ \ reflectGrid s := by
  ext v
  simp [mem_reflectGrid]

private theorem reflectGrid_sdiff {m n : ℕ} (s u : Finset (Fin m × Fin n)) :
    reflectGrid (s \ u) = reflectGrid s \ reflectGrid u := by
  ext v
  simp [mem_reflectGrid]

private theorem reflectGrid_card {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    (reflectGrid s).card = s.card := Finset.card_map _

private def reflectComplement {m n : ℕ} (s : Finset (Fin m × Fin n)) : Finset (Fin m × Fin n) :=
  reflectGrid (Finset.univ \ s)

private theorem reflectComplement_lower {m n : ℕ} {s : Finset (Fin m × Fin n)}
    (hs : gridDownward s) : gridDownward (reflectComplement s) := by
  intro i i' j j' hi hj
  simp only [reflectComplement, mem_reflectGrid, Finset.mem_sdiff, Finset.mem_univ, true_and]
  intro h h'
  apply h
  apply hs _ _ _ _ _ _ h'
  · change m - (i.val+1) ≤ m - (i'.val+1)
    omega
  · change n - (j.val+1) ≤ n - (j'.val+1)
    omega

private theorem boundary_reflectComplement_compl_card {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    (boundary (Finset.univ \ reflectComplement s)).card = (boundary s).card := by
  rw [reflectComplement, reflectGrid_complement]
  have he : Finset.univ \ (Finset.univ \ reflectGrid s) = reflectGrid s := by
    ext v
    simp
  rw [he]
  simp only [boundary, gridGrowth_reflectGrid, ← reflectGrid_sdiff, reflectGrid_card]

private theorem innerRowBoundary_positive {m n : ℕ} {s : Finset (Fin m × Fin n)}
    (hs : gridDownward s) (i : Fin m)
    (h₁ : 0 < (gridRow s i).card) (h₂ : (gridRow s i).card < n) :
    1 ≤ (gridRow (boundary (Finset.univ \ s)) i).card := by
  let j : Fin n := ⟨(gridRow s i).card, h₂⟩
  let prev : Fin n := ⟨(gridRow s i).card - 1, by omega⟩
  have h_in : (i,prev) ∈ s := (gridRow_width hs i prev).mpr (by dsimp [prev]; omega)
  have h_out : (i,j) ∈ (Finset.univ \ s) := by
    simp [gridRow_width hs, j]
  apply Finset.card_pos.mpr
  refine ⟨prev, (mem_gridRow _ _ _).mpr (Finset.mem_sdiff.mpr ⟨?_, by simp [h_in]⟩)⟩
  apply (mem_gridGrowth _ _ _).mpr
  apply Or.inl
  apply (mem_pathGrowth _ _).mpr
  exact Or.inr ⟨j, (mem_gridRow _ _ _).mpr h_out, Or.inr (by dsimp [prev,j]; omega)⟩

private theorem innerRowBoundary_drop {m n : ℕ} {s : Finset (Fin m × Fin n)}
    (hs : gridDownward s) (i j : Fin m) (hij : i.val + 1 = j.val) :
    (gridRow s i).card - (gridRow s j).card ≤ (gridRow (boundary (Finset.univ \ s)) i).card := by
  have hsub : gridRow s i \ gridRow s j ⊆ gridRow (boundary (Finset.univ \ s)) i := by
    intro k hk
    rw [Finset.mem_sdiff, mem_gridRow, mem_gridRow] at hk
    apply (mem_gridRow _ _ _).mpr
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_gridGrowth _ _ _).mpr (Or.inr ⟨j, Or.inr hij, by simp [hk.2]⟩), by simp [hk.1]⟩
  have hb := Finset.card_le_card hsub
  have he : gridRow s j ⊆ gridRow s i := fun k hk =>
    (mem_gridRow _ _ _).mpr (hs j i k k (by omega) le_rfl ((mem_gridRow _ _ _).mp hk))
  simpa [Finset.card_sdiff_of_subset he] using hb

private theorem innerWidthAt_drop {m n : ℕ} {s : Finset (Fin m × Fin n)}
    (hs : gridDownward s) (i : ℕ) (h : i+1 < m) :
    widthAt s i ≤ widthAt s (i+1) + widthAt (boundary (Finset.univ \ s)) i := by
  have hi : i < m := by omega
  have hb := innerRowBoundary_drop hs (⟨i,hi⟩ : Fin m) ⟨i+1,h⟩ rfl
  simp only [← widthAt_fin] at hb
  omega

private theorem smallFerrers_card_le_inner {m n : ℕ} {s : Finset (Fin m × Fin n)}
    (hs : gridDownward s) (hn : widthAt s 0 < n) (hempty : ∃ i < m, widthAt s i = 0) :
    s.card ≤ ∑ i ∈ Finset.range ((boundary (Finset.univ \ s)).card + 1), i := by
  classical
  let k := Nat.find hempty
  have hk : k < m ∧ widthAt s k = 0 := Nat.find_spec hempty
  have hwidth (i : ℕ) (hi : i < k) : 0 < widthAt s i := by
    by_contra! he
    exact (Nat.find_min hempty hi) ⟨by omega, Nat.eq_zero_of_le_zero he⟩
  have hboundary (i : ℕ) (hi : i < k) : 1 ≤ widthAt (boundary (Finset.univ \ s)) i := by
    let j : Fin m := ⟨i, by omega⟩
    have h0 := hwidth i hi
    have hu := (widthAt_antitone hs (Nat.zero_le i)).trans_lt hn
    rw [widthAt_fin s j] at h0 hu
    rw [widthAt_fin (boundary (Finset.univ \ s)) j]
    exact innerRowBoundary_positive hs j h0 hu
  have htriangle := row_boundary_triangle_upper hk.2
    (fun i hi => innerWidthAt_drop hs i (by omega)) hboundary
  have hsum : s.card = ∑ i ∈ Finset.range k, widthAt s i := by
    rw [grid_card_widthAt s]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro x _ hx
    have hx' : k ≤ x := by simpa using hx
    have hw := widthAt_antitone hs hx'
    omega
  rw [hsum]
  apply htriangle.trans
  apply sum_range_tail_le (Nat.succ_le_succ _)
  rw [grid_card_widthAt (boundary (Finset.univ \ s))]
  exact sum_range_tail_le (by omega)

private theorem gridRow_reflectComplement {m n : ℕ} (s : Finset (Fin m × Fin n)) (i : Fin m) :
    (gridRow (reflectComplement s) i).card = n - (gridRow s i.rev).card := by
  have h : gridRow (reflectComplement s) i =
      (Finset.univ \ gridRow s i.rev).map (Fin.revPerm (n:=n)).toEmbedding := by
    ext j
    simp only [mem_gridRow, reflectComplement, mem_reflectGrid, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_map]
    change (i.rev, j.rev) ∉ s ↔ ∃ k, (i.rev,k) ∉ s ∧ k.rev = j
    constructor
    · intro h
      exact ⟨j.rev,h,Fin.rev_rev j⟩
    · rintro ⟨k,h,hk⟩
      rw [← hk,Fin.rev_rev]
      exact h
  rw [h, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

private theorem widthAt_le {m n : ℕ} (s : Finset (Fin m × Fin n)) (i : ℕ) :
    widthAt s i ≤ n := by
  unfold widthAt
  split
  · simpa using Finset.card_le_univ (gridRow s _)
  · exact Nat.zero_le _

-- Below the short side of the rectangle, small boundaries force a triangular size bound.
private theorem boundary_lower_profile_of_downward {m n : ℕ} {s : Finset (Fin m × Fin n)}
    (hs : gridDownward s) (hn : 1 ≤ n) (hm : n ≤ m) :
    n ≤ (boundary s).card ∨
      s.card ≤ ∑ i ∈ Finset.range (boundary s).card, i ∨
      m*n - s.card ≤ ∑ i ∈ Finset.range ((boundary s).card+1), i := by
  classical
  let B := (boundary s).card
  by_cases hB : n ≤ B
  · exact Or.inl hB
  have hmpos : 0 < m := by omega
  have hzero := widthAt_le s 0
  by_cases hfull : widthAt s 0 = n
  · have hno : ∀ i < m, widthAt s i ≠ 0 := by
      intro i hi h
      have ht := telescoping_row_drops (a:=widthAt s) (b:=widthAt (boundary s)) (m:=i)
        (fun j hj => widthAt_drop hs j (by omega)) 0 (Nat.zero_le _)
      rw [hfull,h,Nat.zero_add] at ht
      have hsum : (∑ j ∈ Finset.range (i+1), widthAt (boundary s) j) ≤ B := by
        rw [show B = _ from grid_card_widthAt (boundary s)]
        exact sum_range_tail_le (by omega)
      omega
    let v := reflectComplement s
    have hv : gridDownward v := reflectComplement_lower hs
    have hv0 : widthAt v 0 < n := by
      let i : Fin m := ⟨0, hmpos⟩
      change widthAt v i.val < n
      rw [widthAt_fin v i, show v = reflectComplement s from rfl, gridRow_reflectComplement]
      have he := hno i.rev.val i.rev.isLt
      rw [widthAt_fin s i.rev] at he
      omega
    have hvlast : widthAt v (m-1) = 0 := by
      let i : Fin m := ⟨m-1, by omega⟩
      change widthAt v i.val = 0
      rw [widthAt_fin v i, show v = reflectComplement s from rfl, gridRow_reflectComplement]
      have hir : i.rev.val = 0 := by simp [i,Fin.rev]; omega
      rw [← widthAt_fin, hir, hfull, Nat.sub_self]
    have hc := smallFerrers_card_le_inner hv hv0 ⟨m-1, by omega, hvlast⟩
    change (reflectComplement s).card ≤ _ at hc
    rw [show (boundary (Finset.univ \ v)).card = B from boundary_reflectComplement_compl_card s,
      reflectComplement, reflectGrid_card, Finset.card_sdiff_of_subset (Finset.subset_univ _)] at hc
    exact Or.inr (Or.inr (by simpa using hc))
  · have hn' : widthAt s 0 < n := by omega
    by_cases he : ∃ i < m, widthAt s i = 0
    · exact Or.inr (Or.inl (smallFerrers_card_le hs hn' he))
    · have hn1 (i : Fin m) : 1 ≤ (gridRow (boundary s) i).card := by
        have hc : 0 < widthAt s i.val := by
          by_contra! h
          exact he ⟨i.val, i.isLt, Nat.eq_zero_of_le_zero h⟩
        have hd := (widthAt_antitone hs (Nat.zero_le i.val)).trans_lt hn'
        rw [widthAt_fin s i] at hc hd
        exact rowBoundary_positive hs i hc hd
      have hc : m ≤ B := by
        rw [show B = _ from grid_card_rows (boundary s)]
        simpa using (Finset.sum_le_sum (fun i _ => hn1 i) :
          (∑ i : Fin m, (1 : ℕ)) ≤ ∑ i, (gridRow (boundary s) i).card)
      omega

private theorem boundary_lower_profile {m n : ℕ} (s : Finset (Fin m × Fin n))
    (hn : 1 ≤ n) (hm : n ≤ m) :
    n ≤ (boundary s).card ∨
      s.card ≤ ∑ i ∈ Finset.range (boundary s).card, i ∨
      m*n - s.card ≤ ∑ i ∈ Finset.range ((boundary s).card+1), i := by
  have hs : gridDownward (compressBoth s) := compressBoth_lower s
  have hc := boundary_lower_profile_of_downward hs hn hm
  have hg := compressBoth_growth s
  have hb : (boundary (compressBoth s)).card ≤ (boundary s).card := by
    simp only [boundary_card, compressBoth_card]
    omega
  rw [compressBoth_card] at hc
  rcases hc with hc | hc | hc
  · exact Or.inl (hc.trans hb)
  · exact Or.inr (Or.inl (hc.trans (sum_range_tail_le hb)))
  · exact Or.inr (Or.inr (hc.trans (sum_range_tail_le (Nat.succ_le_succ hb))))

-- Order vertices by coordinate sum, breaking ties by increasing first coordinate.
private def gridRank {m n : ℕ} (v : Fin m × Fin n) := v.1.val + v.2.val

private def rankStart (n s : ℕ) := s - (n-1)
private def rankStop (m s : ℕ) := min (s+1) m
private def rankWidth (m n s : ℕ) := rankStop m s - rankStart n s

private def rankLayer (m n s : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (fun v => gridRank v = s)

private def rankPrefix (m n s k : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (fun v => gridRank v < s ∨ (gridRank v = s ∧ v.1.val < rankStart n s + k))

private def rankPartial (m n s k : ℕ) : Finset (Fin m × Fin n) :=
  (rankLayer m n s).filter (fun v => v.1.val < rankStart n s + k)

private theorem rankLayer_pos_interval {m n s : ℕ} (hn : 0 < n) (v : Fin m × Fin n) (hv : gridRank v = s) :
    rankStart n s ≤ v.1.val ∧ v.1.val < rankStop m s := by
  unfold gridRank at hv
  have := v.1.isLt
  have := v.2.isLt
  unfold rankStart rankStop
  omega

private theorem rankPartial_card {m n : ℕ} (hn : 0 < n) (s k : ℕ) :
    (rankPartial m n s k).card = min (rankWidth m n s) k := by
  classical
  let low := rankStart n s
  let high := min (rankStop m s) (low+k)
  let I := Finset.Ico low high
  have hCard : I.card = min (rankWidth m n s) k := by
    dsimp [I, high, low, rankWidth]
    rw [Nat.card_Ico]
    omega
  rw [← hCard]
  have he : (rankPartial m n s k).image (fun v => v.1.val) = I := by
    ext i
    rw [Finset.mem_image]
    simp only [I, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hlt := (Finset.mem_filter.mp hx).2
      have hr : gridRank x = s := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hz := rankLayer_pos_interval hn x hr
      exact ⟨hz.1, lt_min hz.2 hlt⟩
    · rintro ⟨hlo,hhi⟩
      have hstop : i < rankStop m s := (lt_min_iff.mp hhi).1
      have hi : i < m := hstop.trans_le (min_le_right _ _)
      have his : i ≤ s := by
        have := hstop.trans_le (min_le_left (s+1) m)
        omega
      have h2 : s-i < n := by
        change s-(n-1) ≤ i at hlo
        omega
      refine ⟨(⟨i,hi⟩,⟨s-i,h2⟩), ?_, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (lt_min_iff.mp hhi).2⟩
      change i + (s-i) = s
      omega
  rw [← he, Finset.card_image_of_injOn]
  intro x hx y hy h
  have hr : gridRank x = s := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hs : gridRank y = s := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
  change x.1.val = y.1.val at h
  apply Prod.ext (Fin.ext h)
  apply Fin.ext
  dsimp [gridRank] at hr hs
  omega

private theorem mem_rankPrefix {m n s k : ℕ} (v : Fin m × Fin n) :
    v ∈ rankPrefix m n s k ↔
      gridRank v < s ∨ (gridRank v = s ∧ v.1.val < rankStart n s + k) := by
  simp [rankPrefix]

private theorem rankPrefix_add_layer {m n : ℕ} (hn : 0 < n) (s k : ℕ) :
    (rankPrefix m n s k).card =
      (rankPrefix m n s 0).card + min (rankWidth m n s) k := by
  have hd : Disjoint (rankPrefix m n s 0) (rankPartial m n s k) := by
    rw [Finset.disjoint_left]
    intro v h₁ h₂
    have he : gridRank v = s := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
    rcases (mem_rankPrefix _).mp h₁ with h | ⟨_,h⟩
    · exact (Nat.ne_of_lt h) he
    have hr := (rankLayer_pos_interval hn v he).1
    omega
  have h : rankPrefix m n s k = rankPrefix m n s 0 ∪ rankPartial m n s k := by
    ext v
    simp only [Finset.mem_union, mem_rankPrefix, rankPartial, rankLayer, Finset.mem_filter,
      Finset.mem_univ, true_and, Nat.add_zero]
    omega
  rw [h,Finset.card_union_of_disjoint hd, rankPartial_card hn]

private theorem rankPrefix_full_layer {m n : ℕ} (hn : 0 < n) (s : ℕ)
    (k : ℕ) (hk : rankWidth m n s ≤ k) :
    rankPrefix m n s k = rankPrefix m n (s+1) 0 := by
  ext v
  have h (he : gridRank v = s) := rankLayer_pos_interval hn v he
  have h' (he : gridRank v = s+1) := rankLayer_pos_interval hn v he
  simp only [mem_rankPrefix]
  unfold rankWidth at hk
  constructor
  · omega
  · intro hv
    rcases hv with hv | ⟨hv, hi⟩
    · by_cases he : gridRank v = s
      · have h₂ := (h he).2
        exact Or.inr ⟨he, by omega⟩
      · exact Or.inl (by omega)
    · have h₁ := (h' hv).1
      omega

private theorem rankPrefix_card_succ {m n : ℕ} (hn : 0 < n) (s : ℕ) :
    (rankPrefix m n (s+1) 0).card = (rankPrefix m n s 0).card + rankWidth m n s := by
  rw [← rankPrefix_full_layer hn s (rankWidth m n s) le_rfl, rankPrefix_add_layer hn, min_self]

private theorem rankPrefix_card_zero {m n : ℕ} (_hn : 0 < n) : rankPrefix m n 0 0 = ∅ := by
  ext v
  simp [rankPrefix,rankStart]

private theorem rankPrefix_card_all {m n : ℕ} (k : ℕ) (hk : m+n-1 ≤ k) :
    rankPrefix m n k 0 = Finset.univ := by
  ext v
  have hi := v.1.isLt
  have hj := v.2.isLt
  change v ∈ rankPrefix m n k 0 ↔ v ∈ Finset.univ
  rw [mem_rankPrefix]
  simp only [Finset.mem_univ, iff_true]
  unfold gridRank
  omega

private theorem rankPrefix_rep {m n : ℕ} (hn : 0 < n) (a : ℕ) (ha : a ≤ m*n) :
    0 < a → ∃ r k : ℕ, 0 < k ∧ k ≤ rankWidth m n r ∧ (rankPrefix m n r k).card = a := by
  intro ha0
  classical
  let P (r : ℕ) := a ≤ (rankPrefix m n (r+1) 0).card
  have hex : ∃ r, P r := by
    refine ⟨m+n-1, ?_⟩
    simp only [P, rankPrefix_card_all _ (Nat.le_succ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    exact ha
  let r := Nat.find hex
  have hs : (rankPrefix m n r 0).card < a := by
    cases h : r with
    | zero => simpa [rankPrefix_card_zero hn] using ha0
    | succ q =>
      have hh : ¬ P q := Nat.find_min hex (by omega)
      simpa only [P, h, not_le] using hh
  have ht : a ≤ (rankPrefix m n r 0).card + rankWidth m n r := by
    have hh : P r := Nat.find_spec hex
    simpa only [P,rankPrefix_card_succ hn] using hh
  let k := a - (rankPrefix m n r 0).card
  have hk : k ≤ rankWidth m n r := by omega
  refine ⟨r,k,by omega,hk,?_⟩
  rw [rankPrefix_add_layer hn, min_eq_right hk]
  omega

private theorem gridGrowth_rankPrefix {m n : ℕ} (s k : ℕ) (hk : 0 < k) :
    gridGrowth (rankPrefix m n s k) =
      rankPrefix m n (s+1) (rankStart n s + k + 1 - rankStart n (s+1)) := by
  ext v
  rcases v with ⟨i,j⟩
  rw [mem_gridGrowth_exists, mem_rankPrefix]
  have he : rankStart n (s+1) + (rankStart n s + k + 1 - rankStart n (s+1)) =
      rankStart n s + k + 1 := by
    unfold rankStart
    omega
  rw [he]
  constructor
  · rintro ⟨⟨x,y⟩,hu,h | h⟩
    · cases h
      have hh := (mem_rankPrefix _).mp hu
      omega
    · have hh := (mem_rankPrefix _).mp hu
      change Int.natAbs ((x.val : ℤ) - (i.val : ℤ)) +
        Int.natAbs ((y.val : ℤ) - (j.val : ℤ)) = 1 at h
      simp only [gridRank] at hh ⊢
      omega
  · intro hv
    by_cases hh : gridRank (i,j) < s
    · exact ⟨(i,j), (mem_rankPrefix _).mpr (Or.inl hh), Or.inl rfl⟩
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · refine ⟨(i,j), (mem_rankPrefix _).mpr ?_, Or.inl rfl⟩
        simp only [gridRank]
        omega
      · let y : Fin n := ⟨j.val-1, by have := j.isLt; omega⟩
        refine ⟨(i,y), (mem_rankPrefix _).mpr ?_, Or.inr ?_⟩
        · simp only [gridRank] at hv ⊢
          dsimp [y]
          omega
        · have h : ((y.val : ℤ) - (j.val : ℤ)) = -1 := by dsimp [y]; omega
          simp [GuptaMedianBand.Adjacent, h]
    · let x : Fin m := ⟨i.val-1, by have := i.isLt; omega⟩
      refine ⟨(x,j), (mem_rankPrefix _).mpr ?_, Or.inr ?_⟩
      · simp only [gridRank] at hv ⊢
        dsimp [x]
        omega
      · have h : ((x.val : ℤ) - (i.val : ℤ)) = -1 := by dsimp [x]; omega
        simp [GuptaMedianBand.Adjacent, h]

private theorem gridGrowth_rankPrefix_boundary {m n : ℕ} (hn : 0 < n)
    (s k : ℕ) (hk : 0 < k) (hw : k ≤ rankWidth m n s) :
    (gridGrowth (rankPrefix m n s k)).card =
      (rankPrefix m n s k).card + rankWidth m n s - k +
        min (rankWidth m n (s+1)) (rankStart n s + k + 1 - rankStart n (s+1)) := by
  rw [gridGrowth_rankPrefix _ _ hk, rankPrefix_add_layer hn (s+1), rankPrefix_card_succ hn,
    rankPrefix_add_layer hn s k, min_eq_right hw]
  omega

private def cumulative (m n r : ℕ) : ℕ := (rankPrefix m n r 0).card

private theorem cumulative_succ {m n : ℕ} (hn : 0 < n) (r : ℕ) :
    cumulative m n (r+1) = cumulative m n r + rankWidth m n r :=
  rankPrefix_card_succ hn r

private theorem cumulative_monotone (m n : ℕ) : Monotone (cumulative m n) := by
  intro r s hrs
  by_cases he : r = s
  · subst s
    rfl
  apply Finset.card_le_card
  intro v hv
  rcases (mem_rankPrefix v).mp hv with h | ⟨h,_⟩
  · exact (mem_rankPrefix v).mpr (Or.inl (by omega))
  · exact (mem_rankPrefix v).mpr (Or.inl (by omega))

private theorem rankWidth_formula {m n : ℕ} (hn : 0 < n) (hm : n ≤ m) (r : ℕ) :
    rankWidth m n r = min (min (r+1) n) (m+n-1-r) := by
  unfold rankWidth rankStop rankStart
  omega

private theorem cumulative_low_eq {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (r : ℕ) (hr : r ≤ n) :
    cumulative m n r = ∑ i ∈ Finset.range (r+1), i := by
  induction r with
  | zero => simp [cumulative, rankPrefix_card_zero hn]
  | succ r ih =>
    rw [cumulative_succ hn, ih (by omega), Finset.sum_range_succ (f := fun i => i) (r+1)]
    have h := rankWidth_formula hn hm r
    omega

private theorem cumulative_reflection {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (r : ℕ)
    (_hr : r ≤ m+n-1) :
    cumulative m n (m+n-1-r) + cumulative m n r = m*n := by
  let A := rankPrefix m n r 0
  have ha : reflectGrid A = Finset.univ \ rankPrefix m n (m+n-1-r) 0 := by
    ext v
    simp only [mem_reflectGrid, A, mem_rankPrefix, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Nat.add_zero]
    have h₁ := (reflectCell_val v).1
    have h₂ := (reflectCell_val v).2
    have h₃ := fun (h : gridRank v = m+n-1-r) => rankLayer_pos_interval hn v h
    have h₄ := fun (h : gridRank (reflectCell v) = r) => rankLayer_pos_interval hn (reflectCell v) h
    have h₅ := v.1.isLt
    have h₆ := v.2.isLt
    have hx : gridRank (reflectCell v) + gridRank v = m+n-2 := by
      unfold gridRank
      omega
    constructor
    · intro hv huv
      rcases hv with h | ⟨h,hlt⟩
      · rcases huv with hu | ⟨hu,hlt⟩
        · omega
        · have hmm := (h₃ hu).1
          omega
      · have hmm := (h₄ h).1
        omega
    · intro hh
      have h : ¬ gridRank v < m+n-1-r := fun h => hh (Or.inl h)
      exact Or.inl (by omega)
  have hc := congrArg Finset.card ha
  simp only [reflectGrid_card, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
  have hle : (rankPrefix m n (m+n-1-r) 0).card ≤ m*n := by
    simpa using Finset.card_le_univ (rankPrefix m n (m+n-1-r) 0)
  change (rankPrefix m n r 0).card = _ at hc
  unfold cumulative
  omega

private theorem rankPrefix_boundary_le {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (r k : ℕ) (hk : 0 < k) (hw : k ≤ rankWidth m n r) :
    (boundary (rankPrefix m n r k)).card ≤ rankWidth m n r +
      (if r+1 < n then 1 else 0) := by
  rw [boundary_card, gridGrowth_rankPrefix_boundary hn r k hk hw]
  have h := rankWidth_formula hn hm r
  unfold rankStart
  split <;> omega

private theorem rankPrefix_boundary_le_n {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (r k : ℕ) (hk : 0 < k) (hw : k ≤ rankWidth m n r) :
    (boundary (rankPrefix m n r k)).card ≤ n := by
  have h := rankPrefix_boundary_le hn hm r k hk hw
  have hr := rankWidth_formula hn hm r
  split at h <;> omega

private theorem rankPrefix_boundary_le_small {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (r k B : ℕ) (hk : 0 < k) (hw : k ≤ rankWidth m n r) (hB : B < n)
    (hs : (rankPrefix m n r k).card ≤ ∑ i ∈ Finset.range B, i) :
    (boundary (rankPrefix m n r k)).card ≤ B := by
  have hS : (rankPrefix m n r k).card = cumulative m n r + k := by
    rw [rankPrefix_add_layer hn, min_eq_right hw]
    rfl
  have hB₀ : 0 < B := by
    by_contra! h
    have h0 : B = 0 := by omega
    simp [h0,hS] at hs
    omega
  have ht := cumulative_low_eq hn hm (B-1) (by omega)
  rw [Nat.sub_add_cancel hB₀] at ht
  have hlt : r < B-1 := by
    by_contra! hn'
    have h := cumulative_monotone m n hn'
    omega
  have h := rankPrefix_boundary_le hn hm r k hk hw
  have hR := rankWidth_formula hn hm r
  split at h <;> omega

private theorem rankPrefix_boundary_le_large {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (r k B : ℕ) (hk : 0 < k) (hw : k ≤ rankWidth m n r) (hB : B < n)
    (hs : m*n - (rankPrefix m n r k).card ≤ ∑ i ∈ Finset.range (B+1), i) :
    (boundary (rankPrefix m n r k)).card ≤ B := by
  let E := m+n-1-B
  have he : cumulative m n E + (∑ i ∈ Finset.range (B+1), i) = m*n := by
    have ha := cumulative_reflection (by omega : 0 < m) hn B (by omega)
    rw [cumulative_low_eq hn hm B (by omega)] at ha
    exact ha
  have hC : cumulative m n E ≤ (rankPrefix m n r k).card := by omega
  have hS : (rankPrefix m n r k).card = cumulative m n r + k := by
    rw [rankPrefix_add_layer hn, min_eq_right hw]
    rfl
  have hW := rankWidth_formula hn hm r
  have hR : E ≤ r+1 := by
    by_contra! h
    have ht := cumulative_monotone m n (show r+2 ≤ E by omega)
    have hu := cumulative_succ (m := m) hn r
    have hv := cumulative_succ (m := m) hn (r+1)
    rw [show r+1+1 = r+2 by omega] at hv
    have hw' := rankWidth_formula hn hm (r+1)
    dsimp only [E] at *
    omega
  have he' : n ≤ r+1 := by dsimp [E] at hR; omega
  by_cases hEq : E = r+1
  · have hF : k = rankWidth m n r := by
      rw [hEq, cumulative_succ hn r, hS] at hC
      omega
    have hf := gridGrowth_rankPrefix_boundary hn r k hk hw
    have hnxt := rankWidth_formula hn hm (r+1)
    rw [boundary_card, hf, hF]
    dsimp [E] at hEq
    omega
  · have h := rankPrefix_boundary_le hn hm r k hk hw
    dsimp [E] at hR hEq
    rw [ite_eq_right (by omega : ¬ r+1 < n)] at h
    omega

private theorem gridGrowth_mono {m n : ℕ} {s u : Finset (Fin m × Fin n)} (h : s ⊆ u) :
    gridGrowth s ⊆ gridGrowth u := by
  intro v hv
  obtain ⟨x,hx,hh⟩ := (mem_gridGrowth_exists _ _).mp hv
  exact (mem_gridGrowth_exists _ _).mpr ⟨x,h hx,hh⟩

private theorem rankPrefix_subsets {m n : ℕ} (r k s l : ℕ) :
    rankPrefix m n r k ⊆ rankPrefix m n s l ∨ rankPrefix m n s l ⊆ rankPrefix m n r k := by
  have h (r k s l : ℕ) (hrs : r < s ∨ (r = s ∧ k ≤ l)) :
      rankPrefix m n r k ⊆ rankPrefix m n s l := by
    intro x hx
    rcases (mem_rankPrefix x).mp hx with hx | ⟨hx,hk⟩
    · exact (mem_rankPrefix _).mpr (Or.inl (by omega))
    · rcases hrs with hr | ⟨hr,hl⟩
      · exact (mem_rankPrefix _).mpr (Or.inl (by omega))
      · subst s
        exact (mem_rankPrefix _).mpr (Or.inr ⟨hx,by omega⟩)
  rcases lt_trichotomy r s with hr | hr | hr
  · exact Or.inl (h r k s l (Or.inl hr))
  · by_cases hkl : k ≤ l
    · exact Or.inl (h r k s l (Or.inr ⟨hr,hkl⟩))
    · exact Or.inr (h s l r k (Or.inr ⟨hr.symm,by omega⟩))
  · exact Or.inr (h s l r k (Or.inl hr))

private theorem rankPrefix_subset_of_card {m n : ℕ} {r k s l : ℕ}
    (hc : (rankPrefix m n r k).card ≤ (rankPrefix m n s l).card) :
    rankPrefix m n r k ⊆ rankPrefix m n s l := by
  rcases rankPrefix_subsets (m:=m) (n:=n) r k s l with h | h
  · exact h
  · rw [Finset.eq_of_subset_of_card_le h hc]

-- Initial segments minimize the size of the closed neighborhood.
private theorem rankPrefix_growth_le {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (r k : ℕ) (hs : 0 < (rankPrefix m n r k).card)
    {u : Finset (Fin m × Fin n)} (hc : (rankPrefix m n r k).card ≤ u.card) :
    (gridGrowth (rankPrefix m n r k)).card ≤ (gridGrowth u).card := by
  have H : u.card ≤ m*n := by simpa using Finset.card_le_univ u
  obtain ⟨s,l,hl,hwl,hcu⟩ := rankPrefix_rep hn u.card H (hs.trans_le hc)
  have h : (boundary (rankPrefix m n s l)).card ≤ (boundary u).card := by
    by_cases hB : n ≤ (boundary u).card
    · exact (rankPrefix_boundary_le_n hn hm s l hl hwl).trans hB
    · rcases boundary_lower_profile u hn hm with hb | hb | hb
      · exact (hB hb).elim
      · exact rankPrefix_boundary_le_small hn hm s l _ hl hwl (by omega) (by simpa only [hcu] using hb)
      · exact rankPrefix_boundary_le_large hn hm s l _ hl hwl (by omega) (by simpa only [hcu] using hb)
  have hsub : rankPrefix m n r k ⊆ rankPrefix m n s l :=
    rankPrefix_subset_of_card (by rw [hcu]; exact hc)
  have hcard₁ : (rankPrefix m n s l).card ≤ (gridGrowth (rankPrefix m n s l)).card := by
    apply Finset.card_le_card
    intro v hv
    exact (mem_gridGrowth_exists _ _).mpr ⟨v,hv,Or.inl rfl⟩
  have hcard₂ : u.card ≤ (gridGrowth u).card := by
    apply Finset.card_le_card
    intro v hv
    exact (mem_gridGrowth_exists _ _).mpr ⟨v,hv,Or.inl rfl⟩
  have hfinal : (gridGrowth (rankPrefix m n s l)).card ≤ (gridGrowth u).card := by
    rw [boundary_card,boundary_card,hcu] at h
    omega
  exact (Finset.card_le_card (gridGrowth_mono hsub)).trans hfinal

private theorem repeatedGrowth_rankPrefix {m n : ℕ} (s k d : ℕ) (hk : 0 < k) :
    repeatedGrowth (rankPrefix m n s k) d =
      rankPrefix m n (s+d) (rankStart n s + k + d - rankStart n (s+d)) := by
  have h0 (d : ℕ) : rankStart n (s+d) ≤ rankStart n s + d := by
    unfold rankStart
    omega
  induction d with
  | zero =>
    simp only [repeatedGrowth, Nat.add_zero]
    congr 1
    omega
  | succ d ih =>
    simp only [repeatedGrowth, ih]
    let k' := rankStart n s + k + d - rankStart n (s+d)
    have hp : 0 < k' := by dsimp [k']; have := h0 d; omega
    rw [gridGrowth_rankPrefix (s+d) k' hp]
    rw [show s+(d+1) = s+d+1 by omega]
    congr 1
    dsimp [k']
    have := h0 d
    omega

private theorem repeatedGrowth_min {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (r k d : ℕ) (hk : 0 < k) (hs : 0 < (rankPrefix m n r k).card)
    {u : Finset (Fin m × Fin n)} (hc : (rankPrefix m n r k).card ≤ u.card) :
    (repeatedGrowth (rankPrefix m n r k) d).card ≤ (repeatedGrowth u d).card := by
  induction d with
  | zero => exact hc
  | succ d ih =>
    rw [repeatedGrowth,repeatedGrowth]
    have hg : 0 < (repeatedGrowth (rankPrefix m n r k) d).card := by
      have hmono (j : ℕ) : (rankPrefix m n r k).card ≤ (repeatedGrowth (rankPrefix m n r k) j).card := by
        induction j with
        | zero => rfl
        | succ j hj =>
          apply hj.trans
          apply Finset.card_le_card
          intro v hv
          exact (mem_gridGrowth_exists _ _).mpr ⟨v,hv,Or.inl rfl⟩
      exact hs.trans_le (hmono d)
    rw [repeatedGrowth_rankPrefix r k d hk] at hg ih ⊢
    exact rankPrefix_growth_le hn hm _ _ hg ih

private theorem rankWidth_pos {m n : ℕ} (hn : 0 < n) (hm : n ≤ m) (s : ℕ)
    (hs : s ≤ m+n-2) : 0 < rankWidth m n s := by
  rw [rankWidth_formula hn hm]
  omega

private theorem rankPrefix_size {m n : ℕ} (hn : 0 < n) (s k : ℕ)
    (hk : k ≤ rankWidth m n s) :
    (rankPrefix m n s k).card = cumulative m n s + k := by
  exact (rankPrefix_add_layer hn s k).trans (by rw [min_eq_right hk]; rfl)

private theorem repeatedGrowth_rankPrefix_card_lower {m n : ℕ} (hn : 0 < n)
    (s k d : ℕ) (hk : 0 < k) (h : k ≤ rankWidth m n (s+d)) :
    cumulative m n (s+d) + k ≤ (repeatedGrowth (rankPrefix m n s k) d).card := by
  rw [repeatedGrowth_rankPrefix _ _ _ hk, rankPrefix_add_layer hn]
  have hstart : rankStart n (s+d) ≤ rankStart n s + d := by
    unfold rankStart
    omega
  change _ ≤ cumulative m n (s+d) + _
  omega

private theorem repeatedGrowth_rankPrefix_card_full {m n : ℕ} (hn : 0 < n)
    (s d : ℕ) (h : 0 < rankWidth m n s) :
    (repeatedGrowth (rankPrefix m n s (rankWidth m n s)) d).card =
      cumulative m n (s+d+1) := by
  rw [repeatedGrowth_rankPrefix _ _ _ h, rankPrefix_add_layer hn, cumulative_succ hn]
  have hw : rankWidth m n (s+d) ≤
      rankStart n s + rankWidth m n s + d - rankStart n (s+d) := by
    unfold rankWidth rankStart rankStop
    omega
  rw [min_eq_left hw]
  rfl

-- The two median tails obey individual size bounds and a joint separation bound.
private theorem tail_sizes_bound {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (A B : Finset (Fin m × Fin n)) {t : ℕ} (ht : 1 ≤ t)
    (hA : 2 * (repeatedGrowth A (t-1)).card ≤ m*n)
    (hB : 2 * (repeatedGrowth B (t-1)).card ≤ m*n)
    (hAB : (repeatedGrowth A (2*t-1)).card + B.card ≤ m*n)
    (hBA : (repeatedGrowth B (2*t-1)).card + A.card ≤ m*n) :
    A.card + B.card ≤ cumulative m n ((m+n-2)/2+1-t) +
      cumulative m n ((m+n-2)-(m+n-2)/2+1-t) := by
  let D := m+n-2
  let c := D/2
  let e := D-c
  let l := c+1-t
  let u := e+1-t
  change A.card + B.card ≤ cumulative m n l + cumulative m n u
  have hce : c ≤ e ∧ e ≤ c+1 := by dsimp [c,e]; omega
  have hd : D+1 = m+n-1 := by dsimp [D]; omega
  have hc0 : c ≤ D := by dsimp [c]; omega
  have he0 : e ≤ D := by dsimp [e]; omega
  have hEcap : cumulative m n (c+1) + cumulative m n e = m*n := by
    have q := cumulative_reflection (by omega : 0 < m) hn (c+1) (by omega)
    have heq : m+n-1-(c+1) = e := by dsimp [e]; omega
    rw [heq, Nat.add_comm] at q
    exact q
  have hstrictEven (he : e = c) : m*n < 2 * cumulative m n (c+1) := by
    have hh := cumulative_succ (m:=m) hn c
    have hw := rankWidth_pos hn hm c hc0
    have hcap := hEcap
    rw [he] at hcap
    omega
  have hstrictBoth : m*n < 2 * cumulative m n (c+2) := by
    by_cases he : e = c
    · have h := hstrictEven he
      have h' := cumulative_monotone m n (show c+1 ≤ c+2 by omega)
      omega
    · have heq : e = c+1 := by omega
      have hw := rankWidth_pos hn hm (c+1) (by omega)
      have h' := cumulative_succ (m:=m) hn (c+1)
      rw [show c+1+1 = c+2 by omega] at h'
      have hcap := hEcap
      rw [heq] at hcap
      omega
  by_cases hts : t ≤ c+1
  · have hL0 : l ≤ D := by dsimp [l]; omega
    have hU0 : u ≤ D := by dsimp [u]; omega
    have hC : cumulative m n (c+t) + cumulative m n u = m*n := by
      have h' := cumulative_reflection (by omega : 0 < m) hn u (by omega)
      have hu' : m+n-1-u = c+t := by dsimp [u,e]; omega
      rw [hu'] at h'
      exact h'
    have hlim (X : Finset (Fin m × Fin n))
        (hX : 2*(repeatedGrowth X (t-1)).card ≤ m*n) :
        X.card ≤ cumulative m n l + rankWidth m n l ∧
          (e = c → X.card < cumulative m n l + rankWidth m n l) := by
      constructor
      · by_cases he : e = c
        · by_contra! hx
          let w := rankWidth m n l
          have hp : 0 < w := rankWidth_pos hn hm l hL0
          have hc : (rankPrefix m n l w).card = cumulative m n l + w :=
            rankPrefix_size hn l w le_rfl
          have hmin := repeatedGrowth_min hn hm l w (t-1) hp (by omega)
            (by omega : (rankPrefix m n l w).card ≤ X.card)
          rw [repeatedGrowth_rankPrefix_card_full hn l (t-1) hp] at hmin
          have heq : l+(t-1)+1 = c+1 := by dsimp [l]; omega
          rw [heq] at hmin
          have hbad := hstrictEven he
          omega
        · have heq : e = c+1 := by omega
          have hu : u = l+1 := by dsimp [u,l]; omega
          have hp := rankWidth_pos hn hm u hU0
          have hc := rankPrefix_size (m:=m) hn u 1 (by omega)
          by_contra! hbad
          have hc' := cumulative_succ (m:=m) hn l
          rw [← hu] at hc'
          have hmin := repeatedGrowth_min hn hm u 1 (t-1) Nat.zero_lt_one (by omega)
            (by omega : (rankPrefix m n u 1).card ≤ X.card)
          have hr : u+(t-1) = e := by dsimp [u]; omega
          have hd' := repeatedGrowth_rankPrefix_card_lower (m:=m) hn u 1 (t-1)
            Nat.zero_lt_one (by rw [hr]; exact rankWidth_pos hn hm e he0)
          rw [hr, heq] at hd'
          have hcap := hEcap
          rw [heq] at hcap
          omega
      · intro he
        by_contra! hbad
        let w := rankWidth m n l
        have hp : 0 < w := rankWidth_pos hn hm l hL0
        have hc : (rankPrefix m n l w).card = cumulative m n l + w :=
          rankPrefix_size hn l w le_rfl
        have hmin := repeatedGrowth_min hn hm l w (t-1) hp (by omega)
          (by omega : (rankPrefix m n l w).card ≤ X.card)
        rw [repeatedGrowth_rankPrefix_card_full hn l (t-1) hp] at hmin
        have heq : l+(t-1)+1 = c+1 := by dsimp [l]; omega
        rw [heq] at hmin
        have hbad' := hstrictEven he
        omega
    have hcore (X Y : Finset (Fin m × Fin n)) (hx : cumulative m n l < X.card)
        (hxcap : 2*(repeatedGrowth X (t-1)).card ≤ m*n)
        (hxy : (repeatedGrowth X (2*t-1)).card + Y.card ≤ m*n) :
        X.card + Y.card ≤ cumulative m n l + cumulative m n u := by
      let k := X.card - cumulative m n l
      have hk : 0 < k := by dsimp [k]; omega
      obtain ⟨hlimit,hstrict⟩ := hlim X hxcap
      have hkw : k ≤ rankWidth m n l := by dsimp [k]; omega
      have hkr : k ≤ rankWidth m n (c+t) := by
        have h₁ := rankWidth_formula hn hm l
        have h₂ := rankWidth_formula hn hm (c+t)
        by_cases hh : e = c
        · have h3 := hstrict hh
          dsimp [k,l,e,D] at *
          omega
        · dsimp [k,l,e,D] at *
          omega
      have hp := rankPrefix_size hn l k hkw
      have hmin := repeatedGrowth_min hn hm l k (2*t-1) hk (by omega)
        (by omega : (rankPrefix m n l k).card ≤ X.card)
      have heq : l+(2*t-1) = c+t := by dsimp [l]; omega
      have hlow := repeatedGrowth_rankPrefix_card_lower (m:=m) hn l k (2*t-1) hk (by rw [heq]; exact hkr)
      rw [heq] at hlow
      dsimp [k] at *
      omega
    by_cases hx : cumulative m n l < A.card
    · exact hcore A B hx hA hAB
    by_cases hy : cumulative m n l < B.card
    · have h := hcore B A hy hB hBA
      omega
    have hmono := cumulative_monotone m n (show l ≤ u by dsimp [l,u]; omega)
    omega
  · have hempty (X : Finset (Fin m × Fin n))
      (hx : 2*(repeatedGrowth X (t-1)).card ≤ m*n) : X.card = 0 := by
      by_contra! h
      have hw : rankWidth m n 0 = 1 := by rw [rankWidth_formula hn hm]; omega
      have hc := rankPrefix_size (m:=m) hn 0 1 (by omega)
      have hz : cumulative m n 0 = 0 := by simp [cumulative,rankPrefix_card_zero hn]
      have hp : 0 < (rankPrefix m n 0 1).card := by omega
      have hmin := repeatedGrowth_min hn hm 0 1 (t-1) Nat.zero_lt_one hp
        (by omega : (rankPrefix m n 0 1).card ≤ X.card)
      have ha := repeatedGrowth_rankPrefix_card_full hn 0 (t-1) (by omega : 0 < rankWidth m n 0)
      rw [hw] at ha
      rw [ha] at hmin
      have hplus : c+2 ≤ 0+(t-1)+1 := by omega
      have := cumulative_monotone m n hplus
      omega
    rw [hempty A hA, hempty B hB, Nat.zero_add]
    exact Nat.zero_le _

private def lowerTail {m n : ℕ} (f : Fin m × Fin n → ℤ) (k : ℤ) (t : ℕ) :
    Finset (Fin m × Fin n) := Finset.univ.filter (fun v => f v ≤ k - t)

private def upperTail {m n : ℕ} (f : Fin m × Fin n → ℤ) (k : ℤ) (t : ℕ) :
    Finset (Fin m × Fin n) := Finset.univ.filter (fun v => k + t ≤ f v)

private theorem lowerTail_median_growth {m n : ℕ} (f : Fin m × Fin n → ℤ)
    (hf : ∀ u v, GuptaMedianBand.Adjacent u v → Int.natAbs (f u - f v) ≤ 1)
    (k : ℤ) (hk : GuptaMedianBand.IsMedian f k) {t : ℕ} (ht : 1 ≤ t) :
    2 * (repeatedGrowth (lowerTail f k t) (t-1)).card ≤ m*n := by
  have hs : repeatedGrowth (lowerTail f k t) (t-1) ⊆ Finset.univ.filter (fun v => f v < k) := by
    intro v hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hu := repeatedGrowth_lower (lowerTail f k t) f hf (k-t)
      (fun _ h => (Finset.mem_filter.mp h).2) (t-1) v hv
    omega
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hs)).trans hk.1

private theorem upperTail_median_growth {m n : ℕ} (f : Fin m × Fin n → ℤ)
    (hf : ∀ u v, GuptaMedianBand.Adjacent u v → Int.natAbs (f u - f v) ≤ 1)
    (k : ℤ) (hk : GuptaMedianBand.IsMedian f k) {t : ℕ} (ht : 1 ≤ t) :
    2 * (repeatedGrowth (upperTail f k t) (t-1)).card ≤ m*n := by
  have hs : repeatedGrowth (upperTail f k t) (t-1) ⊆ Finset.univ.filter (fun v => k < f v) := by
    intro v hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hu := repeatedGrowth_upper (upperTail f k t) f hf (k+t)
      (fun _ h => (Finset.mem_filter.mp h).2) (t-1) v hv
    omega
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hs)).trans hk.2

private theorem median_tails_separation {m n : ℕ} (f : Fin m × Fin n → ℤ)
    (hf : ∀ u v, GuptaMedianBand.Adjacent u v → Int.natAbs (f u - f v) ≤ 1)
    (k : ℤ) {t : ℕ} (ht : 1 ≤ t) :
    (repeatedGrowth (lowerTail f k t) (2*t-1)).card + (upperTail f k t).card ≤ m*n ∧
    (repeatedGrowth (upperTail f k t) (2*t-1)).card + (lowerTail f k t).card ≤ m*n := by
  constructor
  · have hd : Disjoint (repeatedGrowth (lowerTail f k t) (2*t-1)) (upperTail f k t) := by
      rw [Finset.disjoint_left]
      intro v hv hupper
      have hl := repeatedGrowth_lower (lowerTail f k t) f hf (k-t)
        (fun _ h => (Finset.mem_filter.mp h).2) (2*t-1) v hv
      have hu : k + (t : ℤ) ≤ f v := (Finset.mem_filter.mp hupper).2
      omega
    rw [← Finset.card_union_of_disjoint hd]
    simpa using Finset.card_le_univ ((repeatedGrowth (lowerTail f k t) (2*t-1)) ∪ upperTail f k t)
  · have hd : Disjoint (repeatedGrowth (upperTail f k t) (2*t-1)) (lowerTail f k t) := by
      rw [Finset.disjoint_left]
      intro v hv hlower
      have hu := repeatedGrowth_upper (upperTail f k t) f hf (k+t)
        (fun _ h => (Finset.mem_filter.mp h).2) (2*t-1) v hv
      have hl : f v ≤ k - (t : ℤ) := (Finset.mem_filter.mp hlower).2
      omega
    rw [← Finset.card_union_of_disjoint hd]
    simpa using Finset.card_le_univ ((repeatedGrowth (upperTail f k t) (2*t-1)) ∪ lowerTail f k t)

private theorem band_plus_tails {m n : ℕ} (f : Fin m × Fin n → ℤ)
    (k : ℤ) {t : ℕ} (ht : 1 ≤ t) :
    GuptaMedianBand.band f k t + (lowerTail f k t).card + (upperTail f k t).card = m*n := by
  let inner := Finset.univ.filter (fun v : Fin m × Fin n => Int.natAbs (f v - k) ≤ t - 1)
  change inner.card + (lowerTail f k t).card + (upperTail f k t).card = m*n
  have hd₁ : Disjoint inner (lowerTail f k t) := by
    rw [Finset.disjoint_left]
    intro v hv h
    have hh : f v ≤ k - (t : ℤ) := (Finset.mem_filter.mp h).2
    have hi : Int.natAbs (f v - k) ≤ t-1 := (Finset.mem_filter.mp hv).2
    omega
  have hd₂ : Disjoint (inner ∪ lowerTail f k t) (upperTail f k t) := by
    rw [Finset.disjoint_left]
    intro v hv h
    have hh : k + (t : ℤ) ≤ f v := (Finset.mem_filter.mp h).2
    rcases Finset.mem_union.mp hv with h₁ | h₂
    · have hi : Int.natAbs (f v - k) ≤ t-1 := (Finset.mem_filter.mp h₁).2
      omega
    · have hi : f v ≤ k - (t : ℤ) := (Finset.mem_filter.mp h₂).2
      omega
  have hfull : (inner ∪ lowerTail f k t) ∪ upperTail f k t = Finset.univ := by
    ext v
    simp only [inner, lowerTail, upperTail, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  rw [← Finset.card_union_of_disjoint hd₁, ← Finset.card_union_of_disjoint hd₂, hfull]
  simp

private theorem card_rank_lt {m n : ℕ} (hn : 0 < n) (k : ℤ) :
    (Finset.univ.filter (fun v : Fin m × Fin n => (gridRank v : ℤ) < k)).card =
      cumulative m n k.toNat := by
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_rankPrefix, Nat.add_zero]
  have h (he : gridRank v = k.toNat) := (rankLayer_pos_interval hn v he).1
  omega

private theorem card_rank_gt {m n : ℕ} (_hm : 0 < m) (hn : 0 < n) (k : ℤ) :
    (Finset.univ.filter (fun v : Fin m × Fin n => k < (gridRank v : ℤ))).card =
      cumulative m n ((m+n-2 : ℕ) - k : ℤ).toNat := by
  let s := Finset.univ.filter (fun v : Fin m × Fin n => k < (gridRank v : ℤ))
  let u := Finset.univ.filter (fun v : Fin m × Fin n =>
      (gridRank v : ℤ) < ((m+n-2 : ℕ) : ℤ)-k)
  have h : reflectGrid s = u := by
    ext v
    simp only [s,u,mem_reflectGrid,Finset.mem_filter,Finset.mem_univ,true_and]
    have h₁ := (reflectCell_val v).1
    have h₂ := (reflectCell_val v).2
    have h₃ := v.1.isLt
    have h₄ := v.2.isLt
    unfold gridRank
    omega
  rw [← card_rank_lt hn]
  change s.card = u.card
  rw [← h, reflectGrid_card]

private theorem antidiagonal_eq_rank {m n : ℕ} (v : Fin m × Fin n) :
    GuptaMedianBand.antidiagonal v = (gridRank v : ℤ) + 2 := by
  unfold GuptaMedianBand.antidiagonal gridRank
  push_cast
  ring

-- Reflection controls the one or two possible integer medians of the coordinate sum.
private theorem antidiagonal_median_range {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (k : ℤ) (hk : GuptaMedianBand.IsMedian (GuptaMedianBand.antidiagonal (m:=m) (n:=n)) k) :
    (k = ((m+n-2)/2 : ℕ) + 2) ∨ (k = ((m+n-2)-(m+n-2)/2 : ℕ) + 2) := by
  let D := m+n-2
  let c := D/2
  let e := D-c
  change (k = (c : ℤ) + 2) ∨ (k = (e : ℤ) + 2)
  have hce : c ≤ e ∧ e ≤ c+1 := by dsimp [c,e]; omega
  have heD : e ≤ D := by dsimp [e]; omega
  have hstrict : m*n < 2 * cumulative m n (e+1) := by
    have hd := cumulative_reflection (by omega : 0 < m) hn (e+1)
      (by dsimp [D] at heD; omega)
    have hrev : m+n-1-(e+1) = c := by dsimp [e,D]; omega
    rw [hrev] at hd
    have hs := cumulative_succ (m:=m) hn e
    have hp := rankWidth_pos hn hm e heD
    have hmono := cumulative_monotone m n hce.1
    omega
  have hl : 2 * cumulative m n (k-2).toNat ≤ m*n := by
    have h := hk.1
    have hset : (Finset.univ.filter (fun v : Fin m × Fin n =>
        GuptaMedianBand.antidiagonal v < k)) =
        (Finset.univ.filter (fun v : Fin m × Fin n => (gridRank v : ℤ) < k-2)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, antidiagonal_eq_rank]
      omega
    rw [hset, card_rank_lt hn] at h
    exact h
  have hu : 2 * cumulative m n ((D : ℤ)+2-k).toNat ≤ m*n := by
    have h := hk.2
    have hset : (Finset.univ.filter (fun v : Fin m × Fin n =>
        k < GuptaMedianBand.antidiagonal v)) =
        (Finset.univ.filter (fun v : Fin m × Fin n => k-2 < (gridRank v : ℤ))) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, antidiagonal_eq_rank]
      omega
    rw [hset, card_rank_gt (by omega : 0 < m) hn] at h
    have heq : ((m+n-2 : ℕ) - (k-2) : ℤ) = (D : ℤ)+2-k := by dsimp [D]; omega
    rwa [heq] at h
  have hlo : (c : ℤ)+2 ≤ k := by
    by_contra! h
    have hh : e+1 ≤ ((D : ℤ)+2-k).toNat := by dsimp [e]; omega
    have := cumulative_monotone m n hh
    omega
  have hhi : k ≤ (e : ℤ)+2 := by
    by_contra! h
    have hh : e+1 ≤ (k-2).toNat := by omega
    have := cumulative_monotone m n hh
    omega
  omega

private theorem antidiagonal_tails_sum {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (k : ℤ) (hk : GuptaMedianBand.IsMedian (GuptaMedianBand.antidiagonal (m:=m) (n:=n)) k)
    (t : ℕ) :
    (lowerTail (GuptaMedianBand.antidiagonal (m:=m) (n:=n)) k t).card +
      (upperTail (GuptaMedianBand.antidiagonal (m:=m) (n:=n)) k t).card =
        cumulative m n ((m+n-2)/2+1-t) +
          cumulative m n ((m+n-2)-(m+n-2)/2+1-t) := by
  let D := m+n-2
  let c := D/2
  let e := D-c
  have hsum : c+e = D := by dsimp [c,e]; omega
  change _ = cumulative m n (c+1-t) + cumulative m n (e+1-t)
  have hsetL : lowerTail (GuptaMedianBand.antidiagonal (m:=m) (n:=n)) k t =
      Finset.univ.filter (fun v : Fin m × Fin n => (gridRank v : ℤ) < k-t-1) := by
    ext v
    simp only [lowerTail, Finset.mem_filter, Finset.mem_univ, true_and, antidiagonal_eq_rank]
    omega
  have hsetU : upperTail (GuptaMedianBand.antidiagonal (m:=m) (n:=n)) k t =
      Finset.univ.filter (fun v : Fin m × Fin n => k+t-3 < (gridRank v : ℤ)) := by
    ext v
    simp only [upperTail, Finset.mem_filter, Finset.mem_univ, true_and, antidiagonal_eq_rank]
    omega
  rw [hsetL,hsetU,card_rank_lt hn,card_rank_gt (by omega : 0 < m) hn]
  have hmed := antidiagonal_median_range hn hm k hk
  change (k = (c : ℤ)+2) ∨ (k = (e : ℤ)+2) at hmed
  rcases hmed with h | h
  · have hL : (k-t-1).toNat = c+1-t := by omega
    have hU : ((m+n-2 : ℕ) - (k+t-3) : ℤ).toNat = e+1-t := by
      change ((D : ℤ) - (k+t-3)).toNat = _
      omega
    rw [hL,hU]
  · have hL : (k-t-1).toNat = e+1-t := by omega
    have hU : ((m+n-2 : ℕ) - (k+t-3) : ℤ).toNat = c+1-t := by
      change ((D : ℤ) - (k+t-3)).toNat = _
      omega
    rw [hL,hU,Nat.add_comm]

private theorem median_band : median_band_proposition := by
  intro m n hn hm f hφ k ka hk ha t ht
  have hA := lowerTail_median_growth f hφ k hk ht
  have hB := upperTail_median_growth f hφ k hk ht
  obtain ⟨hAB,hBA⟩ := median_tails_separation f hφ k ht
  have hsum := tail_sizes_bound hn hm _ _ ht hA hB hAB hBA
  have ha' := antidiagonal_tails_sum hn hm ka ha t
  have hBand := band_plus_tails f k ht
  have hRank := band_plus_tails (GuptaMedianBand.antidiagonal (m:=m) (n:=n)) ka ht
  omega

private theorem path_product_adj {m n : ℕ} (v w : Fin m × Fin n) :
    (pathGraph m □ pathGraph n).Adj v w ↔ GuptaMedianBand.Adjacent v w := by
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  unfold GuptaMedianBand.Adjacent
  have h₁ : v.1 = w.1 ↔ v.1.val = w.1.val := Fin.ext_iff
  have h₂ : v.2 = w.2 ↔ v.2.val = w.2.val := Fin.ext_iff
  rw [h₁,h₂]
  omega

private theorem frozen_growth_eq {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    guptaSlowestChainClosedNeighborhood s = gridGrowth s := by
  classical
  ext v
  rw [mem_gridGrowth_exists]
  simp only [guptaSlowestChainClosedNeighborhood,Finset.mem_filter,Finset.mem_univ,true_and,
    path_product_adj]
  constructor
  · rintro (h | ⟨u,hu,h⟩)
    · exact ⟨v,h,Or.inl rfl⟩
    · exact ⟨u,hu,Or.inr h⟩
  · rintro ⟨u,hu,rfl | h⟩
    · exact Or.inl hu
    · exact Or.inr ⟨u,hu,h⟩

private theorem rankPrefix_ideal {m n : ℕ} (r k : ℕ) :
    guptaSlowestChainIsOrderIdeal (rankPrefix m n r k) := by
  intro u hu v hv₁ hv₂
  have h₁ : v.1.val ≤ u.1.val := hv₁
  have h₂ : v.2.val ≤ u.2.val := hv₂
  have he := (mem_rankPrefix u).mp hu
  apply (mem_rankPrefix v).mpr
  unfold gridRank at he ⊢
  omega

private theorem exists_rankPrefix_with_card {m n : ℕ} (hn : 0 < n) (a : ℕ) (ha : a ≤ m*n) :
    ∃ r k : ℕ, (rankPrefix m n r k).card = a := by
  by_cases hp : 0 < a
  · obtain ⟨r,k,_,_,hk⟩ := rankPrefix_rep hn a ha hp
    exact ⟨r,k,hk⟩
  · have hz : a = 0 := by omega
    exact ⟨0,0,by rw [rankPrefix_card_zero hn,hz,Finset.card_empty]⟩

private noncomputable def canonicalSet {m n : ℕ} (hn : 0 < n) (a : ℕ) (ha : a ≤ m*n) :
    Finset (Fin m × Fin n) :=
  let h := exists_rankPrefix_with_card hn a ha
  rankPrefix m n (Classical.choose h) (Classical.choose (Classical.choose_spec h))

private theorem canonicalSet_card {m n : ℕ} (hn : 0 < n) (a : ℕ) (ha : a ≤ m*n) :
    (canonicalSet hn a ha).card = a :=
  Classical.choose_spec (Classical.choose_spec (exists_rankPrefix_with_card hn a ha))

private theorem canonicalSet_eq_of_card {m n : ℕ} (hn : 0 < n) (r k : ℕ) (ha : (rankPrefix m n r k).card ≤ m*n) :
    canonicalSet hn (rankPrefix m n r k).card ha = rankPrefix m n r k := by
  have hc := canonicalSet_card hn (rankPrefix m n r k).card ha
  unfold canonicalSet at hc ⊢
  exact Finset.Subset.antisymm (rankPrefix_subset_of_card hc.le) (rankPrefix_subset_of_card hc.ge)

private theorem canonicalSet_growth_min {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (a : ℕ) (ha : a ≤ m*n) (v : Finset (Fin m × Fin n)) (hv : v.card = a) :
    (gridGrowth (canonicalSet hn a ha)).card ≤ (gridGrowth v).card := by
  by_cases hp : 0 < a
  · obtain ⟨r,k,_,_,hk⟩ := rankPrefix_rep hn a ha hp
    have hq : canonicalSet hn a ha = rankPrefix m n r k := by
      simpa only [hk] using canonicalSet_eq_of_card hn r k
        (by omega : (rankPrefix m n r k).card ≤ m*n)
    rw [hq]
    exact rankPrefix_growth_le hn hm r k (by omega) (by omega)
  · have hz : canonicalSet hn a ha = ∅ := Finset.card_eq_zero.mp
      (by rw [canonicalSet_card]; omega)
    rw [hz]
    have h : gridGrowth (∅ : Finset (Fin m × Fin n)) = ∅ := by
      ext v
      simp [mem_gridGrowth_exists]
    simp [h]

private theorem canonicalSet_ideal {m n : ℕ} (hn : 0 < n) (a : ℕ) (ha : a ≤ m*n) :
    guptaSlowestChainIsOrderIdeal (canonicalSet hn a ha) := by
  unfold canonicalSet
  exact rankPrefix_ideal _ _

private theorem nu_canonical {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (a : ℕ) (ha : a ≤ m*n) :
    guptaSlowestChainNu m n a = (gridGrowth (canonicalSet hn a ha)).card := by
  unfold guptaSlowestChainNu
  have hw : (gridGrowth (canonicalSet hn a ha)).card ∈
      {t : ℕ | ∃ A : Finset (Fin m × Fin n), guptaSlowestChainIsOrderIdeal A ∧
        A.card = a ∧ (guptaSlowestChainClosedNeighborhood A).card = t} :=
    ⟨_,canonicalSet_ideal hn a ha,canonicalSet_card hn a ha,by rw [frozen_growth_eq]⟩
  apply le_antisymm (Nat.sInf_le hw)
  apply le_csInf ⟨_,hw⟩
  rintro t ⟨v,_,hv,ht⟩
  rw [← ht,frozen_growth_eq]
  exact canonicalSet_growth_min hn hm a ha v hv

private theorem canonical_growth_subset {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    {a b : ℕ} (ha : a ≤ m*n) (hb : b ≤ m*n)
    (hg : guptaSlowestChainNu m n a ≤ b) :
    gridGrowth (canonicalSet hn a ha) ⊆ canonicalSet hn b hb := by
  rw [nu_canonical hn hm a ha] at hg
  have hB := canonicalSet_card hn b hb
  by_cases hp : 0 < a
  · obtain ⟨r,k,hk,_,he⟩ := rankPrefix_rep hn a ha hp
    have hC : canonicalSet hn a ha = rankPrefix m n r k := by
      subst a
      exact canonicalSet_eq_of_card hn r k ha
    rw [hC,gridGrowth_rankPrefix r k hk] at hg ⊢
    unfold canonicalSet at hB ⊢
    exact rankPrefix_subset_of_card (hg.trans hB.ge)
  · have ha0 : canonicalSet hn a ha = ∅ := Finset.card_eq_zero.mp
      (by rw [canonicalSet_card]; omega)
    rw [ha0]
    intro x hx
    simp [mem_gridGrowth_exists] at hx


private theorem realize_chain_window {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (c : ℤ → ℕ) (hc : guptaSlowestChainIsNuChain m n c) (lo hi : ℤ) (hh : lo ≤ hi) :
    ∃ f : Fin m × Fin n → ℤ,
      (∀ x, lo ≤ f x ∧ f x ≤ hi) ∧
      (∀ x y, GuptaMedianBand.Adjacent x y → Int.natAbs (f x - f y) ≤ 1) ∧
      ∀ ℓ ∈ Finset.Ico lo hi,
        (Finset.univ.filter (fun x : Fin m × Fin n => f x ≤ ℓ)).card = c ℓ := by
  classical
  let depth := (hi-lo).toNat
  have heq : lo + (depth : ℤ) = hi := by dsimp [depth]; omega
  let levels (j : ℕ) : Finset (Fin m × Fin n) :=
    if j < depth then canonicalSet hn (c (lo+j)) (hc.1 (lo+j)) else Finset.univ
  have htop : levels depth = Finset.univ := by simp [levels]
  have hstep (j : ℕ) : gridGrowth (levels j) ⊆ levels (j+1) := by
    by_cases hj : j+1 < depth
    · have hj' : j < depth := by omega
      have hg := hc.2 (lo+j)
      rw [show lo+(j:ℤ)+1 = lo+((j+1 : ℕ):ℤ) by omega] at hg
      simpa only [levels,ite_eq_left hj,ite_eq_left hj'] using
        (canonical_growth_subset hn hm (hc.1 (lo+j)) (hc.1 (lo+(j+1:ℕ))) hg)
    · simp [levels,hj]
  have hmono : Monotone levels := by
    apply monotone_nat_of_le_succ
    intro j x hx
    apply hstep j
    exact (mem_gridGrowth_exists _ _).mpr ⟨x,hx,Or.inl rfl⟩
  have hex (x : Fin m × Fin n) : ∃ j, x ∈ levels j := ⟨depth,by rw [htop]; exact Finset.mem_univ _⟩
  let height (x : Fin m × Fin n) := Nat.find (hex x)
  let f (x : Fin m × Fin n) : ℤ := lo+(height x : ℤ)
  have hf (x : Fin m × Fin n) (j : ℕ) : f x ≤ lo+j ↔ x ∈ levels j := by
    constructor
    · intro h
      have hle : height x ≤ j := by dsimp [f] at h; omega
      exact hmono hle (Nat.find_spec (hex x))
    · intro hx
      have hle : height x ≤ j := Nat.find_min' (hex x) hx
      dsimp [f]
      omega
  refine ⟨f,?_ ,?_ ,?_⟩
  · intro x
    have h := (hf x depth).mpr (by rw [htop]; exact Finset.mem_univ _)
    rw [heq] at h
    exact ⟨by dsimp [f]; omega,h⟩
  · intro x y hxy
    have hx : x ∈ levels (height x) := Nat.find_spec (hex x)
    have h₁ : y ∈ levels (height x+1) := hstep _ ((mem_gridGrowth_exists _ _).mpr ⟨x,hx,Or.inr hxy⟩)
    have hy : y ∈ levels (height y) := Nat.find_spec (hex y)
    have hyx : GuptaMedianBand.Adjacent y x := by
      rw [← path_product_adj] at hxy ⊢
      exact hxy.symm
    have h₂ : x ∈ levels (height y+1) := hstep _ ((mem_gridGrowth_exists _ _).mpr ⟨y,hy,Or.inr hyx⟩)
    have hh₁ := (hf y _).mpr h₁
    have hh₂ := (hf x _).mpr h₂
    dsimp [f] at hh₁ hh₂ ⊢
    omega
  · intro ℓ hℓ
    have hℓ := Finset.mem_Ico.mp hℓ
    let j := (ℓ-lo).toNat
    have hj : j < depth := by dsimp [j,depth]; omega
    have he : lo+(j:ℤ) = ℓ := by dsimp [j]; omega
    have eq : Finset.univ.filter (fun x : Fin m × Fin n => f x ≤ ℓ) = levels j := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,← he,hf]
    rw [eq]
    simp only [levels,ite_eq_left hj,canonicalSet_card,he]


private noncomputable def sublevelCount {α : Type*} [Fintype α] (f : α → ℤ) (ℓ : ℤ) :=
  (Finset.univ.filter (fun x => f x ≤ ℓ)).card

private noncomputable def superlevelCount {α : Type*} [Fintype α] (f : α → ℤ) (ℓ : ℤ) :=
  (Finset.univ.filter (fun x => ℓ < f x)).card

private theorem counts_partition {α : Type*} [Fintype α] (f : α → ℤ) (ℓ : ℤ) :
    sublevelCount f ℓ + superlevelCount f ℓ = Fintype.card α := by
  classical
  unfold sublevelCount superlevelCount
  have he : (Finset.univ.filter (fun x => f x ≤ ℓ)) ∪ (Finset.univ.filter (fun x => ℓ < f x)) =
      (Finset.univ : Finset α) := by
    ext x
    simp [le_or_gt]
  have hd : Disjoint (Finset.univ.filter (fun x => f x ≤ ℓ))
      (Finset.univ.filter (fun x => ℓ < f x)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge ((Finset.mem_filter.mp hx).2)) (Finset.mem_filter.mp hy).2
  rw [← Finset.card_union_of_disjoint hd, he,Finset.card_univ]

private noncomputable def crossingWeight {α : Type*} [Fintype α] (f : α → ℤ) (k ℓ : ℤ) :
    ℕ :=
  if ℓ < k then sublevelCount f ℓ else superlevelCount f ℓ

private theorem crossingWeight_as_sum {α : Type*} [Fintype α] (f : α → ℤ) (k ℓ : ℤ) :
    crossingWeight f k ℓ =
      ∑ x : α, if min (f x) k ≤ ℓ ∧ ℓ < max (f x) k then 1 else 0 := by
  classical
  by_cases h : ℓ < k
  · rw [crossingWeight,ite_eq_left h,sublevelCount,Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    have he : (f x ≤ ℓ) ↔ (min (f x) k ≤ ℓ ∧ ℓ < max (f x) k) := by omega
    simp only [he]
  · rw [crossingWeight,ite_eq_right h,superlevelCount,Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    have he : (ℓ < f x) ↔ (min (f x) k ≤ ℓ ∧ ℓ < max (f x) k) := by omega
    simp only [he]

private theorem crossing_sum_eq_cost {α : Type*} [Fintype α] (f : α → ℤ)
    (lo hi k : ℤ) (hf : ∀ x, lo ≤ f x ∧ f x ≤ hi) (hk : lo ≤ k ∧ k ≤ hi) :
    (∑ ℓ ∈ Finset.Ico lo hi, crossingWeight f k ℓ) =
      ∑ x : α, (f x-k).natAbs := by
  simp_rw [crossingWeight_as_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter]
  have he : (Finset.Ico lo hi).filter (fun ℓ => min (f x) k ≤ ℓ ∧ ℓ < max (f x) k) =
      Finset.Ico (min (f x) k) (max (f x) k) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have h₁ := (hf x).1
    have h₂ := (hf x).2
    have h₃ := hk.1
    have h₄ := hk.2
    omega
  rw [he]
  simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one, Int.card_Ico]
  omega

private theorem score_eq_cost_at_median {m n : ℕ} (f : Fin m × Fin n → ℤ)
    (lo hi k : ℤ) (hf : ∀ x, lo ≤ f x ∧ f x ≤ hi) (hk : lo ≤ k ∧ k ≤ hi)
    (hmed : GuptaMedianBand.IsMedian f k) :
    guptaSlowestChainScore m n (sublevelCount f) lo hi = ∑ x, (f x-k).natAbs := by
  rw [← crossing_sum_eq_cost f lo hi k hf hk]
  apply Finset.sum_congr rfl
  intro ℓ _
  have hN := counts_partition f ℓ
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hN
  change min (sublevelCount f ℓ) (m*n - sublevelCount f ℓ) = crossingWeight f k ℓ
  have hC : m*n - sublevelCount f ℓ = superlevelCount f ℓ := by omega
  rw [hC,crossingWeight]
  by_cases he : ℓ < k
  · rw [ite_eq_left he, min_eq_left]
    have hsub : Finset.univ.filter (fun x => f x ≤ ℓ) ⊆ Finset.univ.filter (fun x => f x < k) := by
      intro x h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp h).2).trans_lt he⟩
    have hc := Finset.card_le_card hsub
    change sublevelCount f ℓ ≤ _ at hc
    have hmed₁ := hmed.1
    omega
  · rw [ite_eq_right he,min_eq_right]
    have hsub : Finset.univ.filter (fun x => ℓ < f x) ⊆ Finset.univ.filter (fun x => k < f x) := by
      intro x h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (le_of_not_gt he).trans_lt (Finset.mem_filter.mp h).2⟩
    have hc := Finset.card_le_card hsub
    change superlevelCount f ℓ ≤ _ at hc
    have hmed₂ := hmed.2
    omega

private theorem score_le_cost {m n : ℕ} (f : Fin m × Fin n → ℤ)
    (lo hi k : ℤ) (hh : lo ≤ hi) (hf : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    guptaSlowestChainScore m n (sublevelCount f) lo hi ≤ ∑ x, (f x-k).natAbs := by
  let c := max lo (min k hi)
  have hc : lo ≤ c ∧ c ≤ hi := by dsimp [c]; omega
  calc
    _ ≤ ∑ ℓ ∈ Finset.Ico lo hi, crossingWeight f c ℓ := by
      apply Finset.sum_le_sum
      intro ℓ _
      have hN := counts_partition f ℓ
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hN
      change min (sublevelCount f ℓ) (m*n-sublevelCount f ℓ) ≤ crossingWeight f c ℓ
      unfold crossingWeight
      split <;> omega
    _ = ∑ x, (f x-c).natAbs := crossing_sum_eq_cost f lo hi c hf hc
    _ ≤ _ := Finset.sum_le_sum (fun x _ => by
      have h := hf x
      dsimp [c]
      omega)


private theorem exists_bounded_median {m n : ℕ} (f : Fin m × Fin n → ℤ)
    (lo hi : ℤ) (hlohi : lo ≤ hi) (hf : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    ∃ k, (lo ≤ k ∧ k ≤ hi) ∧ GuptaMedianBand.IsMedian f k := by
  classical
  let depth := (hi-lo).toNat
  have hdepth : lo + (depth : ℤ) = hi := by dsimp [depth]; omega
  have hfull : sublevelCount f hi = m*n := by
    have he : Finset.univ.filter (fun x => f x ≤ hi) = Finset.univ :=
      Finset.filter_true_of_mem (fun x _ => (hf x).2)
    simp [sublevelCount, he, Fintype.card_prod]
  have hex : ∃ j : ℕ, m*n ≤ 2 * sublevelCount f (lo+j) :=
    ⟨depth, by rw [hdepth,hfull]; omega⟩
  let j := Nat.find hex
  let k := lo + (j : ℤ)
  have hj : j ≤ depth := Nat.find_min' hex (by rw [hdepth,hfull]; omega)
  have hk : lo ≤ k ∧ k ≤ hi := by dsimp [k]; omega
  have hsub : m*n ≤ 2 * sublevelCount f k := Nat.find_spec hex
  have hsum := counts_partition f k
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
  refine ⟨k,hk,?_,?_⟩
  · by_cases hj0 : j = 0
    · have he : Finset.univ.filter (fun x => f x < k) = ∅ := by
        ext x
        have hx := (hf x).1
        simp [k,hj0,not_lt_of_ge hx]
      simp [he]
    · have hprev : j-1 < Nat.find hex := by change j-1 < j; omega
      have hminimal := Nat.find_min hex hprev
      have he : Finset.univ.filter (fun x => f x < k) =
          Finset.univ.filter (fun x => f x ≤ lo+((j-1 : ℕ) : ℤ)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp [k]
        omega
      rw [he]
      change 2 * sublevelCount f (lo+((j-1 : ℕ) : ℤ)) ≤ m*n
      omega
  · change 2 * superlevelCount f k ≤ m*n
    omega

private theorem dispersion_as_tail_sum {m n : ℕ} (f : Fin m × Fin n → ℤ)
    (k : ℤ) (D : ℕ) (hD : ∀ x, (f x-k).natAbs ≤ D) :
    (∑ x, (f x-k).natAbs) =
      ∑ i ∈ Finset.range D, (m*n - GuptaMedianBand.band f k (i+1)) := by
  classical
  have hcount (i : ℕ) : m*n - GuptaMedianBand.band f k (i+1) =
      (Finset.univ.filter (fun x => i < (f x-k).natAbs)).card := by
    have he : (Finset.univ.filter (fun x => i < (f x-k).natAbs)) =
        Finset.univ \ (Finset.univ.filter (fun x => (f x-k).natAbs ≤ i)) := by
      ext x
      simp
    rw [he, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp [GuptaMedianBand.band, Fintype.card_prod]
  simp_rw [hcount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter]
  have he : (Finset.range D).filter (fun i => i < (f x-k).natAbs) =
      Finset.range (f x-k).natAbs := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have hx := hD x
    omega
  rw [he]
  simp

private theorem median_cost_le_antidiagonal {m n : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (f : Fin m × Fin n → ℤ)
    (hLip : ∀ x y, GuptaMedianBand.Adjacent x y → (f x-f y).natAbs ≤ 1)
    (k ka lo hi : ℤ) (hf : ∀ x, lo ≤ f x ∧ f x ≤ hi) (hk : lo ≤ k ∧ k ≤ hi)
    (hka : 2 ≤ ka ∧ ka ≤ (m : ℤ)+n) (hmed : GuptaMedianBand.IsMedian f k)
    (hamed : GuptaMedianBand.IsMedian (GuptaMedianBand.antidiagonal (m:=m) (n:=n)) ka) :
    (∑ x, (f x-k).natAbs) ≤
      ∑ x, (GuptaMedianBand.antidiagonal (m:=m) (n:=n) x-ka).natAbs := by
  let D := (hi-lo).toNat + m+n
  have hfD (x : Fin m × Fin n) : (f x-k).natAbs ≤ D := by
    have hx := hf x
    dsimp [D]
    omega
  have haD (x : Fin m × Fin n) :
      (GuptaMedianBand.antidiagonal x-ka).natAbs ≤ D := by
    have h₁ := x.1.isLt
    have h₂ := x.2.isLt
    unfold GuptaMedianBand.antidiagonal
    dsimp [D]
    omega
  rw [dispersion_as_tail_sum f k D hfD, dispersion_as_tail_sum _ ka D haD]
  apply Finset.sum_le_sum
  intro i _
  have hband := median_band m n hn hm f hLip k ka hmed hamed (i+1) (by omega)
  omega

private theorem antidiagonal_bounds {m n : ℕ} (v : Fin m × Fin n) :
    2 ≤ guptaSlowestChainAntidiagonalHeight v ∧
      guptaSlowestChainAntidiagonalHeight v ≤ (m : ℤ)+n := by
  have h₁ := v.1.isLt
  have h₂ := v.2.isLt
  unfold guptaSlowestChainAntidiagonalHeight
  omega

private theorem antidiagonal_nuChain (m n : ℕ) :
    guptaSlowestChainIsNuChain m n (guptaSlowestChainAntidiagonalCounts m n) := by
  classical
  let levels (ℓ : ℤ) : Finset (Fin m × Fin n) :=
    Finset.univ.filter (fun v => guptaSlowestChainAntidiagonalHeight v ≤ ℓ)
  change (∀ ℓ, (levels ℓ).card ≤ m*n) ∧
    (∀ ℓ, guptaSlowestChainNu m n (levels ℓ).card ≤ (levels (ℓ+1)).card)
  constructor
  · intro ℓ
    simpa [Fintype.card_prod] using Finset.card_le_card (Finset.subset_univ (levels ℓ))
  · intro ℓ
    have hmem (v : Fin m × Fin n) (t : ℤ) :
        v ∈ levels t ↔ guptaSlowestChainAntidiagonalHeight v ≤ t := by simp [levels]
    have hideal : guptaSlowestChainIsOrderIdeal (levels ℓ) := by
      intro u hu v h₁ h₂
      change v.1.val ≤ u.1.val at h₁
      change v.2.val ≤ u.2.val at h₂
      rw [hmem] at hu ⊢
      unfold guptaSlowestChainAntidiagonalHeight at hu ⊢
      omega
    have hg : guptaSlowestChainClosedNeighborhood (levels ℓ) ⊆ levels (ℓ+1) := by
      intro v hv
      rw [hmem]
      rw [frozen_growth_eq, mem_gridGrowth_exists] at hv
      obtain ⟨u,hu,he | ha⟩ := hv
      · subst v
        have h := (hmem u ℓ).mp hu
        omega
      · have h := (hmem u ℓ).mp hu
        unfold GuptaMedianBand.Adjacent at ha
        unfold guptaSlowestChainAntidiagonalHeight at h ⊢
        omega
    apply le_trans _ (Finset.card_le_card hg)
    apply Nat.sInf_le
    exact ⟨levels ℓ, hideal, rfl, rfl⟩

-- Coarea turns the pointwise band comparison into the chain extremum.
theorem wishpool_solution : wishpool_target_prop := by
  intro m n hn hm
  let a := guptaSlowestChainAntidiagonalHeight (m:=m) (n:=n)
  let top : ℤ := (m : ℤ)+n
  have htop : 2 ≤ top := by dsimp [top]; omega
  have ha (x : Fin m × Fin n) : 2 ≤ a x ∧ a x ≤ top := antidiagonal_bounds x
  obtain ⟨ka,hka,hamed⟩ := exists_bounded_median a 2 top htop ha
  have hscore := score_eq_cost_at_median a 2 top ka ha hka hamed
  have hdisp : guptaSlowestChainScore m n (sublevelCount a) 2 top =
      guptaSlowestChainDispersionBound m n := by
    unfold guptaSlowestChainDispersionBound
    apply le_antisymm
    · apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨k,rfl⟩
      exact score_le_cost a 2 top k htop ha
    · rw [hscore]
      exact Nat.sInf_le ⟨ka,rfl⟩
  refine ⟨antidiagonal_nuChain m n, hdisp, ?_⟩
  intro c hc lo hi
  by_cases hh : lo ≤ hi
  · obtain ⟨f,hf,hLip,hc'⟩ := realize_chain_window hn hm c hc lo hi hh
    obtain ⟨k,hk,hmed⟩ := exists_bounded_median f lo hi hh hf
    have he : guptaSlowestChainScore m n c lo hi =
        guptaSlowestChainScore m n (sublevelCount f) lo hi := by
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      rw [show sublevelCount f ℓ = c ℓ from hc' ℓ hℓ]
    rw [he,score_eq_cost_at_median f lo hi k hf hk hmed,← hdisp,hscore]
    exact median_cost_le_antidiagonal hn hm f hLip k ka lo hi hf hk hka hmed hamed
  · have he : Finset.Ico lo hi = ∅ := Finset.Ico_eq_empty (by omega)
    simp [guptaSlowestChainScore,he]
