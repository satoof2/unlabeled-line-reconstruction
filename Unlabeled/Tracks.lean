module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Partitions of incomplete three-view observations

The finite combinatorics in the first half of the proof of the deletion theorem `th:missing`.
An observation is an element of a finite set `O`, and `v x` is the view it belongs to. An
explanation groups `O` into tracks, one for each world line, with at most one observation per view
in each track. As every line is observed at least once, the tracks are the parts of a
`Finpartition O`. The visibility pattern is not fixed and may differ between two explanations of
the same `O`.

* `IsTracking.excess_eq`, `IsTracking.deletions_eq`: `K = a - s` and `D = p + 2s`.
* `IsTracking.card_singles_eq`: a competitor with `u` triples has `u - K` singletons.
* `IsTracking.exists_resplit`: any `h` triples with `K ≤ h` can be kept while each remaining triple
  is split, together with its own singleton, into two pairs.
* `IsTracking.exists_resplit_toNat`: the case `h = max 0 K`.

No geometry enters. That the new pairs have valid lifts is a separate matter.
-/

@[expose] public section

namespace Unlabeled

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {O : Finset α}

/-! ### Grouping by a label -/

/-- The partition of `O` into the nonempty fibers of a label. -/
def groupBy (O : Finset α) (f : α → β) : Finpartition O :=
  .ofExistsUnique ((O.image f).image fun b => O.filter (f · = b))
    (by simp only [mem_image]; rintro _ ⟨b, -, rfl⟩; exact filter_subset _ _)
    (by
      intro x hx
      refine ⟨O.filter (f · = f x), ⟨mem_image_of_mem _ (mem_image_of_mem _ hx), by simp [hx]⟩, ?_⟩
      rintro t ⟨ht, hxt⟩
      obtain ⟨b, -, rfl⟩ := mem_image.mp ht
      rw [(mem_filter.mp hxt).2])
    (by
      simp only [mem_image, not_exists, not_and]
      rintro _ ⟨x, hx, rfl⟩ h
      exact notMem_empty x (h ▸ mem_filter.mpr ⟨hx, rfl⟩))

theorem groupBy_parts (O : Finset α) (f : α → β) :
    (groupBy O f).parts = (O.image f).image fun b => O.filter (f · = b) := rfl

/-- There is one part for each label in use. -/
theorem card_groupBy_parts (O : Finset α) (f : α → β) :
    (groupBy O f).parts.card = (O.image f).card := by
  rw [groupBy_parts]
  refine card_image_of_injOn fun b hb c _ h => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp hb)
  have hx' : x ∈ O.filter (f · = f x) := mem_filter.mpr ⟨hx, rfl⟩
  have h' : O.filter (f · = f x) = O.filter (f · = c) := h
  rw [h'] at hx'
  exact (mem_filter.mp hx').2

/-! ### Trackings and their counts -/

/-- Each part has at most one observation in each view. -/
def IsTracking (v : α → Fin 3) (P : Finpartition O) : Prop :=
  ∀ B ∈ P.parts, Set.InjOn v B

/-- The tracks of length `k`. -/
def tracks (P : Finpartition O) (k : ℕ) : Finset (Finset α) := P.parts.filter (·.card = k)

@[simp]
theorem mem_tracks {P : Finpartition O} {k : ℕ} {B : Finset α} :
    B ∈ tracks P k ↔ B ∈ P.parts ∧ B.card = k := mem_filter

/-- The integer `K = N - 2n` of the paper, for `N` observations of `n` lines. -/
def excess (O : Finset α) (n : ℕ) : ℤ := O.card - 2 * n

/-- The number `D = 3n - N` of deletions. -/
def deletions (O : Finset α) (n : ℕ) : ℤ := 3 * n - O.card

omit [DecidableEq α] in
/-- `K = n - D`. -/
theorem excess_eq_sub_deletions (O : Finset α) (n : ℕ) : excess O n = n - deletions O n := by
  simp only [excess, deletions]; omega

omit [DecidableEq α] in
/-- `N = m₁ + m₂ + m₃`. -/
theorem card_eq_sum_views (v : α → Fin 3) (O : Finset α) :
    O.card = ∑ i, (O.filter (v · = i)).card :=
  card_eq_sum_card_fiberwise fun _ _ => mem_coe.mpr (mem_univ _)

/-- A labelling of the observations by lines, injective within each view, gives a tracking. -/
theorem isTracking_groupBy {v : α → Fin 3} {f : α → β}
    (h : ∀ x ∈ O, ∀ y ∈ O, f x = f y → v x = v y → x = y) : IsTracking v (groupBy O f) := by
  intro B hB x hx y hy hv
  rw [groupBy_parts] at hB
  obtain ⟨b, -, rfl⟩ := mem_image.mp hB
  obtain ⟨hxO, hx⟩ := mem_filter.mp (mem_coe.mp hx)
  obtain ⟨hyO, hy⟩ := mem_filter.mp (mem_coe.mp hy)
  exact h x hxO y hyO (hx.trans hy.symm) hv

namespace IsTracking

variable {v : α → Fin 3} {P Q : Finpartition O} {n : ℕ}

theorem card_le_three (hP : IsTracking v P) {B : Finset α} (hB : B ∈ P.parts) : B.card ≤ 3 := by
  simpa using card_le_card_of_injOn v (fun _ _ => mem_coe.mpr (mem_univ _)) (hP B hB)

theorem card_mem (hP : IsTracking v P) {B : Finset α} (hB : B ∈ P.parts) :
    B.card = 3 ∨ B.card = 2 ∨ B.card = 1 := by
  have h₁ := hP.card_le_three hB
  have h₂ := (P.nonempty_of_mem_parts hB).card_pos
  omega

/-- `n = a + p + s`. -/
theorem card_parts_eq (hP : IsTracking v P) :
    P.parts.card = (tracks P 3).card + (tracks P 2).card + (tracks P 1).card := by
  simp only [tracks, card_filter, ← sum_add_distrib, card_eq_sum_ones P.parts]
  refine sum_congr rfl fun B hB => ?_
  rcases hP.card_mem hB with h | h | h <;> simp [h]

/-- `N = 3a + 2p + s`. -/
theorem card_eq (hP : IsTracking v P) :
    O.card = 3 * (tracks P 3).card + 2 * (tracks P 2).card + (tracks P 1).card := by
  rw [← P.sum_card_parts]
  simp only [tracks, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun B hB => ?_
  rcases hP.card_mem hB with h | h | h <;> simp [h]

/-- `D = p + 2s`. -/
theorem deletions_eq (hP : IsTracking v P) (hn : P.parts.card = n) :
    deletions O n = (tracks P 2).card + 2 * (tracks P 1).card := by
  have h₁ := hP.card_parts_eq
  have h₂ := hP.card_eq
  simp only [deletions]
  omega

/-- `K = a - s`. -/
theorem excess_eq (hP : IsTracking v P) (hn : P.parts.card = n) :
    excess O n = (tracks P 3).card - (tracks P 1).card := by
  have h₁ := hP.card_parts_eq
  have h₂ := hP.card_eq
  simp only [excess]
  omega

/-- Every explanation by `n` tracks with `u` triples has `u - K` singletons. -/
theorem card_singles_eq (hQ : IsTracking v Q) (hn : Q.parts.card = n) :
    ((tracks Q 1).card : ℤ) = (tracks Q 3).card - excess O n := by
  rw [hQ.excess_eq hn]; omega

/-- Every explanation by `n` tracks has at least `K` triples. -/
theorem excess_le (hQ : IsTracking v Q) (hn : Q.parts.card = n) :
    excess O n ≤ (tracks Q 3).card := by
  rw [hQ.excess_eq hn]; omega

/-- Two explanations by equally many tracks have the same difference of triples and singletons. -/
theorem card_triples_add_card_singles (hP : IsTracking v P) (hQ : IsTracking v Q)
    (h : Q.parts.card = P.parts.card) :
    (tracks Q 3).card + (tracks P 1).card = (tracks P 3).card + (tracks Q 1).card := by
  have h₁ := hP.excess_eq rfl
  have h₂ := hQ.excess_eq h
  omega

/-- If the true explanation has no singleton and all triples of a competitor are true, the
competitor uses every true triple and has no singleton either. -/
theorem triples_eq_of_subset (hP : IsTracking v P) (hQ : IsTracking v Q)
    (h : Q.parts.card = P.parts.card) (hs : tracks P 1 = ∅) (hsub : tracks Q 3 ⊆ tracks P 3) :
    tracks Q 3 = tracks P 3 ∧ tracks Q 1 = ∅ := by
  have h₁ := hP.card_triples_add_card_singles hQ h
  have h₂ := card_le_card hsub
  rw [hs, card_empty] at h₁
  exact ⟨eq_of_subset_of_card_le hsub (by omega), card_eq_zero.mp (by omega)⟩

end IsTracking

/-! ### Splitting surplus triples -/

/-- The data of a splitting. `Z` contains one observation from each triple to be split, and `g z`
is the singleton assigned to the triple of `z`, in a different view from `z`. The observation of
the triple in the view of `g z`, if any, thus stays in the other pair. -/
structure SplitData (v : α → Fin 3) (P : Finpartition O) (Z : Finset α) (g : α → α) : Prop where
  card_part : ∀ z ∈ Z, (P.part z).card = 3
  part_injOn : Set.InjOn P.part Z
  single : ∀ z ∈ Z, {g z} ∈ P.parts
  injOn : Set.InjOn g Z
  view : ∀ z ∈ Z, v z ≠ v (g z)

/-- The label of an observation after splitting: its old track, or the assigned singleton. -/
def splitLabel (P : Finpartition O) (Z : Finset α) (g : α → α) (x : α) : Finset α :=
  if x ∈ Z then {g x} else P.part x

/-- Move each `z ∈ Z` from its track to the singleton `{g z}`. -/
def resplit (P : Finpartition O) (Z : Finset α) (g : α → α) : Finpartition O :=
  groupBy O (splitLabel P Z g)

namespace SplitData

variable {v : α → Fin 3} {P : Finpartition O} {Z : Finset α} {g : α → α} {x z : α}
  {B : Finset α}

theorem mem (h : SplitData v P Z g) (hz : z ∈ Z) : z ∈ O := by
  rw [← P.part_nonempty, ← card_pos, h.card_part z hz]; omega

theorem part_mem (h : SplitData v P Z g) (hz : z ∈ Z) : P.part z ∈ P.parts :=
  P.part_mem.mpr (h.mem hz)

theorem mem_part (h : SplitData v P Z g) (hz : z ∈ Z) : z ∈ P.part z :=
  P.mem_part_self.mpr (h.mem hz)

theorem part_single (h : SplitData v P Z g) (hz : z ∈ Z) : P.part (g z) = {g z} :=
  P.part_eq_of_mem (h.single z hz) (mem_singleton_self _)

theorem single_mem (h : SplitData v P Z g) (hz : z ∈ Z) : g z ∈ O :=
  P.subset (h.single z hz) (mem_singleton_self _)

theorem single_notMem (h : SplitData v P Z g) (hz : z ∈ Z) : g z ∉ Z := fun hg => by
  have := h.card_part _ hg
  rw [h.part_single hz, card_singleton] at this
  omega

theorem ne_single (h : SplitData v P Z g) (hz : z ∈ Z) : z ≠ g z :=
  fun e => h.view z hz (congrArg v e)

/-- Each old track keeps an observation that is not moved. -/
theorem exists_unmoved (h : SplitData v P Z g) (hB : B ∈ P.parts) : ∃ x ∈ B, x ∉ Z := by
  by_contra! hc
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
  have h₃ := h.card_part x (hc x hx)
  rw [P.part_eq_of_mem hB hx] at h₃
  obtain ⟨y, hy, hne⟩ := exists_mem_ne (by omega : 1 < B.card) x
  refine hne (h.part_injOn (hc y hy) (hc x hx) ?_)
  rw [P.part_eq_of_mem hB hx, P.part_eq_of_mem hB hy]

theorem image_splitLabel (h : SplitData v P Z g) : O.image (splitLabel P Z g) = P.parts := by
  ext B
  constructor
  · intro hB
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hB
    by_cases hz : x ∈ Z
    · simpa [splitLabel, hz] using h.single x hz
    · simpa [splitLabel, hz] using hx
  · intro hB
    obtain ⟨x, hx, hz⟩ := h.exists_unmoved hB
    exact mem_image.mpr ⟨x, P.subset hB hx, by simp [splitLabel, hz, P.part_eq_of_mem hB hx]⟩

/-- Splitting preserves the number of tracks. -/
theorem card_parts (h : SplitData v P Z g) : (resplit P Z g).parts.card = P.parts.card := by
  rw [resplit, card_groupBy_parts, h.image_splitLabel]

/-- Splitting gives tracks with at most one observation per view. -/
theorem isTracking (h : SplitData v P Z g) (hP : IsTracking v P) :
    IsTracking v (resplit P Z g) := by
  have mixed : ∀ x ∈ Z, ∀ y ∈ O, y ∉ Z → splitLabel P Z g x = splitLabel P Z g y → v x ≠ v y := by
    intro x hx y hyO hy hl
    simp only [splitLabel, hx, hy, ite_true, ite_false] at hl
    have hmem : y ∈ ({g x} : Finset α) := hl ▸ P.mem_part_self.mpr hyO
    rw [mem_singleton.mp hmem]
    exact h.view x hx
  refine isTracking_groupBy fun x hxO y hyO hl hv => ?_
  by_cases hx : x ∈ Z <;> by_cases hy : y ∈ Z
  · simp only [splitLabel, hx, hy, ite_true] at hl
    exact h.injOn hx hy (singleton_injective hl)
  · exact (mixed x hx y hyO hy hl hv).elim
  · exact (mixed y hy x hxO hx hl.symm hv.symm).elim
  · simp only [splitLabel, hx, hy, ite_false] at hl
    refine hP _ (P.part_mem.mpr hxO) (mem_coe.mpr (P.mem_part_self.mpr hxO)) ?_ hv
    exact mem_coe.mpr (hl ▸ P.mem_part_self.mpr hyO)

theorem fiber_part (h : SplitData v P Z g) (hz : z ∈ Z) :
    O.filter (splitLabel P Z g · = P.part z) = (P.part z).erase z := by
  ext y
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨hyO, hy⟩
    by_cases hyZ : y ∈ Z
    · simp only [splitLabel, hyZ, ite_true] at hy
      have := h.card_part z hz
      rw [← hy, card_singleton] at this
      omega
    · simp only [splitLabel, hyZ, ite_false] at hy
      exact ⟨fun e => hyZ (e ▸ hz), hy ▸ P.mem_part_self.mpr hyO⟩
  · rintro ⟨hne, hy⟩
    have hp := P.part_eq_of_mem (h.part_mem hz) hy
    have hyZ : y ∉ Z := fun hyZ => hne (h.part_injOn hyZ hz hp)
    exact ⟨P.part_subset z hy, by simp [splitLabel, hyZ, hp]⟩

theorem fiber_single (h : SplitData v P Z g) (hz : z ∈ Z) :
    O.filter (splitLabel P Z g · = {g z}) = {z, g z} := by
  ext y
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hyO, hy⟩
    by_cases hyZ : y ∈ Z
    · simp only [splitLabel, hyZ, ite_true] at hy
      exact Or.inl (h.injOn hyZ hz (singleton_injective hy))
    · simp only [splitLabel, hyZ, ite_false] at hy
      exact Or.inr (mem_singleton.mp (hy ▸ P.mem_part_self.mpr hyO))
  · rintro (rfl | rfl)
    · exact ⟨h.mem hz, by simp [splitLabel, hz]⟩
    · exact ⟨h.single_mem hz, by simp [splitLabel, h.single_notMem hz, h.part_single hz]⟩

theorem fiber_other (hB : B ∈ P.parts) (h₃ : B ∉ Z.image P.part)
    (h₁ : B ∉ Z.image fun z => {g z}) : O.filter (splitLabel P Z g · = B) = B := by
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨hyO, hy⟩
    by_cases hyZ : y ∈ Z
    · simp only [splitLabel, hyZ, ite_true] at hy
      exact (h₁ (mem_image.mpr ⟨y, hyZ, hy⟩)).elim
    · simp only [splitLabel, hyZ, ite_false] at hy
      exact hy ▸ P.mem_part_self.mpr hyO
  · intro hy
    have hp := P.part_eq_of_mem hB hy
    have hyZ : y ∉ Z := fun hyZ => h₃ (mem_image.mpr ⟨y, hyZ, hp⟩)
    exact ⟨P.subset hB hy, by simp [splitLabel, hyZ, hp]⟩

/-- The tracks after splitting: the untouched ones, and the two pairs `T \ {z}` and `{z, g z}` for
each split triple `T = P.part z`. -/
theorem mem_parts (h : SplitData v P Z g) :
    B ∈ (resplit P Z g).parts ↔
      (B ∈ P.parts ∧ B ∉ Z.image P.part ∧ B ∉ Z.image fun z => {g z}) ∨
        ∃ z ∈ Z, B = (P.part z).erase z ∨ B = {z, g z} := by
  rw [resplit, groupBy_parts, h.image_splitLabel, mem_image]
  constructor
  · rintro ⟨C, hC, rfl⟩
    by_cases h₃ : C ∈ Z.image P.part
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp h₃
      exact Or.inr ⟨z, hz, Or.inl (h.fiber_part hz)⟩
    by_cases h₁ : C ∈ Z.image fun z => {g z}
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp h₁
      exact Or.inr ⟨z, hz, Or.inr (h.fiber_single hz)⟩
    · rw [fiber_other hC h₃ h₁]
      exact Or.inl ⟨hC, h₃, h₁⟩
  · rintro (⟨hB, h₃, h₁⟩ | ⟨z, hz, rfl | rfl⟩)
    · exact ⟨B, hB, fiber_other hB h₃ h₁⟩
    · exact ⟨_, h.part_mem hz, h.fiber_part hz⟩
    · exact ⟨_, h.single z hz, h.fiber_single hz⟩

theorem card_erase (h : SplitData v P Z g) (hz : z ∈ Z) : ((P.part z).erase z).card = 2 := by
  rw [card_erase_of_mem (h.mem_part hz), h.card_part z hz]

theorem card_pair (h : SplitData v P Z g) (hz : z ∈ Z) : ({z, g z} : Finset α).card = 2 :=
  Finset.card_pair (h.ne_single hz)

/-- The remaining triples are the old ones that were not split. -/
theorem triples (h : SplitData v P Z g) :
    tracks (resplit P Z g) 3 = tracks P 3 \ Z.image P.part := by
  ext B
  rw [mem_sdiff, mem_tracks, mem_tracks, h.mem_parts]
  constructor
  · rintro ⟨⟨hB, h₃, -⟩ | ⟨z, hz, rfl | rfl⟩, hc⟩
    · exact ⟨⟨hB, hc⟩, h₃⟩
    · have := h.card_erase hz; omega
    · have := h.card_pair hz; omega
  · rintro ⟨⟨hB, hc⟩, h₃⟩
    refine ⟨Or.inl ⟨hB, h₃, fun h₁ => ?_⟩, hc⟩
    obtain ⟨z, -, rfl⟩ := mem_image.mp h₁
    simp at hc

/-- The remaining singletons are the old ones that were not assigned. -/
theorem singles (h : SplitData v P Z g) :
    tracks (resplit P Z g) 1 = tracks P 1 \ Z.image fun z => {g z} := by
  ext B
  rw [mem_sdiff, mem_tracks, mem_tracks, h.mem_parts]
  constructor
  · rintro ⟨⟨hB, -, h₁⟩ | ⟨z, hz, rfl | rfl⟩, hc⟩
    · exact ⟨⟨hB, hc⟩, h₁⟩
    · have := h.card_erase hz; omega
    · have := h.card_pair hz; omega
  · rintro ⟨⟨hB, hc⟩, h₁⟩
    refine ⟨Or.inl ⟨hB, fun h₃ => ?_, h₁⟩, hc⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp h₃
    have := h.card_part z hz
    omega

/-- The pairs are the old ones and the two new ones from each split triple. -/
theorem mem_pairs (h : SplitData v P Z g) :
    B ∈ tracks (resplit P Z g) 2 ↔
      B ∈ tracks P 2 ∨ ∃ z ∈ Z, B = (P.part z).erase z ∨ B = {z, g z} := by
  rw [mem_tracks, mem_tracks, h.mem_parts]
  constructor
  · rintro ⟨⟨hB, -, -⟩ | hB, hc⟩
    · exact Or.inl ⟨hB, hc⟩
    · exact Or.inr hB
  · rintro (⟨hB, hc⟩ | ⟨z, hz, hB⟩)
    · refine ⟨Or.inl ⟨hB, fun h₃ => ?_, fun h₁ => ?_⟩, hc⟩
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp h₃
        have := h.card_part z hz
        omega
      · obtain ⟨z, -, rfl⟩ := mem_image.mp h₁
        simp at hc
    · refine ⟨Or.inr ⟨z, hz, hB⟩, ?_⟩
      rcases hB with rfl | rfl
      · exact h.card_erase hz
      · exact h.card_pair hz

end SplitData

namespace IsTracking

variable {v : α → Fin 3} {P : Finpartition O} {n : ℕ} {T₀ : Finset (Finset α)}

/-- If the surplus triples are no more than the singletons, each can be given its own singleton and
an observation to hand over. -/
theorem exists_splitData (hP : IsTracking v P)
    (hc : (tracks P 3 \ T₀).card ≤ (tracks P 1).card) :
    ∃ Z g, SplitData v P Z g ∧ Z.image P.part = tracks P 3 \ T₀ := by
  obtain ⟨e⟩ : Nonempty (↥(tracks P 3 \ T₀) ↪ ↥(tracks P 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  have hT (T : ↥(tracks P 3 \ T₀)) : T.1 ∈ P.parts ∧ T.1.card = 3 :=
    mem_tracks.mp (mem_sdiff.mp T.2).1
  have hx (T : ↥(tracks P 3 \ T₀)) : ∃ x, (e T).1 = {x} :=
    card_eq_one.mp (mem_tracks.mp (e T).2).2
  choose x hx using hx
  have hz (T : ↥(tracks P 3 \ T₀)) : ∃ z ∈ T.1, v z ≠ v (x T) := by
    obtain ⟨y, hy, y', hy', hne⟩ := one_lt_card.mp (by rw [(hT T).2]; omega : 1 < T.1.card)
    by_cases h : v y = v (x T)
    · exact ⟨y', hy', fun h' => hne (hP _ (hT T).1 hy hy' (h.trans h'.symm))⟩
    · exact ⟨y, hy, h⟩
  choose z hzT hzv using hz
  have hpart (T) : P.part (z T) = T.1 := P.part_eq_of_mem (hT T).1 (hzT T)
  have hzinj : Function.Injective z := fun S T h =>
    Subtype.ext (by rw [← hpart S, ← hpart T, h])
  have hg (T) : Function.extend z x id (z T) = x T := hzinj.extend_apply _ _ _
  refine ⟨univ.image z, Function.extend z x id, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨T, -, rfl⟩ := mem_image.mp hy
    rw [hpart, (hT T).2]
  · intro y hy y' hy' h
    obtain ⟨S, -, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    obtain ⟨T, -, rfl⟩ := mem_image.mp (mem_coe.mp hy')
    rw [hpart, hpart] at h
    rw [Subtype.ext h]
  · intro y hy
    obtain ⟨T, -, rfl⟩ := mem_image.mp hy
    rw [hg, ← hx]
    exact (mem_tracks.mp (e T).2).1
  · intro y hy y' hy' h
    obtain ⟨S, -, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    obtain ⟨T, -, rfl⟩ := mem_image.mp (mem_coe.mp hy')
    rw [hg, hg] at h
    have hST : (e S).1 = (e T).1 := by rw [hx S, hx T, h]
    rw [e.injective (Subtype.ext hST)]
  · intro y hy
    obtain ⟨T, -, rfl⟩ := mem_image.mp hy
    rw [hg]
    exact hzv T
  · ext B
    simp only [mem_image, mem_univ, true_and, exists_exists_eq_and, hpart]
    exact ⟨fun ⟨T, h⟩ => h ▸ T.2, fun h => ⟨⟨B, h⟩, rfl⟩⟩

/-- Any set `T₀` of at least `K` true triples can be kept as the exact set of triples of another
explanation by `n` tracks. The original pairs are kept, and the new tracks are described by
`SplitData.mem_parts`. -/
theorem exists_resplit (hP : IsTracking v P) (hn : P.parts.card = n) (hT₀ : T₀ ⊆ tracks P 3)
    (hK : excess O n ≤ T₀.card) :
    ∃ Z g, SplitData v P Z g ∧ Z.image P.part = tracks P 3 \ T₀ ∧
      IsTracking v (resplit P Z g) ∧ (resplit P Z g).parts.card = n ∧
      tracks (resplit P Z g) 3 = T₀ ∧ tracks P 2 ⊆ tracks (resplit P Z g) 2 ∧
      tracks (resplit P Z g) 1 ⊆ tracks P 1 := by
  rw [hP.excess_eq hn] at hK
  have hc := card_sdiff_add_card_eq_card hT₀
  obtain ⟨Z, g, h, hZ⟩ := hP.exists_splitData (T₀ := T₀) (by omega)
  refine ⟨Z, g, h, hZ, h.isTracking hP, h.card_parts.trans hn, ?_, ?_, ?_⟩
  · rw [h.triples, hZ, Finset.sdiff_sdiff_eq_self hT₀]
  · exact fun B hB => h.mem_pairs.mpr (Or.inl hB)
  · rw [h.singles]
    exact sdiff_subset

/-- With `h = max 0 K`, some `h` true triples can be kept while all others are split. If `K ≤ 9`,
at most nine triples remain. For `K ≥ 0` no singleton remains, and for `K < 0` exactly `-K` do. -/
theorem exists_resplit_toNat (hP : IsTracking v P) (hn : P.parts.card = n) :
    ∃ Z g, SplitData v P Z g ∧ IsTracking v (resplit P Z g) ∧
      (resplit P Z g).parts.card = n ∧ tracks (resplit P Z g) 3 ⊆ tracks P 3 ∧
      (tracks (resplit P Z g) 3).card = (excess O n).toNat ∧
      tracks P 2 ⊆ tracks (resplit P Z g) 2 ∧ tracks (resplit P Z g) 1 ⊆ tracks P 1 ∧
      (tracks (resplit P Z g) 1).card = (-excess O n).toNat ∧
      (excess O n ≤ 9 → (tracks (resplit P Z g) 3).card ≤ 9) := by
  obtain ⟨T₀, hT₀, hcard⟩ := exists_subset_card_eq
    (show (excess O n).toNat ≤ (tracks P 3).card by have := hP.excess_le hn; omega)
  obtain ⟨Z, g, h, -, hQ, hQn, h₃, h₂, h₁⟩ := hP.exists_resplit hn hT₀ (by omega)
  have hs := hQ.card_singles_eq hQn
  rw [h₃] at hs
  exact ⟨Z, g, h, hQ, hQn, h₃ ▸ hT₀, by rw [h₃, hcard], h₂, h₁, by omega,
    fun hK => by rw [h₃]; omega⟩

end IsTracking

/-- If every line is observed only once, then `K = -n`, so no triple is to be kept. -/
theorem excess_eq_neg_of_card_eq_one {P : Finpartition O} {n : ℕ} (hn : P.parts.card = n)
    (h : ∀ B ∈ P.parts, B.card = 1) : excess O n = -n := by
  have := P.sum_card_parts
  rw [sum_congr rfl h, ← card_eq_sum_ones, hn] at this
  simp only [excess]
  omega

end Unlabeled
