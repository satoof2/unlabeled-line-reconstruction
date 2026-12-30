module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Maximum consensus with whole-image errors

The finite counting argument behind the score inequalities `eq:score` in the proof of the
whole-image error theorem `th:errors`. Worlds and images are arbitrary types, `E W x` says that the
world `W` explains the single image `x`, and views are indexed by a finite type `ι`, for example
`Fin m`. An image that no world explains, such as an ill-formed one, gives no vote.

No geometry enters. That a clean sequence identifies its world on every `q` views is the hypothesis
`Identifies`, to be supplied by the completeness theorem.
-/

@[expose] public section

namespace Unlabeled

variable {World Image ι : Type*}

/-- Any world that explains some `q` views of `S` is the world `A`. That `A` itself explains `S` is
not part of the definition. -/
def Identifies (E : World → Image → Prop) (S : ι → Image) (q : ℕ) (A : World) : Prop :=
  ∀ I : Finset ι, I.card = q → ∀ W, (∀ j ∈ I, E W (S j)) → W = A

variable [Fintype ι]

open scoped Classical in
/-- The views of the sequence `S` that the world `W` explains. -/
noncomputable def support (E : World → Image → Prop) (S : ι → Image) (W : World) : Finset ι :=
  Finset.univ.filter fun j => E W (S j)

/-- The number of views of the sequence `S` that the world `W` explains. -/
noncomputable def score (E : World → Image → Prop) (S : ι → Image) (W : World) : ℕ :=
  (support E S W).card

open scoped Classical in
/-- The views at which the clean sequence `S` and the received sequence `R` differ. -/
noncomputable def changed (S R : ι → Image) : Finset ι :=
  Finset.univ.filter fun j => S j ≠ R j

/-- The world `W` has the largest score on `R`. -/
def IsConsensus (E : World → Image → Prop) (R : ι → Image) (W : World) : Prop :=
  ∀ V, score E R V ≤ score E R W

variable {E : World → Image → Prop} {S R : ι → Image} {A W : World} {q t : ℕ}

@[simp]
theorem mem_support {j : ι} : j ∈ support E S W ↔ E W (S j) := by
  simp [support]

@[simp]
theorem mem_changed {j : ι} : j ∈ changed S R ↔ S j ≠ R j := by
  simp [changed]

theorem changed_comm (S R : ι → Image) : changed S R = changed R S := by
  ext j
  simp [ne_comm]

theorem score_le_card (E : World → Image → Prop) (S : ι → Image) (W : World) :
    score E S W ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- A world that explains every view has the full score. -/
theorem score_eq_card (hW : ∀ j, E W (S j)) : score E S W = Fintype.card ι := by
  have h : support E S W = Finset.univ := by
    ext j
    simp [hW j]
  rw [score, h, Finset.card_univ]

/-- Replacing `e` images changes a score by at most `e`. -/
theorem score_le_score_add_changed (E : World → Image → Prop) (S R : ι → Image) (W : World) :
    score E R W ≤ score E S W + (changed S R).card := by
  classical
  refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
  rw [Finset.mem_union, mem_support, mem_changed]
  by_cases h : S j = R j
  · exact Or.inl (h ▸ mem_support.mp hj)
  · exact Or.inr h

/-- On the clean sequence every other world explains fewer than `q` views. -/
theorem Identifies.score_lt (h : Identifies E S q A) (hW : W ≠ A) : score E S W < q := by
  by_contra hq
  obtain ⟨I, hI, hcard⟩ := Finset.exists_subset_card_eq (not_lt.mp hq)
  exact hW (h I hcard W fun j hj => mem_support.mp (hI hj))

/-- First part of `eq:score`: `s(A) ≥ m - e`, without subtraction. -/
theorem card_le_score_add_changed (hA : ∀ j, E A (S j)) (R : ι → Image) :
    Fintype.card ι ≤ score E R A + (changed S R).card := by
  have h := score_le_score_add_changed E R S A
  rwa [score_eq_card hA, changed_comm] at h

/-- Second part of `eq:score`: `s(W) ≤ (q - 1) + e` for `W ≠ A`. -/
theorem Identifies.score_le (h : Identifies E S q A) (hW : W ≠ A) (R : ι → Image) :
    score E R W ≤ (q - 1) + (changed S R).card := by
  have h₁ := score_le_score_add_changed E S R W
  have h₂ := h.score_lt hW
  omega

/-- Third part of `eq:score`, without subtraction of scores. -/
theorem Identifies.score_add_card_le (h : Identifies E S q A) (hA : ∀ j, E A (S j)) (hW : W ≠ A)
    (R : ι → Image) :
    score E R W + Fintype.card ι ≤ score E R A + (q - 1) + 2 * (changed S R).card := by
  have h₁ := h.score_le hW R
  have h₂ := card_le_score_add_changed hA R
  omega

/-- Third part of `eq:score` as printed, over the integers with `k = q - 1`. -/
theorem Identifies.le_score_sub_score (h : Identifies E S q A) (hA : ∀ j, E A (S j)) (hW : W ≠ A)
    (R : ι → Image) :
    (Fintype.card ι : ℤ) - ((q : ℤ) - 1) - 2 * (changed S R).card ≤
      (score E R A : ℤ) - score E R W := by
  have h₁ := score_le_score_add_changed E S R W
  have h₂ := h.score_lt hW
  have h₃ := card_le_score_add_changed hA R
  omega

/-- A sequence explained by another world differs from `S` in at least `m - q + 1` views. -/
theorem Identifies.card_lt_add_changed (h : Identifies E S q A) (hW : W ≠ A)
    (hR : ∀ j, E W (R j)) : Fintype.card ι < q + (changed S R).card := by
  have h₁ := score_le_score_add_changed E S R W
  have h₂ := h.score_lt hW
  rw [score_eq_card hR] at h₁
  omega

/-- With at most `t` replacements and `m ≥ q + 2t` views, the true world has a strictly larger
score than any other. -/
theorem Identifies.score_lt_score (h : Identifies E S q A) (hA : ∀ j, E A (S j))
    (hm : q + 2 * t ≤ Fintype.card ι) (ht : (changed S R).card ≤ t) (hW : W ≠ A) :
    score E R W < score E R A := by
  have h₁ := score_le_score_add_changed E S R W
  have h₂ := h.score_lt hW
  have h₃ := card_le_score_add_changed hA R
  omega

/-- Under the same bounds, the worlds of maximum score are exactly the true world. -/
theorem Identifies.isConsensus_iff (h : Identifies E S q A) (hA : ∀ j, E A (S j))
    (hm : q + 2 * t ≤ Fintype.card ι) (ht : (changed S R).card ≤ t) :
    IsConsensus E R W ↔ W = A := by
  constructor
  · intro hW
    by_contra hne
    exact (h.score_lt_score hA hm ht hne).not_ge (hW A)
  · rintro rfl V
    by_cases hV : V = W
    · rw [hV]
    · exact (h.score_lt_score hA hm ht hV).le

/-- Every received sequence, however corrupted, has a world of maximum score. -/
theorem exists_isConsensus [Nonempty World] (E : World → Image → Prop) (R : ι → Image) :
    ∃ W, IsConsensus E R W := by
  have hb : BddAbove (Set.range (score E R)) :=
    ⟨Fintype.card ι, by rintro _ ⟨W, rfl⟩; exact score_le_card E R W⟩
  obtain ⟨W, hW⟩ := Nat.sSup_mem (Set.range_nonempty (score E R)) hb
  exact ⟨W, fun V => (le_csSup hb ⟨V, rfl⟩).trans_eq hW.symm⟩

/-- A decision rule defined on all received sequences: some world of maximum score. -/
noncomputable def consensus [Nonempty World] (E : World → Image → Prop) (R : ι → Image) : World :=
  (exists_isConsensus E R).choose

theorem consensus_isConsensus [Nonempty World] (E : World → Image → Prop) (R : ι → Image) :
    IsConsensus E R (consensus E R) :=
  (exists_isConsensus E R).choose_spec

/-- Maximum consensus corrects any `t` whole-image replacements when `m ≥ q + 2t`. -/
theorem Identifies.consensus_eq [Nonempty World] (h : Identifies E S q A) (hA : ∀ j, E A (S j))
    (hm : q + 2 * t ≤ Fintype.card ι) (ht : (changed S R).card ≤ t) : consensus E R = A :=
  (h.isConsensus_iff hA hm ht).mp (consensus_isConsensus E R)

end Unlabeled
