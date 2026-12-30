module

public import Unlabeled.Occurrences
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The outer search of §9.5

An alignment maps labels to occurrence indices, even when two received values coincide.
The search space depends only on the sizes. The proof uses the actual exemption set
only to locate a successful choice of views and alignments in this space.
-/

@[expose] public noncomputable section
namespace Unlabeled.DecoderTrials
open Finset
open scoped Classical

variable {m n b t : ℕ} {V : Type*}

/-- All choices of exactly t views, including paddings of smaller attacks. -/
def exclusions (m t : ℕ) : Finset (Finset (Fin m)) := univ.powersetCard t

theorem mem_exclusions {E : Finset (Fin m)} : E ∈ exclusions m t ↔ E.card = t := by
  simp [exclusions]

theorem padding (B : Finset (Fin m)) (hB : B.card ≤ t) (ht : t ≤ m) :
    ∃ E ∈ exclusions m t, B ⊆ E := by
  obtain ⟨E,h,_,he⟩ := exists_subsuperset_card_eq (subset_univ B) hB (by simpa using ht)
  exact ⟨E,mem_exclusions.mpr he,h⟩

abbrev Triple (m : ℕ) := Fin 3 ↪ Fin m
abbrev Alignment (n : ℕ) := Fin 3 → LinePerm n
abbrev Trial (m n : ℕ) := Finset (Fin m) × Triple m × Alignment n

/-- Ordered distinct views and all three independent bijections. -/
def trials (m n t : ℕ) : Finset (Trial m n) :=
  univ.filter fun w => w.1 ∈ exclusions m t ∧ ∀ j, w.2.1 j ∉ w.1

theorem mem_trials (E : Finset (Fin m)) (v : Triple m) (p : Alignment n) :
    (E,v,p) ∈ trials m n t ↔ E.card = t ∧ ∀ j, v j ∉ E := by
  simp [trials,mem_exclusions]

theorem finite_trials (m n t : ℕ) :
    {w : Trial m n | w.1.card = t ∧ ∀ j, w.2.1 j ∉ w.1}.Finite :=
  (trials m n t).finite_toSet.subset fun ⟨E,v,p⟩ h => (mem_trials E v p).mpr h

def aligned (R : Fin m → Fin n → V) (w : Trial m n) (j : Fin 3) (i : Fin n) : V :=
  R (w.2.1 j) (w.2.2 j i)

/-- The exemption is applied before counting errors against each label. -/
def charges (B : Finset (Fin m)) (err : Fin m → Finset (Fin n)) (i : Fin n) :=
  univ.filter fun j => j ∉ B ∧ i ∈ err j

def affected (B : Finset (Fin m)) (err : Fin m → Finset (Fin n)) :=
  univ.biUnion (charges B err)

def intact (B E : Finset (Fin m)) (err : Fin m → Finset (Fin n)) :=
  univ \ ((B ∪ E) ∪ affected B err)

theorem affected_le {B : Finset (Fin m)} {err : Fin m → Finset (Fin n)}
    (budget : ∀ i, (charges B err i).card ≤ b) : (affected B err).card ≤ n*b := by
  unfold affected
  simpa using card_biUnion_le_card_mul univ (charges B err) b (fun i _ => budget i)

theorem mem_intact {B E : Finset (Fin m)} {err : Fin m → Finset (Fin n)} {j : Fin m} :
    j ∈ intact B E err ↔ j ∉ B ∧ j ∉ E ∧ err j = ∅ := by
  simp only [intact,mem_sdiff,mem_univ,true_and,mem_union,affected,mem_biUnion,
    charges,mem_filter]
  constructor
  · intro h
    have hb : j ∉ B := fun e => h (.inl (.inl e))
    exact ⟨hb,fun e => h (.inl (.inr e)),eq_empty_of_forall_notMem fun i hi =>
      h (.inr ⟨i,hb,hi⟩)⟩
  · rintro ⟨hb,he,h⟩
    simp [hb,he,h]

theorem intact_lower {B E : Finset (Fin m)} {err : Fin m → Finset (Fin n)}
    (budget : ∀ i, (charges B err i).card ≤ b) :
    m - B.card - E.card - n*b ≤ (intact B E err).card := by
  rw [intact,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have := affected_le budget
  have := card_union_le B E
  have := card_union_le (B ∪ E) (affected B err)
  omega

theorem threshold {B E : Finset (Fin m)} {err : Fin m → Finset (Fin n)}
    (hm : (n+1)*b + 2 + 2*t ≤ m) (hB : B.card ≤ t)
    (budget : ∀ i, (charges B err i).card ≤ b) :
    b + 2 + t ≤ (intact B E err).card + E.card := by
  have h := intact_lower (E := E) budget
  rw [Nat.add_mul,one_mul] at hm
  omega

theorem clean_triple {B E : Finset (Fin m)} {err : Fin m → Finset (Fin n)}
    (hm : (n+1)*b + 2 + 2*t ≤ m) (hb : 1 ≤ b) (hB : B.card ≤ t)
    (budget : ∀ i, (charges B err i).card ≤ b) (hE : E.card ≤ t) :
    ∃ v : Triple m, ∀ j, v j ∉ B ∧ v j ∉ E ∧ err (v j) = ∅ := by
  have hc : 3 ≤ (intact B E err).card := by
    have := threshold (E := E) hm hB budget
    omega
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin 3) (β := ↥(intact B E err)) (by simpa using hc)
  exact ⟨v.trans (Function.Embedding.subtype _),fun j => mem_intact.mp (v j).property⟩

variable {R C : Fin m → Fin n → V} {p : Fin m → LinePerm n}

/-- The actual occurrence assignment works on a triple for every exclusion. -/
theorem true_alignment {B E : Finset (Fin m)}
    (hm : (n+1)*b + 2 + 2*t ≤ m) (hb : 1 ≤ b) (hB : B.card ≤ t)
    (budget : ∀ i, (charges B (Occurrences.errors R C p) i).card ≤ b)
    (hE : E ∈ exclusions m t) :
    ∃ v : Triple m, (E,v,p ∘ v) ∈ trials m n t ∧
      (∀ j, v j ∉ B) ∧ ∀ j i, aligned R (E,v,p ∘ v) j i = C (v j) i := by
  have he := mem_exclusions.mp hE
  obtain ⟨v,hv⟩ := clean_triple hm hb hB budget he.le
  refine ⟨v,(mem_trials _ _ _).mpr ⟨he,fun j => (hv j).2.1⟩,fun j => (hv j).1,?_⟩
  intro j i
  by_contra hn
  have hi : i ∈ Occurrences.errors R C p (v j) := mem_filter.mpr ⟨mem_univ _,hn⟩
  rw [(hv j).2.2] at hi
  exact notMem_empty _ hi

/-- Padding keeps the true explanation feasible on every retained view. -/
theorem true_trial {B : Finset (Fin m)}
    (hm : (n+1)*b + 2 + 2*t ≤ m) (hb : 1 ≤ b) (hB : B.card ≤ t)
    (budget : ∀ i, (charges B (Occurrences.errors R C p) i).card ≤ b) :
    ∃ E, B ⊆ E ∧ ∃ v : Triple m, (E,v,p ∘ v) ∈ trials m n t ∧
      (∀ j i, aligned R (E,v,p ∘ v) j i = C (v j) i) ∧
      ∀ i, (charges E (Occurrences.errors R C p) i).card ≤ b := by
  obtain ⟨E,hE,sub⟩ := padding B hB (by omega)
  obtain ⟨v,mem,_,eq⟩ := true_alignment hm hb hB budget hE
  refine ⟨E,sub,v,mem,eq,fun i => le_trans (card_le_card ?_) (budget i)⟩
  intro j hj
  have h := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,fun h' => h.1 (sub h'),h.2⟩

def firstNine (hn : 9 ≤ n) : Fin 9 ↪ Fin n := Fin.castLEEmb hn

theorem nine_tracks (hn : 9 ≤ n) {w : Trial m n}
    (h : ∀ j i, aligned R w j i = C (w.2.1 j) i) :
    ∀ j i, aligned R w j (firstNine hn i) = C (w.2.1 j) (firstNine hn i) :=
  fun j i => h j (firstNine hn i)

/-- At least b + 2 intact views survive every trial exclusion. -/
theorem remaining_lower {B E : Finset (Fin m)} {err : Fin m → Finset (Fin n)}
    (hm : (n+1)*b + 2 + 2*t ≤ m) (hB : B.card ≤ t)
    (budget : ∀ i, (charges B err i).card ≤ b) (hE : E.card ≤ t) :
    b + 2 ≤ (intact B E err).card := by
  have := threshold (E := E) hm hB budget
  omega

/-- The nine-track input, the full alignment and both retained budgets use the
same trial. No clean assignment is required at the exempt views. -/
theorem capped_trial {B : Finset (Fin m)} {c : ℕ}
    (hn : 9 ≤ n) (hm : (n+1)*b + 2 + 2*t ≤ m) (hb : 1 ≤ b) (hB : B.card ≤ t)
    (budget : ∀ i, (charges B (Occurrences.errors R C p) i).card ≤ b)
    (cap : ∀ j ∉ B, (Occurrences.errors R C p j).card ≤ c) :
    ∃ w ∈ trials m n t, B ⊆ w.1 ∧ w.2.2 = p ∘ w.2.1 ∧
      (∀ j i, aligned R w j (firstNine hn i) = C (w.2.1 j) (firstNine hn i)) ∧
      (∀ j i, aligned R w j i = C (w.2.1 j) i) ∧
      (∀ i, (charges w.1 (Occurrences.errors R C p) i).card ≤ b) ∧
      ∀ j ∉ w.1, (Occurrences.errors R C p j).card ≤ c := by
  obtain ⟨E,sub,v,mem,eq,cost⟩ := true_trial hm hb hB budget
  exact ⟨(E,v,p ∘ v),mem,sub,rfl,nine_tracks hn eq,eq,cost,
    fun j hj => cap j (fun h => hj (sub h))⟩

end Unlabeled.DecoderTrials
