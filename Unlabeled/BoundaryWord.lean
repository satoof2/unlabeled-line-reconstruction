module

public import Unlabeled.Occurrences
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod


@[expose] public noncomputable section
namespace Unlabeled.BoundaryWord
open Occurrences Finset
open scoped Classical

variable {n b : ℕ} {V : Type*}

/-- The outer none is the common view. Inner none charges B at i,
and some k charges A at k and also B at k when k ≠ i. -/
abbrev View (n b : ℕ) := Option (Option (Fin n) × Fin b)

theorem size : Fintype.card (View n b) = (n + 1) * b + 1 := by
  simp [View]

variable (i : Fin n) (A B : View n b → Fin n → V)

def word : View n b → Fin n → V
  | some (some k, t) => fun l =>
    if l = k then B (some (some k, t)) i else A (some (some k, t)) l
  | j => A j

def perm : View n b → LinePerm n
  | some (some k, _) => Equiv.swap i k
  | _ => Equiv.refl _

def make (R C : View n b → Fin n → V) (p : View n b → LinePerm n)
    (clean : ∀ j, Function.Injective (C j)) (tag : Fin n → Option (Fin n))
    (inj : Function.Injective tag)
    (h : ∀ j l, R j (p j l) ≠ C j l → ∃ t, j = some (tag l, t)) :
    Explanation R C b where
  clean := clean
  assign := p
  view j := by
    apply Finset.card_le_one.mpr
    intro l hl k hk
    obtain ⟨t, ht⟩ := h j l (mem_filter.mp hl).2
    obtain ⟨s, hs⟩ := h j k (mem_filter.mp hk).2
    exact inj (congrArg Prod.fst (Option.some.inj (ht.symm.trans hs)))
  budget l := by
    let f : Fin b → View n b := fun t => some (tag l, t)
    refine le_trans (card_le_card (t := univ.image f) ?_) (card_image_le.trans ?_)
    · intro j hj
      obtain ⟨t, ht⟩ := h j l (mem_filter.mp (mem_filter.mp hj).2).2
      exact mem_image.mpr ⟨t, mem_univ _, ht.symm⟩
    · simp

def left (ha : ∀ j, Function.Injective (A j)) :
    Explanation (word i A B) A b := by
  refine make _ _ (fun _ => Equiv.refl _) ha some (fun _ _ h => Option.some.inj h) ?_
  rintro (_ | ⟨_ | k, t⟩) l h
  · exact (h rfl).elim
  · exact (h rfl).elim
  · by_cases e : l = k
    · exact ⟨t, by rw [e]⟩
    · exact (h (by simp [word, e])).elim

def right (hb : ∀ j, Function.Injective (B j))
    (fixed : ∀ j l, l ≠ i → A j l = B j l) (common : A none i = B none i) :
    Explanation (word i A B) B b := by
  let tag := Equiv.swap (some i) (none : Option (Fin n))
  refine make _ _ (perm i) hb (fun l => tag (some l))
    (tag.injective.comp (fun _ _ h => Option.some.inj h)) ?_
  rintro (_ | ⟨_ | k, t⟩) l h
  · by_cases e : l = i
    · subst l
      exact (h common).elim
    · exact (h (fixed _ _ e)).elim
  · by_cases e : l = i
    · subst l
      exact ⟨t, by simp [tag]⟩
    · exact (h (fixed _ _ e)).elim
  · by_cases e : l = i
    · subst l
      exact (h (by simp [perm, word])).elim
    · by_cases d : l = k
      · subst l
        exact ⟨t, by simp [tag, Equiv.swap_apply_def, e]⟩
      · apply False.elim
        apply h
        simpa [perm, word, Equiv.swap_apply_def, e, d] using fixed (some (some k, t)) l e

private theorem full {R C : View n b → Fin n → V} (E : Explanation R C b)
    (l : Fin n) (k : Option (Fin n))
    (h : ∀ t : Fin b, let j : View n b := some (k, t); R j (E.assign j l) ≠ C j l) :
    (univ.filter fun j => l ∈ errors R C E.assign j).card = b := by
  apply le_antisymm (E.budget l)
  have hc : b = (univ : Finset (Fin b)).card := by simp
  refine hc.trans_le (card_le_card_of_injOn (fun t => some (k, t)) ?_ ?_)
  · intro t _
    exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h t⟩⟩
  · intro t _ u _ e
    exact congrArg Prod.snd (Option.some.inj e)

theorem left_exact (hb : ∀ j, Function.Injective (B j)) (ha : ∀ j, Function.Injective (A j))
    (fixed : ∀ j l, l ≠ i → A j l = B j l)
    (diff : ∀ j, j ≠ none → A j i ≠ B j i) (l : Fin n) :
    (univ.filter fun j => l ∈ errors (word i A B) A (left i A B ha).assign j).card = b := by
  apply full (left i A B ha) l (some l)
  intro t
  let j : View n b := some (some l, t)
  change word i A B j l ≠ A j l
  have e : word i A B j l = B j i := by simp [j, word]
  rw [e]
  by_cases d : l = i
  · rw [d]
    exact Ne.symm (diff j (by simp [j]))
  · intro he
    exact d (hb j ((fixed j l d).symm.trans he.symm))

theorem right_exact (ha : ∀ j, Function.Injective (A j)) (hb : ∀ j, Function.Injective (B j))
    (fixed : ∀ j l, l ≠ i → A j l = B j l) (common : A none i = B none i)
    (diff : ∀ j, j ≠ none → A j i ≠ B j i) (l : Fin n) :
    (univ.filter fun j => l ∈ errors (word i A B) B
      (right i A B hb fixed common).assign j).card = b := by
  by_cases d : l = i
  · subst l
    apply full (right i A B hb fixed common) i none
    intro t
    exact diff (some (none, t)) (by simp)
  · apply full (right i A B hb fixed common) l (some l)
    intro t
    let j : View n b := some (some l, t)
    change word i A B j (perm i j l) ≠ B j l
    have e : word i A B j (perm i j l) = A j i := by
      simp [j, word, perm, Ne.symm d]
    rw [e, ← fixed j l d]
    exact fun he => d (ha j he.symm)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def shorten {R C : ι → Fin n → V} (E : Explanation R C b) (f : κ ↪ ι) :
    Explanation (R ∘ f) (C ∘ f) b where
  clean j := E.clean (f j)
  assign := E.assign ∘ f
  view j := E.view (f j)
  budget l := by
    refine le_trans (card_le_card_of_injOn f ?_ f.injective.injOn) (E.budget l)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩

end Unlabeled.BoundaryWord
