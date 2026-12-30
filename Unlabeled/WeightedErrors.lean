module

public import Unlabeled.Occurrences
import Mathlib.Tactic.Ring

@[expose] public section
namespace Unlabeled.Occurrences
open Finset
open scoped Classical
noncomputable section

variable {ι V : Type*} [Fintype ι] {n b : ℕ} {R C D : ι → Fin n → V}
  (A : Explanation R C b) (B : Explanation R D b) (i : Fin n)

def faults (j : ι) := errors R C A.assign j
def uses (k : Fin n) := (univ.filter fun j => k ∈ faults A j).card
def cost (j : ι) := (faults A j).card + if i ∈ faults A j then 1 else 0
def weight₂ := ∑ j, (cost A i j + cost B i j)
def coincidences (C D : ι → Fin n → V) (k : Fin n) :=
  (univ.filter fun j => C j k = D j k).card

theorem cost_sum : ∑ j, cost A i j = (∑ k, uses A k) + uses A i := by
  simp only [cost, sum_add_distrib, uses, card_filter]
  congr 1
  rw [sum_comm]
  simp

theorem side_bound : ∑ j, cost A i j ≤ (n+1)*b := by
  rw [cost_sum, Nat.add_mul, one_mul]
  apply Nat.add_le_add _ (A.budget i)
  exact (sum_le_sum (s := univ) fun k _ => show uses A k ≤ b from A.budget k).trans
    (by simp)

theorem exhausted (h : ∑ j, cost A i j = (n+1)*b) : ∀ k, uses A k = b := by
  rw [cost_sum, Nat.add_mul, one_mul] at h
  have le (k : Fin n) (_ : k ∈ univ) : uses A k ≤ b := A.budget k
  have hl := sum_le_sum le
  have hi := le i (mem_univ _)
  have eq : ∑ k, uses A k = ∑ _ : Fin n, b := by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hl ⊢
    omega
  exact fun k => (sum_eq_sum_iff_of_le le).mp eq k (mem_univ _)

variable {i} {j : ι}

theorem unchanged {k : Fin n} (hk : k ∉ faults A j) :
    R j (A.assign j k) = C j k := by simpa [faults, errors] using hk

theorem single_fault {k : Fin n} (hk : k ∈ faults A j) : faults A j = {k} := by
  ext l
  rw [mem_singleton]
  exact (show l ∈ faults A j ↔ l = k from
    ⟨fun hl => card_le_one.mp (A.view j) l hl k hk, by rintro rfl; exact hk⟩)

theorem outside (B : Explanation R D b)
    (fix : ∀ j k, k ≠ i → C j k = D j k) (ne : C j i ≠ D j i) :
    D j i ∉ Set.range (C j) := by
  rintro ⟨k, hk⟩
  by_cases e : k = i
  · exact ne (e ▸ hk)
  exact e (B.clean j ((fix j k e).symm.trans hk))

theorem forced (fix : ∀ j k, k ≠ i → C j k = D j k) (ne : C j i ≠ D j i)
    (free : i ∉ faults B j) :
    ∃ k, faults A j = {k} ∧ R j (A.assign j k) = D j i := by
  obtain ⟨k, hk⟩ := (A.assign j).surjective (B.assign j i)
  have val : R j (A.assign j k) = D j i := by rw [hk]; exact unchanged B free
  refine ⟨k, single_fault A ?_, val⟩
  by_contra h
  exact outside B fix ne ⟨k, (unchanged A h).symm.trans val⟩

theorem cost_two (h : i ∈ faults A j) : cost A i j = 2 := by
  simp [cost, single_fault A h]

theorem cost_zero (h : cost A i j = 0) : faults A j = ∅ := by
  unfold cost at h
  exact card_eq_zero.mp (by omega)

theorem view_lower (fix : ∀ j k, k ≠ i → C j k = D j k) (j : ι) :
    (if C j i = D j i then 0 else 2) ≤ cost A i j + cost B i j := by
  split
  · exact Nat.zero_le _
  next ne =>
    by_cases ha : i ∈ faults A j
    · rw [cost_two A ha]; omega
    by_cases hb : i ∈ faults B j
    · rw [cost_two B hb]; omega
    obtain ⟨k, hk, _⟩ := forced A B fix ne hb
    obtain ⟨l, hl, _⟩ := forced B A (fun j k h => (fix j k h).symm) (Ne.symm ne) ha
    simp only [cost, hk, hl, card_singleton]
    omega

theorem lower_sum (C D : ι → Fin n → V) (i : Fin n) :
    (∑ j, if C j i = D j i then 0 else 2 : ℕ) + 2 * coincidences C D i =
      2 * Fintype.card ι := by
  rw [coincidences, card_filter, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ _ : ι, 2 := sum_congr rfl fun j _ => by split <;> simp_all
    _ = _ := by simp [Nat.mul_comm]

theorem weighted_bounds (fix : ∀ j k, k ≠ i → C j k = D j k)
    (few : coincidences C D i ≤ 1) :
    2 * (Fintype.card ι - 1) ≤ weight₂ A B i ∧ weight₂ A B i ≤ 2*((n+1)*b) := by
  have h := sum_le_sum (s := univ) fun j _ => view_lower A B fix j
  have e := lower_sum C D i
  unfold weight₂
  rw [sum_add_distrib] at h ⊢
  have := side_bound A i
  have := side_bound B i
  omega

theorem missing {k : Fin n} (hk : faults A j = {k})
    (new : R j (A.assign j k) ∉ Set.range (C j)) :
    C j k ∉ Set.range (R j) := by
  rintro ⟨o, ho⟩
  obtain ⟨l, rfl⟩ := (A.assign j).surjective o
  by_cases e : l = k
  · subst l; exact new ⟨k, ho.symm⟩
  exact e (A.clean j ((unchanged A (j := j) (k := l) (by simp [hk, e])).symm.trans ho))

theorem table (fix : ∀ j k, k ≠ i → C j k = D j k)
    (eq : (if C j i = D j i then 0 else 2) = cost A i j + cost B i j) :
    (C j i = D j i ∧ faults A j = ∅ ∧ faults B j = ∅) ∨
    (C j i ≠ D j i ∧ ((faults A j = {i} ∧ faults B j = ∅) ∨
      (faults A j = ∅ ∧ faults B j = {i}) ∨
      ∃ k, k ≠ i ∧ faults A j = {k} ∧ faults B j = {k})) := by
  split at eq
  next e => exact Or.inl ⟨e, cost_zero A (i := i) (by omega), cost_zero B (i := i) (by omega)⟩
  next ne =>
    refine Or.inr ⟨ne, ?_⟩
    by_cases ha : i ∈ faults A j
    · rw [cost_two A ha] at eq
      exact Or.inl ⟨single_fault A ha, cost_zero B (i := i) (by omega)⟩
    by_cases hb : i ∈ faults B j
    · rw [cost_two B hb] at eq
      exact Or.inr (Or.inl ⟨cost_zero A (i := i) (by omega), single_fault B hb⟩)
    obtain ⟨k, hk, val⟩ := forced A B fix ne hb
    have ki : k ≠ i := by rintro rfl; simp [hk] at ha
    refine Or.inr (Or.inr ⟨k, ki, hk, single_fault B ?_⟩)
    by_contra h
    exact missing A hk (by rw [val]; exact outside B fix ne)
      ⟨_, (unchanged B h).trans (fix j k ki).symm⟩

theorem replacement (fix : ∀ j k, k ≠ i → C j k = D j k)
    (eq : (if C j i = D j i then 0 else 2) = cost A i j + cost B i j)
    (h : (faults A j).Nonempty) :
    D j i ∉ Set.range (C j) ∧ ∀ k ∈ faults A j, R j (A.assign j k) = D j i := by
  have hn := h.ne_empty
  have key : C j i ≠ D j i ∧ i ∉ faults B j := by
    rcases table A B fix eq with ⟨_, e, _⟩ | ⟨ne, t⟩
    · contradiction
    refine ⟨ne, ?_⟩
    rcases t with ⟨_, e⟩ | ⟨e, _⟩ | ⟨k, ki, _, e⟩
    · simp [e]
    · contradiction
    · simp [e, Ne.symm ki]
  obtain ⟨k, hk, val⟩ := forced A B fix key.1 key.2
  exact ⟨outside B fix key.1, by simpa [hk] using val⟩

theorem received_injective (fix : ∀ j k, k ≠ i → C j k = D j k)
    (eq : (if C j i = D j i then 0 else 2) = cost A i j + cost B i j) :
    Function.Injective (R j) := by
  intro u v
  obtain ⟨k, rfl⟩ := (A.assign j).surjective u
  obtain ⟨l, rfl⟩ := (A.assign j).surjective v
  intro e
  apply congrArg (A.assign j)
  by_cases hk : k ∈ faults A j
  · obtain ⟨out, val⟩ := replacement A B fix eq ⟨k, hk⟩
    by_cases hl : l ∈ faults A j
    · exact card_le_one.mp (A.view j) k hk l hl
    exact (out ⟨l, (unchanged A hl).symm.trans (e.symm.trans (val k hk))⟩).elim
  by_cases hl : l ∈ faults A j
  · obtain ⟨out, val⟩ := replacement A B fix eq ⟨l, hl⟩
    exact (out ⟨k, (unchanged A hk).symm.trans (e.trans (val l hl))⟩).elim
  exact A.clean j ((unchanged A hk).symm.trans (e.trans (unchanged A hl)))

theorem sharp (fix : ∀ j k, k ≠ i → C j k = D j k)
    (few : coincidences C D i ≤ 1) (m : Fintype.card ι = (n+1)*b+1) :
    coincidences C D i = 1 ∧ (∀ k, uses A k = b) ∧ (∀ k, uses B k = b) ∧
    ∀ j, (if C j i = D j i then 0 else 2) = cost A i j + cost B i j := by
  have le (j : ι) (_ : j ∈ univ) := view_lower A B fix j
  have h := sum_le_sum le
  have e := lower_sum C D i
  have ha := side_bound A i
  have hb := side_bound B i
  rw [sum_add_distrib] at h
  refine ⟨by omega, exhausted A i (by omega), exhausted B i (by omega), ?_⟩
  intro j
  apply (sum_eq_sum_iff_of_le le).mp _ j (mem_univ _)
  rw [sum_add_distrib]
  omega

theorem new_values (fix : ∀ j k, k ≠ i → C j k = D j k)
    (eq : (if C j i = D j i then 0 else 2) = cost A i j + cost B i j)
    (h : (faults A j).Nonempty) :
    Set.range (R j) \ Set.range (C j) = {D j i} := by
  obtain ⟨out, val⟩ := replacement A B fix eq h
  ext v
  constructor
  · rintro ⟨⟨o, rfl⟩, hv⟩
    obtain ⟨k, rfl⟩ := (A.assign j).surjective o
    exact val k (by by_contra hn; exact hv ⟨k, (unchanged A hn).symm⟩)
  · rintro rfl
    obtain ⟨k, hk⟩ := h
    exact ⟨⟨_, val k hk⟩, out⟩

include A B in
theorem changed_count (fix : ∀ j k, k ≠ i → C j k = D j k)
    (few : coincidences C D i ≤ 1) (m : Fintype.card ι = (n+1)*b+1) :
    (univ.filter fun j => Set.range (R j) ≠ Set.range (C j)).card = n*b ∧
    ∀ j, Set.range (R j) ≠ Set.range (C j) →
      Set.range (R j) \ Set.range (C j) = {D j i} := by
  obtain ⟨_, allA, _, eq⟩ := sharp A B fix few m
  have iff (j : ι) : Set.range (R j) ≠ Set.range (C j) ↔ (faults A j).Nonempty := by
    constructor
    · intro h
      by_contra hn
      apply h
      have e : R j ∘ A.assign j = C j :=
        funext fun k => unchanged A (fun hk => hn ⟨k, hk⟩)
      rw [← e, Set.range_comp, (A.assign j).surjective.range_eq, Set.image_univ]
    · intro h e
      have t := new_values A B fix (eq j) h
      rw [e] at t
      simp at t
  refine ⟨?_, fun j h => new_values A B fix (eq j) ((iff j).mp h)⟩
  rw [card_filter]
  calc
    _ = ∑ j, (faults A j).card := by
      apply sum_congr rfl
      intro j _
      split
      next h =>
        obtain ⟨k, hk⟩ := (iff j).mp h
        simp [single_fault A hk]
      next h =>
        have he : faults A j = ∅ := not_nonempty_iff_eq_empty.mp (mt (iff j).mpr h)
        simp [he]
    _ = ∑ k, uses A k := by
      simp only [uses, card_filter]
      rw [sum_comm]
      simp
    _ = _ := by simp [allA]

theorem row_counts (fix : ∀ j k, k ≠ i → C j k = D j k)
    (few : coincidences C D i ≤ 1) (m : Fintype.card ι = (n+1)*b+1) :
    (univ.filter fun j => faults A j = ∅ ∧ faults B j = ∅).card = 1 ∧
    (univ.filter fun j => faults A j = {i} ∧ faults B j = ∅).card = b ∧
    (univ.filter fun j => faults A j = ∅ ∧ faults B j = {i}).card = b ∧
    ∀ k, k ≠ i → (univ.filter fun j => faults A j = {k} ∧ faults B j = {k}).card = b := by
  obtain ⟨one, ha, hb, eq⟩ := sharp A B fix few m
  unfold coincidences at one
  unfold uses at ha hb
  refine ⟨Eq.trans ?_ one, Eq.trans ?_ (ha i), Eq.trans ?_ (hb i), fun k hk => Eq.trans ?_ (ha k)⟩
  all_goals
    apply congrArg Finset.card
    apply filter_congr
    intro j _
    rcases table A B fix (eq j) with ⟨e, a, d⟩ | ⟨e, (⟨a, d⟩ | ⟨a, d⟩ | ⟨l, hl, a, d⟩)⟩
    all_goals simp [a, d, e]
    all_goals grind

end
end Unlabeled.Occurrences
