module

public import Unlabeled.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace Unlabeled.Occurrences
open Finset
open scoped Classical
noncomputable section

variable {ι V : Type*} [Fintype ι] {n b : ℕ}
variable {R C D : ι → Fin n → V}

def errors (R C : ι → Fin n → V) (p : ι → LinePerm n) (j : ι) :=
  univ.filter fun i => R j (p j i) ≠ C j i

structure Explanation (R C : ι → Fin n → V) (b : ℕ) where
  clean : ∀ j, Function.Injective (C j)
  assign : ι → LinePerm n
  view : ∀ j, (errors R C assign j).card ≤ 1
  budget : ∀ i, (univ.filter fun j => i ∈ errors R C assign j).card ≤ b

abbrev SceneExplanation {F : Type*} [Field F] (s : Scene F n ι)
    (r : ι → Fin n → ImageLine F) (b : ℕ) := Explanation r s.ordered b

def ofScene {F : Type*} [Field F] (s : Scene F n ι)
    (r : ι → Fin n → ImageLine F) (p : ι → LinePerm n)
    (hv : ∀ j, (errors r s.ordered p j).card ≤ 1)
    (hb : ∀ i, (univ.filter fun j => i ∈ errors r s.ordered p j).card ≤ b) :
    SceneExplanation s r b :=
  ⟨fun j => (s.valid j).ordered_injective, p, hv, hb⟩

variable (A : Explanation R C b) (B : Explanation R D b)

def renumber (q : ι → LinePerm n) (R : ι → Fin n → V) :=
  fun j i => R j ((q j).symm i)

theorem errors_renumber (q : ι → LinePerm n) (j : ι) :
    errors (renumber q R) C (fun k => (A.assign k).trans (q k)) j =
      errors R C A.assign j := by
  ext
  simp [errors, renumber]

def Explanation.reindex (q : ι → LinePerm n) : Explanation (renumber q R) C b :=
  ⟨A.clean, fun j => (A.assign j).trans (q j),
    fun j => by rw [errors_renumber]; exact A.view j,
    fun i => by simp only [errors_renumber]; exact A.budget i⟩

def charged (j : ι) := (errors R C A.assign j).map (A.assign j).toEmbedding

@[simp] theorem mem_charged (j : ι) (o : Fin n) :
    o ∈ charged A j ↔ (A.assign j).symm o ∈ errors R C A.assign j := by
  simp [charged]

def struck (j : ι) := charged A j ∪ charged B j

def kept (j : ι) := univ \ struck A B j

def matched (j : ι) := (kept A B j).map (A.assign j).symm.toEmbedding

theorem unmatched (j : ι) (i : Fin n) :
    i ∉ matched A B j ↔ i ∈ errors R C A.assign j ∨
      (B.assign j).symm (A.assign j i) ∈ errors R D B.assign j := by
  simp [matched, kept, struck]
  tauto

theorem matched_card (j : ι) : (matched A B j).card = (kept A B j).card :=
  card_map _

def partner (j : ι) := (A.assign j).trans (B.assign j).symm

theorem partner_mem (j : ι) (i : Fin n) :
    partner A B j i ∈ matched B A j ↔ i ∈ matched A B j := by
  apply not_iff_not.mp
  rw [unmatched, unmatched]
  simp [partner, or_comm]

def common (j : ι) : ↥(matched A B j) ≃ ↥(matched B A j) :=
  Equiv.subtypeEquiv (partner A B j) (fun i => (partner_mem A B j i).symm)

theorem agree (j : ι) (i : ↥(matched A B j)) :
    C j i = D j (common A B j i) := by
  have h := mt (unmatched A B j i).mpr (not_not.mpr i.property)
  simp [errors] at h
  change C j i = D j ((B.assign j).symm (A.assign j i))
  exact h.1.symm.trans h.2

theorem reindex_matched (q : ι → LinePerm n) (j : ι) :
    matched (A.reindex q) (B.reindex q) j = matched A B j := by
  ext i
  apply not_iff_not.mp
  rw [unmatched, unmatched]
  simp [Explanation.reindex, errors, renumber]

theorem charged_le (j : ι) : (charged A j).card ≤ 1 := by
  rw [charged, card_map]
  exact A.view j

theorem struck_le (j : ι) : (struck A B j).card ≤ 2 :=
  (card_union_le _ _).trans (Nat.add_le_add (charged_le A j) (charged_le B j))

theorem two_struck (j : ι) (h : (struck A B j).card = 2) :
    (charged A j).card = 1 ∧ (charged B j).card = 1 ∧
      Disjoint (charged A j) (charged B j) := by
  have e := card_union_add_card_inter (charged A j) (charged B j)
  unfold struck at h
  have := charged_le A j
  have hb := charged_le B j
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  omega

def x (j : ι) := 2 - (struck A B j).card

theorem x_bounds (j : ι) : 0 ≤ x A B j ∧ x A B j ≤ 2 :=
  ⟨Nat.zero_le _, Nat.sub_le _ _⟩

theorem kept_card (hn : 2 ≤ n) (j : ι) :
    (kept A B j).card = n - 2 + x A B j := by
  rw [kept, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, x]
  have := struck_le A B j
  omega

theorem total (A : Explanation R C b) : ∑ j, (charged A j).card ≤ n * b := by
  simp only [charged, card_map]
  calc
    _ = ∑ i : Fin n, (univ.filter fun j => i ∈ errors R C A.assign j).card := by
      simp only [card_filter]
      rw [sum_comm]
      simp
    _ ≤ ∑ _i : Fin n, b := sum_le_sum fun i _ => A.budget i
    _ = _ := by simp

theorem deficit : ∑ j, (2 - x A B j) ≤ 2 * n * b := by
  calc
    _ ≤ ∑ j, ((charged A j).card + (charged B j).card) := by
      apply sum_le_sum
      intro j _
      have h := struck_le A B j
      rw [x, Nat.sub_sub_self h]
      exact card_union_le _ _
    _ ≤ n * b + n * b := by rw [sum_add_distrib]; exact Nat.add_le_add (total A) (total B)
    _ = _ := by ring

theorem threshold (hm : (n + 1) * b + 1 ≤ Fintype.card ι) :
    2 * b + 2 ≤ ∑ j, x A B j := by
  have e : (∑ j, (2 - x A B j)) + (∑ j, x A B j) = Fintype.card ι * 2 := by
    rw [← sum_add_distrib]
    simp [Nat.sub_add_cancel (x_bounds A B _).2]
  have h := deficit A B
  rw [Nat.add_mul, Nat.one_mul] at hm
  rw [Nat.mul_assoc] at h
  omega

end
end Unlabeled.Occurrences
