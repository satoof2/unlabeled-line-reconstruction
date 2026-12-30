module

public import Unlabeled.Occurrences
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Capped per-view line errors and equation (12) / Appendix B counts (CappedErrors)

This module generalizes `Unlabeled.Occurrences` to allow up to `c` charged occurrences per view
(`CappedExplanation`), without modifying `Unlabeled.Occurrences`. It proves:

* monotonicity in `(b, c)`, restriction along injective view maps, occurrence renumbering,
  uniform label renaming, inclusion from `Occurrences.Explanation`, and conversion back to
  `Occurrences.Explanation` when each view actually has at most `1` error;
* the common correspondence on the `n - d_j` surviving occurrences outside the union of charged
  occurrences from both sides, together with `∑ d_j ≤ 2 n b` and the equation (12) identity
  `E + ∑ d_j = 2 m + ∑ (d_j - 2)_+`;
* the purely combinatorial Lemma 16 (`b ≥ 2`) and Appendix B (`b = 1`) inequalities on sorted
  deficit sequences at `m = m₀ = (n + 1) b + 1` for `n ≥ 9`, including the exact three
  exceptional sorted lists at `n = 9, b = 1` and the Appendix B.2 bound `g - 2 > 4` for `z ≤ 1`.

Nothing here assumes `d_j = 2` means one charge on each side, and no geometric hypotheses are used.
-/

@[expose] public section

namespace Unlabeled.CappedErrors

open Finset Unlabeled.Occurrences
open scoped Classical

noncomputable section

/-! ### Capped explanations and basic operations -/

section Explanations

variable {ι κ V : Type*} [Fintype ι] [Fintype κ] {n b b' c c' : ℕ}
variable {R C D : ι → Fin n → V}

/-- An explanation of a received occurrence sequence `R` by a clean sequence `C` with total
per-label budget `b` and per-view cap `c`. -/
structure CappedExplanation (R C : ι → Fin n → V) (b c : ℕ) where
  clean : ∀ j, Function.Injective (C j)
  assign : ι → LinePerm n
  view : ∀ j, (errors R C assign j).card ≤ c
  budget : ∀ i, (univ.filter fun j => i ∈ errors R C assign j).card ≤ b

/-- A capped explanation for a geometric `Scene`. -/
abbrev SceneCappedExplanation {F : Type*} [Field F] (s : Scene F n ι)
    (r : ι → Fin n → ImageLine F) (b c : ℕ) :=
  CappedExplanation r s.ordered b c

/-- Construct a `SceneCappedExplanation` from a valid `Scene`. -/
def ofScene {F : Type*} [Field F] (s : Scene F n ι)
    (r : ι → Fin n → ImageLine F) (p : ι → LinePerm n)
    (hv : ∀ j, (errors r s.ordered p j).card ≤ c)
    (hb : ∀ i, (univ.filter fun j => i ∈ errors r s.ordered p j).card ≤ b) :
    SceneCappedExplanation s r b c :=
  ⟨fun j => (s.valid j).ordered_injective, p, hv, hb⟩

/-- Monotonicity in both the per-label budget `b` and the per-view cap `c`. -/
def CappedExplanation.weaken (A : CappedExplanation R C b c) (hb : b ≤ b') (hc : c ≤ c') :
    CappedExplanation R C b' c' :=
  ⟨A.clean, A.assign, fun j => (A.view j).trans hc, fun i => (A.budget i).trans hb⟩

/-- Monotonicity in the per-view cap `c`. -/
def CappedExplanation.weakenCap (A : CappedExplanation R C b c) (hc : c ≤ c') :
    CappedExplanation R C b c' :=
  A.weaken le_rfl hc

/-- Monotonicity in the per-label budget `b`. -/
def CappedExplanation.weakenBudget (A : CappedExplanation R C b c) (hb : b ≤ b') :
    CappedExplanation R C b' c :=
  A.weaken hb le_rfl

/-- Inclusion from the legacy `Occurrences.Explanation` (`c = 1`) into any cap `c ≥ 1`. -/
def ofExplanation (A : Explanation R C b) (hc : 1 ≤ c) : CappedExplanation R C b c :=
  ⟨A.clean, A.assign, fun j => (A.view j).trans hc, A.budget⟩

/-- Inclusion from `Occurrences.Explanation` with cap `1`. -/
def ofExplanationOne (A : Explanation R C b) : CappedExplanation R C b 1 :=
  ofExplanation A le_rfl

/-- Conversion back to `Occurrences.Explanation` once every view is known to have at most `1`
error. -/
def CappedExplanation.toExplanation (A : CappedExplanation R C b c)
    (h1 : ∀ j, (errors R C A.assign j).card ≤ 1) : Explanation R C b :=
  ⟨A.clean, A.assign, h1, A.budget⟩

/-- Conversion back to `Occurrences.Explanation` when the cap is `1`. -/
def CappedExplanation.toExplanationOfCapOne (A : CappedExplanation R C b 1) :
    Explanation R C b :=
  A.toExplanation A.view

/-- Restriction of a capped explanation along an injective reindexing of views. -/
def CappedExplanation.restrict (A : CappedExplanation R C b c) (f : κ → ι)
    (hf : Function.Injective f) :
    CappedExplanation (fun k => R (f k)) (fun k => C (f k)) b c where
  clean k := A.clean (f k)
  assign k := A.assign (f k)
  view k := A.view (f k)
  budget i := by
    have hcard :
        (univ.filter fun k : κ => i ∈ errors (fun k => R (f k)) (fun k => C (f k))
          (fun k => A.assign (f k)) k).card ≤
        (univ.filter fun j : ι => i ∈ errors R C A.assign j).card := by
      have hsub :
          (univ.filter fun k : κ => i ∈ errors (fun k => R (f k)) (fun k => C (f k))
            (fun k => A.assign (f k)) k).image f ⊆
          univ.filter fun j : ι => i ∈ errors R C A.assign j := by
        intro j hj
        rcases mem_image.1 hj with ⟨k, hk, rfl⟩
        simp only [mem_filter, mem_univ, true_and, errors] at hk ⊢
        exact hk
      calc
        _ = ((univ.filter fun k : κ => i ∈ errors (fun k => R (f k)) (fun k => C (f k))
              (fun k => A.assign (f k)) k).image f).card := (card_image_of_injective _ hf).symm
        _ ≤ _ := card_le_card hsub
    exact hcard.trans (A.budget i)

/-- Renumbering the received occurrences in each view preserves errors and bounds. -/
theorem errors_renumber (A : CappedExplanation R C b c) (q : ι → LinePerm n) (j : ι) :
    errors (renumber q R) C (fun k => (A.assign k).trans (q k)) j =
      errors R C A.assign j := by
  ext
  simp [errors, renumber]

/-- Reindex the received occurrences in each view by `q`. -/
def CappedExplanation.reindex (A : CappedExplanation R C b c) (q : ι → LinePerm n) :
    CappedExplanation (renumber q R) C b c :=
  ⟨A.clean, fun j => (A.assign j).trans (q j),
    fun j => by rw [errors_renumber]; exact A.view j,
    fun i => by simp only [errors_renumber]; exact A.budget i⟩

/-- Uniformly renaming the clean labels by a permutation `π : LinePerm n`. -/
def CappedExplanation.renameLabels (A : CappedExplanation R C b c) (π : LinePerm n) :
    CappedExplanation R (fun j i => C j (π i)) b c where
  clean j := (A.clean j).comp π.injective
  assign j := π.trans (A.assign j)
  view j := by
    have hcard :
        (errors R (fun j i => C j (π i)) (fun j => π.trans (A.assign j)) j).card =
        (errors R C A.assign j).card := by
      refine card_bij (fun i _ => π i) ?_ ?_ ?_
      · intro i hi
        rw [errors, mem_filter] at hi ⊢
        exact ⟨mem_univ _, hi.2⟩
      · intro i₁ _ i₂ _ h
        exact π.injective h
      · intro i hi
        refine ⟨π.symm i, ?_, by simp⟩
        rw [errors, mem_filter] at hi ⊢
        exact ⟨mem_univ _, by simpa using hi.2⟩
    rw [hcard]
    exact A.view j
  budget i := by
    have hset :
        (univ.filter fun j =>
          i ∈ errors R (fun j i => C j (π i)) (fun j => π.trans (A.assign j)) j) =
        (univ.filter fun j => π i ∈ errors R C A.assign j) := by
      ext j
      rw [mem_filter, mem_filter, errors, errors, mem_filter, mem_filter]
      simp
    rw [hset]
    exact A.budget (π i)

end Explanations

/-! ### Common correspondence, `d_j`, survivors, and equation (12) -/

section Correspondence

variable {ι V : Type*} [Fintype ι] {n b c₁ c₂ : ℕ}
variable {R C D : ι → Fin n → V}
variable (A : CappedExplanation R C b c₁) (B : CappedExplanation R D b c₂)

/-- The received occurrences charged by `A` in view `j`. -/
def charged (j : ι) : Finset (Fin n) :=
  (errors R C A.assign j).map (A.assign j).toEmbedding

@[simp]
theorem mem_charged (j : ι) (o : Fin n) :
    o ∈ charged A j ↔ (A.assign j).symm o ∈ errors R C A.assign j := by
  simp [charged]

theorem charged_card (j : ι) : (charged A j).card = (errors R C A.assign j).card :=
  card_map _

theorem charged_le (j : ι) : (charged A j).card ≤ c₁ := by
  rw [charged_card]
  exact A.view j

/-- Total number of charged occurrences across all views is at most `n * b`. -/
theorem total : ∑ j, (charged A j).card ≤ n * b := by
  simp only [charged_card]
  calc
    _ = ∑ i : Fin n, (univ.filter fun j => i ∈ errors R C A.assign j).card := by
      simp only [card_filter]
      rw [sum_comm]
      simp
    _ ≤ ∑ _i : Fin n, b := sum_le_sum fun i _ => A.budget i
    _ = _ := by simp

/-- The union of charged occurrences from both sides in view `j`. -/
def struck (j : ι) : Finset (Fin n) := charged A j ∪ charged B j

/-- `d_j`: the number of struck occurrences in view `j`. -/
def deficit (j : ι) : ℕ := (struck A B j).card

theorem deficit_le_n (j : ι) : deficit A B j ≤ n := by
  unfold deficit
  simpa using card_le_univ (struck A B j)

theorem deficit_le_caps (j : ι) : deficit A B j ≤ c₁ + c₂ :=
  (card_union_le _ _).trans (Nat.add_le_add (charged_le A j) (charged_le B j))

/-- The surviving occurrences in view `j`, outside the union of charged occurrences. -/
def kept (j : ι) : Finset (Fin n) := univ \ struck A B j

/-- The `A`-labels corresponding to the surviving occurrences in view `j`. -/
def matched (j : ι) : Finset (Fin n) := (kept A B j).map (A.assign j).symm.toEmbedding

theorem unmatched (j : ι) (i : Fin n) :
    i ∉ matched A B j ↔ i ∈ errors R C A.assign j ∨
      (B.assign j).symm (A.assign j i) ∈ errors R D B.assign j := by
  simp [matched, kept, struck]
  tauto

theorem matched_card (j : ι) : (matched A B j).card = (kept A B j).card :=
  card_map _

/-- Exactly `n - d_j` occurrences survive in view `j`. -/
theorem kept_card (j : ι) : (kept A B j).card = n - deficit A B j := by
  rw [kept, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, deficit]

/-- Exactly `n - d_j` clean labels are matched in view `j`. -/
theorem matched_card_eq (j : ι) : (matched A B j).card = n - deficit A B j := by
  rw [matched_card, kept_card]

/-- The permutation induced between `A`-labels and `B`-labels in view `j`. -/
def partner (j : ι) : LinePerm n := (A.assign j).trans (B.assign j).symm

theorem partner_mem (j : ι) (i : Fin n) :
    partner A B j i ∈ matched B A j ↔ i ∈ matched A B j := by
  apply not_iff_not.mp
  rw [unmatched, unmatched]
  simp [partner, or_comm]

/-- The common correspondence between surviving `A`-labels and surviving `B`-labels in view `j`. -/
def common (j : ι) : ↥(matched A B j) ≃ ↥(matched B A j) :=
  Equiv.subtypeEquiv (partner A B j) (fun i => (partner_mem A B j i).symm)

/-- The two clean projections agree on every matched pair. -/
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
  simp [CappedExplanation.reindex, errors, renumber]

/-- Total deficit bound: `∑ d_j ≤ 2 n b`. -/
theorem sum_deficit_le : ∑ j, deficit A B j ≤ 2 * n * b := by
  calc
    ∑ j, deficit A B j ≤ ∑ j, ((charged A j).card + (charged B j).card) :=
      sum_le_sum fun j _ => card_union_le _ _
    _ = (∑ j, (charged A j).card) + (∑ j, (charged B j).card) := sum_add_distrib
    _ ≤ n * b + n * b := Nat.add_le_add (total A) (total B)
    _ = 2 * n * b := by ring

end Correspondence

/-! ### Equation (12) and abstract deficit-sequence arithmetic -/

section Arithmetic

/-- The threshold `m₀ = (n + 1) b + 1`. -/
def m0 (n b : ℕ) : ℕ := (n + 1) * b + 1

/-- `E = ∑ (2 - d_j)_+`. -/
def surplus {ι : Type*} [Fintype ι] (d : ι → ℕ) : ℕ := ∑ j, (2 - d j)

/-- `∑ (d_j - 2)_+`. -/
def excess {ι : Type*} [Fintype ι] (d : ι → ℕ) : ℕ := ∑ j, (d j - 2)

/-- Number of views with `d_j ≤ k`. -/
def countLe {ι : Type*} [Fintype ι] (d : ι → ℕ) (k : ℕ) : ℕ :=
  (univ.filter fun j => d j ≤ k).card

/-- `z = #{j | d_j = 0}`. -/
def zCount {ι : Type*} [Fintype ι] (d : ι → ℕ) : ℕ :=
  (univ.filter fun j => d j = 0).card

/-- `g = #{j | d_j ≤ 2}`. -/
def gCount {ι : Type*} [Fintype ι] (d : ι → ℕ) : ℕ := countLe d 2

/-- `u = #{j | d_j ≤ 3}`. -/
def uCount {ι : Type*} [Fintype ι] (d : ι → ℕ) : ℕ := countLe d 3

theorem zCount_eq_countLe_zero {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    zCount d = countLe d 0 := by
  simp [zCount, countLe]

/-- Equation (12) identity in `ℕ`: `E + ∑ d_j = 2 m + ∑ (d_j - 2)_+`. -/
theorem surplus_add_sum {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    surplus d + ∑ j, d j = 2 * Fintype.card ι + excess d := by
  unfold surplus excess
  rw [← sum_add_distrib]
  have hpt : ∀ j : ι, (2 - d j) + d j = 2 + (d j - 2) := fun j => by omega
  simp_rw [hpt, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card ι) 2]

/-- Lower bound on `E`: when `m ≥ m₀ = (n + 1) b + 1` and `∑ d_j ≤ 2 n b`,
`2 b + 2 + ∑ (d_j - 2)_+ ≤ E`. -/
theorem two_mul_b_add_two_add_excess_le_surplus {ι : Type*} [Fintype ι] {n b : ℕ}
    {d : ι → ℕ} (hm : m0 n b ≤ Fintype.card ι) (hsum : ∑ j, d j ≤ 2 * n * b) :
    2 * b + 2 + excess d ≤ surplus d := by
  have h12 := surplus_add_sum d
  unfold m0 at hm
  rw [Nat.add_mul, Nat.one_mul] at hm
  rw [mul_assoc] at hsum
  omega

/-- Lower bound `2 b + 2 ≤ E`. -/
theorem two_mul_b_add_two_le_surplus {ι : Type*} [Fintype ι] {n b : ℕ}
    {d : ι → ℕ} (hm : m0 n b ≤ Fintype.card ι) (hsum : ∑ j, d j ≤ 2 * n * b) :
    2 * b + 2 ≤ surplus d :=
  le_trans (Nat.le_add_right _ _) (two_mul_b_add_two_add_excess_le_surplus hm hsum)

/-- At `b = 1` and `m = n + 2`, if `E = 4`, then `excess d = 0` and every `d_j ≤ 2`. -/
theorem le_two_of_surplus_eq_four {ι : Type*} [Fintype ι] {n : ℕ} {d : ι → ℕ}
    (hm : Fintype.card ι = m0 n 1) (hsum : ∑ j, d j ≤ 2 * n) (hE : surplus d = 4) :
    ∀ j, d j ≤ 2 := by
  have h := two_mul_b_add_two_add_excess_le_surplus (n := n) (b := 1) (d := d)
    hm.ge (by simpa using hsum)
  have hex : excess d = 0 := by omega
  intro j
  have hle : d j - 2 ≤ excess d :=
    single_le_sum (f := fun k => d k - 2) (fun _ _ => Nat.zero_le _) (mem_univ j)
  omega

/-- Equation (12) specialized to the deficit of two capped explanations. -/
theorem surplus_deficit_ge {ι V : Type*} [Fintype ι] {n b c₁ c₂ : ℕ}
    {R C D : ι → Fin n → V}
    (A : CappedExplanation R C b c₁) (B : CappedExplanation R D b c₂)
    (hm : m0 n b ≤ Fintype.card ι) :
    2 * b + 2 + excess (deficit A B) ≤ surplus (deficit A B) :=
  two_mul_b_add_two_add_excess_le_surplus hm (sum_deficit_le A B)

/-- Any finite index family `d : ι → ℕ` can be reindexed into a monotone sequence on `Fin m`. -/
theorem exists_monotone_equiv {ι : Type*} [Fintype ι] {m : ℕ} (hm : Fintype.card ι = m)
    (d : ι → ℕ) :
    ∃ e : Fin m ≃ ι, Monotone (d ∘ e) ∧
      (∑ i, d (e i) = ∑ j, d j) ∧
      surplus (d ∘ e) = surplus d ∧
      excess (d ∘ e) = excess d ∧
      zCount (d ∘ e) = zCount d ∧
      gCount (d ∘ e) = gCount d ∧
      uCount (d ∘ e) = uCount d := by
  let e₀ : Fin m ≃ ι := (Fintype.equivFinOfCardEq hm).symm
  let p : Equiv.Perm (Fin m) := Tuple.sort (d ∘ e₀)
  let e : Fin m ≃ ι := p.trans e₀
  refine ⟨e, Tuple.monotone_sort (d ∘ e₀), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Equiv.sum_comp e d
  · exact Equiv.sum_comp e (fun j => 2 - d j)
  · exact Equiv.sum_comp e (fun j => d j - 2)
  · simpa [zCount] using card_bij (fun i _ => e i) (fun i hi => by simpa using hi)
      (fun _ _ _ _ h => e.injective h)
      (fun j hj => ⟨e.symm j, by simpa using hj, by simp⟩)
  · simpa [gCount, countLe] using card_bij (fun i _ => e i) (fun i hi => by simpa using hi)
      (fun _ _ _ _ h => e.injective h)
      (fun j hj => ⟨e.symm j, by simpa using hj, by simp⟩)
  · simpa [uCount, countLe] using card_bij (fun i _ => e i) (fun i hi => by simpa using hi)
      (fun _ _ _ _ h => e.injective h)
      (fun j hj => ⟨e.symm j, by simpa using hj, by simp⟩)

/-! ### Sorted-sequence helpers -/

/-- Sum of the first three entries `D = d 0 + d 1 + d 2` of a sequence of length `m ≥ 3`. -/
def minThreeSum {m : ℕ} (hm : 3 ≤ m) (d : Fin m → ℕ) : ℕ :=
  d ⟨0, by omega⟩ + d ⟨1, by omega⟩ + d ⟨2, by omega⟩

private theorem card_filter_gt_eq {m : ℕ} (d : Fin m → ℕ) (k : ℕ) :
    (univ.filter fun j => k < d j).card = m - countLe d k := by
  unfold countLe
  have hdisj : Disjoint (univ.filter fun j => d j ≤ k) (univ.filter fun j => k < d j) := by
    rw [disjoint_filter]
    intro _ _ h1 h2; omega
  have hunion : (univ.filter fun j => d j ≤ k) ∪ (univ.filter fun j => k < d j) = univ := by
    ext j
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega
  have hcard := card_union_of_disjoint hdisj
  rw [hunion, card_univ, Fintype.card_fin] at hcard
  omega

private theorem countLe_le_card {m : ℕ} (d : Fin m → ℕ) (k : ℕ) : countLe d k ≤ m := by
  unfold countLe
  simpa using card_le_univ (univ.filter fun j => d j ≤ k)

private theorem surplus_le_two_mul_countLe_one {m : ℕ} (d : Fin m → ℕ) :
    surplus d ≤ zCount d + countLe d 1 := by
  unfold surplus zCount countLe
  rw [card_filter, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases h0 : d j = 0
  · simp [h0]
  · by_cases h1 : d j ≤ 1
    · simp [h0, h1]; omega
    · simp [h0, h1]; omega

private theorem countLe_one_ge_of_surplus {m : ℕ} (d : Fin m → ℕ) :
    surplus d ≤ 2 * countLe d 1 := by
  unfold surplus countLe
  rw [card_filter, mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases h1 : d j ≤ 1
  · simp [h1]
  · simp [h1]; omega

private theorem monotone_le_of_lt_countLe {m : ℕ} {d : Fin m → ℕ} (hmono : Monotone d)
    {k : ℕ} {i : Fin m} (hi : i.val < countLe d k) : d i ≤ k := by
  by_contra hlt
  have hsub : (univ.filter fun j : Fin m => d j ≤ k) ⊆ univ.filter fun j : Fin m => j.val < i.val := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    by_contra hge
    have : d i ≤ d j := hmono (show i ≤ j from Nat.le_of_not_lt hge)
    omega
  have hcard : countLe d k ≤ (univ.filter fun j : Fin m => j.val < i.val).card :=
    card_le_card hsub
  have hcard_lt : (univ.filter fun j : Fin m => j.val < i.val).card = i.val := by
    refine (card_bij (fun (j : Fin m) _ => j.val) ?_ ?_ ?_).trans (card_range i.val)
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      exact mem_range.2 hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro a ha
      rw [mem_range] at ha
      refine ⟨⟨a, by omega⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ha
  omega

private theorem monotone_gt_of_ge_countLe {m : ℕ} {d : Fin m → ℕ} (hmono : Monotone d)
    {k : ℕ} {i : Fin m} (hi : countLe d k ≤ i.val) : k < d i := by
  by_contra hle
  have hle' : d i ≤ k := Nat.le_of_not_lt hle
  have hsub : (univ.filter fun j : Fin m => j.val ≤ i.val) ⊆ univ.filter fun j : Fin m => d j ≤ k := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact (hmono (show j ≤ i from hj)).trans hle'
  have hcard : (univ.filter fun j : Fin m => j.val ≤ i.val).card ≤ countLe d k :=
    card_le_card hsub
  have hcard_le : (univ.filter fun j : Fin m => j.val ≤ i.val).card = i.val + 1 := by
    refine (card_bij (fun (j : Fin m) _ => j.val) ?_ ?_ ?_).trans (card_range (i.val + 1))
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      exact mem_range.2 (by omega)
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro a ha
      rw [mem_range] at ha
      refine ⟨⟨a, by omega⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      omega
  omega

private theorem sum_ge_base_plus_extra {m : ℕ} (d : Fin m → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    (m - zCount d) + k * (m - countLe d k) ≤ ∑ j, d j := by
  rw [zCount_eq_countLe_zero, ← card_filter_gt_eq d 0, ← card_filter_gt_eq d k]
  rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases h0 : 0 < d j
  · by_cases hk' : k < d j
    · simp [h0, hk']; omega
    · simp [h0, hk']; omega
  · have hk' : ¬ k < d j := by omega
    simp [h0, hk']

/-! ### Lemma 16 (`b ≥ 2`) bounds at `m = m₀` -/

/-- For `n ≥ 9`, `b ≥ 2`, `m = m₀ = (n + 1) b + 1`, and a monotone deficit sequence with
`∑ d_j ≤ 2 n b`:
`D ≤ 3`, `3 g ≥ (n + 3) b + 3 + D`, and `g - 3 > 2 D` (equivalently `2 D + 3 < g`). -/
theorem lemma16_b_ge_two {n b : ℕ} (hn : 9 ≤ n) (hb : 2 ≤ b)
    {d : Fin (m0 n b) → ℕ} (hmono : Monotone d) (hsum : ∑ j, d j ≤ 2 * n * b) :
    have hm3 : 3 ≤ m0 n b := by unfold m0; nlinarith
    let D := minThreeSum hm3 d
    D ≤ 3 ∧
      (n + 3) * b + 3 + D ≤ 3 * gCount d ∧
      2 * D + 3 < gCount d := by
  have hm3 : 3 ≤ m0 n b := by unfold m0; nlinarith
  set D := minThreeSum hm3 d
  have hE : 6 ≤ surplus d := by
    have := two_mul_b_add_two_le_surplus (n := n) (b := b) (d := d)
      (by simp) hsum
    omega
  have hc1 : 3 ≤ countLe d 1 := by
    have := countLe_one_ge_of_surplus d
    omega
  have hd0 : d ⟨0, by omega⟩ ≤ 1 := monotone_le_of_lt_countLe hmono (by dsimp; omega)
  have hd1 : d ⟨1, by omega⟩ ≤ 1 := monotone_le_of_lt_countLe hmono (by dsimp; omega)
  have hd2 : d ⟨2, by omega⟩ ≤ 1 := monotone_le_of_lt_countLe hmono (by dsimp; omega)
  have hD : D ≤ 3 := by
    change d ⟨0, by omega⟩ + d ⟨1, by omega⟩ + d ⟨2, by omega⟩ ≤ 3
    omega
  let S3 : Finset (Fin (m0 n b)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  let H3 : Finset (Fin (m0 n b)) := univ.filter fun j => 2 < d j
  have hdisj : Disjoint S3 H3 := by
    rw [disjoint_left]
    intro j hjS hjH
    simp only [H3, mem_filter, mem_univ, true_and] at hjH
    simp only [S3, mem_insert, mem_singleton] at hjS
    rcases hjS with rfl | rfl | rfl <;> omega
  have hS3 : ∑ j ∈ S3, d j = D := by
    have h01 : (⟨0, by omega⟩ : Fin (m0 n b)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h02 : (⟨0, by omega⟩ : Fin (m0 n b)) ≠ ⟨2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h12 : (⟨1, by omega⟩ : Fin (m0 n b)) ≠ ⟨2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp [S3, D, minThreeSum, h01, h02, h12, add_assoc]
  have hH3 : 3 * (m0 n b - gCount d) ≤ ∑ j ∈ H3, d j := by
    calc
      3 * (m0 n b - gCount d) = 3 * H3.card := by
        rw [gCount, ← card_filter_gt_eq d 2]
      _ = ∑ _j ∈ H3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ H3, d j := sum_le_sum fun j hj => by
        simp only [H3, mem_filter, mem_univ, true_and] at hj; omega
  have hsum_ge : D + 3 * (m0 n b - gCount d) ≤ ∑ j, d j := by
    calc
      D + 3 * (m0 n b - gCount d) ≤ (∑ j ∈ S3, d j) + (∑ j ∈ H3, d j) := by
        rw [hS3]; exact Nat.add_le_add_left hH3 _
      _ = ∑ j ∈ S3 ∪ H3, d j := (sum_union hdisj).symm
      _ ≤ ∑ j ∈ univ, d j := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hg_le : gCount d ≤ m0 n b := countLe_le_card d 2
  have h3g : (n + 3) * b + 3 + D ≤ 3 * gCount d := by
    have hm0 : m0 n b = n * b + b + 1 := by unfold m0; ring
    have hnb : (n + 3) * b = n * b + 3 * b := by ring
    rw [mul_assoc] at hsum
    omega
  have h27 : 27 + D ≤ 3 * gCount d := by
    have : 24 ≤ (n + 3) * b := by nlinarith
    omega
  exact ⟨hD, h3g, by omega⟩

/-! ### Appendix B (`b = 1`) bounds at `m = m₀ = n + 2` -/

/-- The three exceptional sorted deficit lists at `n = 9, b = 1, m = 11`. -/
def exceptionalLists : List (List ℕ) :=
  [ [1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 5],
    [1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 4] ]

/-- Appendix B.1 (`z ≥ 2`): `D ≤ 2`, if `D = 2` then all `n` entries from index `2` onward equal
`2`, and in all cases `u - 3 > 2 D` (and `g > 2`). -/
theorem appendixB1_z_ge_two {n : ℕ} (hn : 9 ≤ n)
    {d : Fin (m0 n 1) → ℕ} (hmono : Monotone d) (hsum : ∑ j, d j ≤ 2 * n)
    (hz : 2 ≤ zCount d) :
    have hm3 : 3 ≤ m0 n 1 := by unfold m0; omega
    let D := minThreeSum hm3 d
    D ≤ 2 ∧
      (D = 2 → ∀ j : Fin (m0 n 1), 2 ≤ j.val → d j = 2) ∧
      2 * D + 3 < uCount d ∧
      2 < gCount d := by
  have hm0 : m0 n 1 = n + 2 := by unfold m0; omega
  have hm3 : 3 ≤ m0 n 1 := by omega
  set D := minThreeSum hm3 d
  rw [zCount_eq_countLe_zero] at hz
  have hd0 : d ⟨0, by omega⟩ = 0 := Nat.eq_zero_of_le_zero (monotone_le_of_lt_countLe hmono (by dsimp; omega))
  have hd1 : d ⟨1, by omega⟩ = 0 := Nat.eq_zero_of_le_zero (monotone_le_of_lt_countLe hmono (by dsimp; omega))
  have hd2_le : d ⟨2, by omega⟩ ≤ 2 := by
    by_contra hgt
    have hge3 : ∀ j : Fin (m0 n 1), 2 ≤ j.val → 3 ≤ d j := fun j hj => by
      have := hmono (show (⟨2, by omega⟩ : Fin (m0 n 1)) ≤ j from hj)
      omega
    let T : Finset (Fin (m0 n 1)) := univ.filter fun j => 2 ≤ j.val
    have hTcard : T.card = n := by
      have hsub : T = univ \ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext j
        simp only [T, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton,
          Fin.ext_iff]
        omega
      have h01 : (⟨0, by omega⟩ : Fin (m0 n 1)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [hsub, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_pair h01]
      omega
    have hsum3 : 3 * n ≤ ∑ j, d j := by
      calc
        3 * n = ∑ _j ∈ T, 3 := by rw [sum_const, hTcard, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ T, d j := sum_le_sum fun j hj => hge3 j (mem_filter.1 hj).2
        _ ≤ ∑ j ∈ univ, d j := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  have hD_eq : D = d ⟨2, by omega⟩ := by
    change d ⟨0, by omega⟩ + d ⟨1, by omega⟩ + d ⟨2, by omega⟩ = d ⟨2, by omega⟩
    omega
  have hD_le : D ≤ 2 := by omega
  have hD2_all : D = 2 → ∀ j : Fin (m0 n 1), 2 ≤ j.val → d j = 2 := by
    intro hD2 j hj
    have hge2 : ∀ k : Fin (m0 n 1), 2 ≤ k.val → 2 ≤ d k := fun k hk => by
      have := hmono (show (⟨2, by omega⟩ : Fin (m0 n 1)) ≤ k from hk)
      omega
    let T : Finset (Fin (m0 n 1)) := univ.filter fun k => 2 ≤ k.val
    have hTcard : T.card = n := by
      have hsub : T = univ \ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext k
        simp only [T, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton,
          Fin.ext_iff]
        omega
      have h01 : (⟨0, by omega⟩ : Fin (m0 n 1)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [hsub, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_pair h01]
      omega
    have hsumT_le : ∑ k ∈ T, d k ≤ 2 * n :=
      (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hsum
    have hsumT_ge : 2 * n ≤ ∑ k ∈ T, d k := by
      calc
        2 * n = ∑ _k ∈ T, 2 := by rw [sum_const, hTcard, smul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ T, d k := sum_le_sum fun k hk => hge2 k (mem_filter.1 hk).2
    have hsumT_eq : ∑ k ∈ T, d k = ∑ _k ∈ T, 2 := by
      rw [sum_const, hTcard, smul_eq_mul, mul_comm]; omega
    have hEq := (sum_eq_sum_iff_of_le (fun k hk => hge2 k (mem_filter.1 hk).2)).1 hsumT_eq.symm
    exact (hEq j (mem_filter.2 ⟨mem_univ _, hj⟩)).symm
  have hu_bound : 2 * D + 3 < uCount d := by
    by_cases hD2 : D = 2
    · have hu_eq : uCount d = m0 n 1 := by
        unfold uCount countLe
        have : (univ.filter fun j : Fin (m0 n 1) => d j ≤ 3) = univ := by
          ext j
          simp only [mem_filter, mem_univ, true_and, iff_true]
          by_cases hj : 2 ≤ j.val
          · rw [hD2_all hD2 j hj]; omega
          · have hjv : j.val = 0 ∨ j.val = 1 := by omega
            rcases hjv with h0 | h1
            · rw [show j = ⟨0, by omega⟩ from Fin.ext h0, hd0]; omega
            · rw [show j = ⟨1, by omega⟩ from Fin.ext h1, hd1]; omega
        rw [this, card_univ, Fintype.card_fin]
      omega
    · have h4 : 4 * (m0 n 1 - uCount d) ≤ ∑ j, d j := by
        calc
          4 * (m0 n 1 - uCount d) = 4 * (univ.filter fun j => 3 < d j).card := by
            rw [uCount, card_filter_gt_eq d 3]
          _ = ∑ _j ∈ univ.filter fun j => 3 < d j, 4 := by
            rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ univ.filter fun j => 3 < d j, d j := sum_le_sum fun j hj => by
            simp only [mem_filter, mem_univ, true_and] at hj; omega
          _ ≤ ∑ j ∈ univ, d j := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hu_le : uCount d ≤ m0 n 1 := countLe_le_card d 3
      omega
  have hg_gt : 2 < gCount d := by
    have h3 : 3 * (m0 n 1 - gCount d) ≤ ∑ j, d j := by
      calc
        3 * (m0 n 1 - gCount d) = 3 * (univ.filter fun j => 2 < d j).card := by
          rw [gCount, card_filter_gt_eq d 2]
        _ = ∑ _j ∈ univ.filter fun j => 2 < d j, 3 := by
          rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ univ.filter fun j => 2 < d j, d j := sum_le_sum fun j hj => by
          simp only [mem_filter, mem_univ, true_and] at hj; omega
        _ ≤ ∑ j ∈ univ, d j := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hg_le : gCount d ≤ m0 n 1 := countLe_le_card d 2
    omega
  exact ⟨hD_le, hD2_all, hu_bound, hg_gt⟩

/-- Appendix B.1 (`z = 1`): `D = 2`, `3 ≤ countLe d 1`, and `u - 3 > 2 D`. -/
theorem appendixB1_z_eq_one {n : ℕ} (hn : 9 ≤ n)
    {d : Fin (m0 n 1) → ℕ} (hmono : Monotone d) (hsum : ∑ j, d j ≤ 2 * n)
    (hz : zCount d = 1) :
    have hm3 : 3 ≤ m0 n 1 := by unfold m0; omega
    let D := minThreeSum hm3 d
    D = 2 ∧ 3 ≤ countLe d 1 ∧ 2 * D + 3 < uCount d := by
  have hm0 : m0 n 1 = n + 2 := by unfold m0; omega
  have hm3 : 3 ≤ m0 n 1 := by omega
  set D := minThreeSum hm3 d
  have hE : 4 ≤ surplus d :=
    two_mul_b_add_two_le_surplus (n := n) (b := 1) (d := d) (by simp) (by simpa using hsum)
  have hc1 : 3 ≤ countLe d 1 := by
    have := surplus_le_two_mul_countLe_one d
    omega
  have hz' : countLe d 0 = 1 := by rw [← zCount_eq_countLe_zero, hz]
  have hd0 : d ⟨0, by omega⟩ = 0 := Nat.eq_zero_of_le_zero (monotone_le_of_lt_countLe hmono (by dsimp; omega))
  have hd1_ge : 0 < d ⟨1, by omega⟩ := monotone_gt_of_ge_countLe hmono (by simp [hz'])
  have hd1_le : d ⟨1, by omega⟩ ≤ 1 := monotone_le_of_lt_countLe hmono (by dsimp; omega)
  have hd2_ge : 0 < d ⟨2, by omega⟩ := monotone_gt_of_ge_countLe hmono (by simp [hz'])
  have hd2_le : d ⟨2, by omega⟩ ≤ 1 := monotone_le_of_lt_countLe hmono (by dsimp; omega)
  have hD : D = 2 := by
    change d ⟨0, by omega⟩ + d ⟨1, by omega⟩ + d ⟨2, by omega⟩ = 2
    omega
  have hbase := sum_ge_base_plus_extra d 3 (by omega)
  have hu_le : uCount d ≤ m0 n 1 := countLe_le_card d 3
  change (m0 n 1 - zCount d) + 3 * (m0 n 1 - uCount d) ≤ ∑ j, d j at hbase
  exact ⟨hD, hc1, by omega⟩

/-- Appendix B.1 (`z = 0`): `D = 3`, `4 ≤ countLe d 1`, and either `u - 3 > 2 D` or
`n = 9`, `u = 9`, and `List.ofFn d` is one of the three exceptional lists
`(1⁹, 4, 4)`, `(1⁹, 4, 5)`, `(1⁸, 2, 4, 4)`. -/
theorem appendixB1_z_eq_zero {n : ℕ} (hn : 9 ≤ n)
    {d : Fin (m0 n 1) → ℕ} (hmono : Monotone d) (hsum : ∑ j, d j ≤ 2 * n)
    (hz : zCount d = 0) :
    have hm3 : 3 ≤ m0 n 1 := by unfold m0; omega
    let D := minThreeSum hm3 d
    D = 3 ∧ 4 ≤ countLe d 1 ∧
      (2 * D + 3 < uCount d ∨
        (n = 9 ∧ uCount d = 9 ∧ List.ofFn d ∈ exceptionalLists)) := by
  have hm0 : m0 n 1 = n + 2 := by unfold m0; omega
  have hm3 : 3 ≤ m0 n 1 := by omega
  set D := minThreeSum hm3 d
  have hE : 4 ≤ surplus d :=
    two_mul_b_add_two_le_surplus (n := n) (b := 1) (d := d) (by simp) (by simpa using hsum)
  have hc1 : 4 ≤ countLe d 1 := by
    have := surplus_le_two_mul_countLe_one d
    omega
  have hpos : ∀ j : Fin (m0 n 1), 1 ≤ d j := fun j => by
    have hz' : countLe d 0 = 0 := by rw [← zCount_eq_countLe_zero, hz]
    exact monotone_gt_of_ge_countLe hmono (by simp [hz'])
  have hd0 : d ⟨0, by omega⟩ = 1 :=
    le_antisymm (monotone_le_of_lt_countLe hmono (by dsimp; omega)) (hpos _)
  have hd1 : d ⟨1, by omega⟩ = 1 :=
    le_antisymm (monotone_le_of_lt_countLe hmono (by dsimp; omega)) (hpos _)
  have hd2 : d ⟨2, by omega⟩ = 1 :=
    le_antisymm (monotone_le_of_lt_countLe hmono (by dsimp; omega)) (hpos _)
  have hD : D = 3 := by
    change d ⟨0, by omega⟩ + d ⟨1, by omega⟩ + d ⟨2, by omega⟩ = 3
    omega
  have hbase := sum_ge_base_plus_extra d 3 (by omega)
  have hu_le : uCount d ≤ m0 n 1 := countLe_le_card d 3
  change (m0 n 1 - zCount d) + 3 * (m0 n 1 - uCount d) ≤ ∑ j, d j at hbase
  refine ⟨hD, hc1, ?_⟩
  by_cases hgt : 2 * D + 3 < uCount d
  · exact Or.inl hgt
  · right
    have hn9 : n = 9 := by omega
    have hu9 : uCount d = 9 := by omega
    subst hn9
    refine ⟨rfl, hu9, ?_⟩
    let f : Fin 11 → ℕ := d
    have hfsum : ∑ j : Fin 11, f j ≤ 18 := hsum
    have hsum18 :
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 ≤ 18 := by
      simpa [Fin.sum_univ_succ, add_assoc] using hfsum
    have h9 : 4 ≤ f 9 := monotone_gt_of_ge_countLe hmono (by change uCount d ≤ 9; omega)
    have h10 : 4 ≤ f 10 := monotone_gt_of_ge_countLe hmono (by change uCount d ≤ 10; omega)
    have hp0 : 1 ≤ f 0 := hpos (0 : Fin 11)
    have hp1 : 1 ≤ f 1 := hpos (1 : Fin 11)
    have hp2 : 1 ≤ f 2 := hpos (2 : Fin 11)
    have hp3 : 1 ≤ f 3 := hpos (3 : Fin 11)
    have hp4 : 1 ≤ f 4 := hpos (4 : Fin 11)
    have hp5 : 1 ≤ f 5 := hpos (5 : Fin 11)
    have hp6 : 1 ≤ f 6 := hpos (6 : Fin 11)
    have hp7 : 1 ≤ f 7 := hpos (7 : Fin 11)
    have hp8 : 1 ≤ f 8 := hpos (8 : Fin 11)
    have hm01 : f 0 ≤ f 1 := hmono (Fin.mk_le_mk.2 (by decide))
    have hm12 : f 1 ≤ f 2 := hmono (Fin.mk_le_mk.2 (by decide))
    have hm23 : f 2 ≤ f 3 := hmono (Fin.mk_le_mk.2 (by decide))
    have hm34 : f 3 ≤ f 4 := hmono (Fin.mk_le_mk.2 (by decide))
    have hm45 : f 4 ≤ f 5 := hmono (Fin.mk_le_mk.2 (by decide))
    have hm56 : f 5 ≤ f 6 := hmono (Fin.mk_le_mk.2 (by decide))
    have hm67 : f 6 ≤ f 7 := hmono (Fin.mk_le_mk.2 (by decide))
    have hm78 : f 7 ≤ f 8 := hmono (Fin.mk_le_mk.2 (by decide))
    have hm910 : f 9 ≤ f 10 := hmono (Fin.mk_le_mk.2 (by decide))
    have heq0 : f 0 = 1 := by omega
    have heq1 : f 1 = 1 := by omega
    have heq2 : f 2 = 1 := by omega
    have heq3 : f 3 = 1 := by omega
    have heq4 : f 4 = 1 := by omega
    have heq5 : f 5 = 1 := by omega
    have heq6 : f 6 = 1 := by omega
    have heq7 : f 7 = 1 := by omega
    have heq9 : f 9 = 4 := by omega
    have hlist : List.ofFn d =
        [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10] := by
      change List.ofFn f = _
      simp [List.ofFn_succ]
    rw [hlist, heq0, heq1, heq2, heq3, heq4, heq5, heq6, heq7, heq9]
    have hcases : (f 8 = 1 ∧ f 10 = 4) ∨ (f 8 = 1 ∧ f 10 = 5) ∨ (f 8 = 2 ∧ f 10 = 4) := by omega
    rcases hcases with ⟨h8, h10'⟩ | ⟨h8, h10'⟩ | ⟨h8, h10'⟩ <;>
      simp [h8, h10', exceptionalLists]

/-- Combined Appendix B.1 dichotomy for `b = 1`, `m = n + 2`, `n ≥ 9`:
`D ≤ 3`, and either `u - 3 > 2 D` or `n = 9, z = 0, u = 9, 4 ≤ countLe d 1` and `List.ofFn d`
is one of the three exceptional sorted lists. -/
theorem appendixB1 {n : ℕ} (hn : 9 ≤ n)
    {d : Fin (m0 n 1) → ℕ} (hmono : Monotone d) (hsum : ∑ j, d j ≤ 2 * n) :
    have hm3 : 3 ≤ m0 n 1 := by unfold m0; omega
    let D := minThreeSum hm3 d
    D ≤ 3 ∧
      (2 * D + 3 < uCount d ∨
        (n = 9 ∧ zCount d = 0 ∧ uCount d = 9 ∧ 4 ≤ countLe d 1 ∧
          List.ofFn d ∈ exceptionalLists)) := by
  by_cases hz2 : 2 ≤ zCount d
  · obtain ⟨hD, _, hu, _⟩ := appendixB1_z_ge_two hn hmono hsum hz2
    exact ⟨by omega, Or.inl hu⟩
  · have hz1 : zCount d = 0 ∨ zCount d = 1 := by omega
    rcases hz1 with hz0 | hz1
    · obtain ⟨hD, hc1, hdisj⟩ := appendixB1_z_eq_zero hn hmono hsum hz0
      refine ⟨by omega, hdisj.imp id ?_⟩
      rintro ⟨hn9, hu9, hmem⟩
      exact ⟨hn9, hz0, hu9, hc1, hmem⟩
    · obtain ⟨hD, _, hu⟩ := appendixB1_z_eq_one hn hmono hsum hz1
      exact ⟨by omega, Or.inl hu⟩

/-- Appendix B.2 bound for `b = 1, m = n + 2, n ≥ 9, z ≤ 1`:
at least three views have `d_j ≤ 1`, and `g - 2 > 4` (equivalently `6 < g`). -/
theorem appendixB2_z_le_one {n : ℕ} (hn : 9 ≤ n)
    {d : Fin (m0 n 1) → ℕ} (hsum : ∑ j, d j ≤ 2 * n) (hz : zCount d ≤ 1) :
    3 ≤ countLe d 1 ∧ 4 < gCount d - 2 := by
  have hm0 : m0 n 1 = n + 2 := by unfold m0; omega
  have hE : 4 ≤ surplus d :=
    two_mul_b_add_two_le_surplus (n := n) (b := 1) (d := d) (by simp) (by simpa using hsum)
  have hc1 : 3 ≤ countLe d 1 := by
    have := surplus_le_two_mul_countLe_one d
    omega
  have hbase := sum_ge_base_plus_extra d 2 (by omega)
  have hg_le : gCount d ≤ m0 n 1 := countLe_le_card d 2
  change (m0 n 1 - zCount d) + 2 * (m0 n 1 - gCount d) ≤ ∑ j, d j at hbase
  exact ⟨hc1, by omega⟩

end Arithmetic

end
end Unlabeled.CappedErrors
