module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact integer determinants by fraction-free elimination

A kernel-computable check for the value of the determinant of an integer matrix. All
arithmetic is over `ℤ`. No modulus enters, so the value is exact and carries its sign.

One stage takes a matrix `M` of size `n + 1`, the previous pivot `e`, a pivot row `r` and a
matrix `T` of size `n`. Row `r` is exchanged with row `0`, which gives the sign `rowSign r`.
With `d = M r 0` the check is `e * T = d * tail - column * row`, entry by entry. Together with
`d ≠ 0` and `e ≠ 0` this determines `det M` from `det T` through

`d ^ n * (rowSign r * det M) = d * e ^ n * det T`.

`Chain` records a full history with the declared determinant of every table. These are the
determinants of the current tables, not the pivots. `bareiss` computes such a history. The
quotients it uses are multiplied back and compared, so nothing is assumed about division.
-/

@[expose] public section

namespace Unlabeled

namespace ExactDet

open Matrix

/-! ### One stage -/

/-- One step of elimination without division, over any commutative ring. -/
theorem pivot_pow_mul_det {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    M 0 0 ^ n * M.det = M 0 0 * (Matrix.of fun i j : Fin n =>
      M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ).det := by
  let v : Fin (n + 1) → R := Fin.cases 1 fun _ => M 0 0
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => v i * M i j - (Fin.cases 0 (fun r => M r.succ 0) i : R) * M 0 j
  have hv : (Matrix.of fun i j => v i * M i j).det = M 0 0 ^ n * M.det := by
    rw [det_mul_column, Fin.prod_univ_succ]
    simp [v]
  have hN : (Matrix.of fun i j => v i * M i j).det = N.det := by
    refine det_eq_of_forall_row_eq_smul_add_const
      (fun i => (Fin.cases 0 (fun r => M r.succ 0) i : R)) 0 rfl fun i j => ?_
    simp [N, v]
  have h0 : ∀ i : Fin n, N i.succ 0 = 0 := fun i => by
    simp only [N, v, of_apply, Fin.cases_succ]
    ring
  rw [← hv, hN, det_succ_column_zero, Fin.sum_univ_succ]
  simp only [h0]
  simp [N, v, Matrix.submatrix]

/-- The sign of the exchange of row `0` with row `r`. It is `1` when no exchange happens. -/
def rowSign {n : ℕ} (r : Fin (n + 1)) : ℤ := if r = 0 then 1 else -1

theorem rowSign_mul_self {n : ℕ} (r : Fin (n + 1)) : rowSign r * rowSign r = 1 := by
  unfold rowSign
  split_ifs <;> rfl

theorem det_swap {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (r : Fin (n + 1)) :
    (M.submatrix (Equiv.swap 0 r) id).det = rowSign r * M.det := by
  rw [det_permute]
  unfold rowSign
  split_ifs with h
  · simp [h]
  · rw [Equiv.Perm.sign_swap (Ne.symm h)]
    simp

/-- The integer conditions checked at one stage. `e` is the previous pivot, `r` the pivot row
and `T` the next table. -/
structure Stage {n : ℕ} (e : ℤ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (r : Fin (n + 1))
    (T : Matrix (Fin n) (Fin n) ℤ) : Prop where
  prev_ne : e ≠ 0
  pivot_ne : M r 0 ≠ 0
  exact_div : ∀ i j, e * T i j = M r 0 * M (Equiv.swap 0 r i.succ) j.succ -
    M (Equiv.swap 0 r i.succ) 0 * M r j.succ

/-- The relation between the determinants of consecutive tables. -/
theorem Stage.pow_mul_det {n : ℕ} {e : ℤ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    {r : Fin (n + 1)} {T : Matrix (Fin n) (Fin n) ℤ} (h : Stage e M r T) :
    M r 0 ^ n * (rowSign r * M.det) = M r 0 * e ^ n * T.det := by
  have key := pivot_pow_mul_det (M.submatrix (Equiv.swap 0 r) id)
  have hT : (Matrix.of fun i j : Fin n =>
      M r 0 * M (Equiv.swap 0 r i.succ) j.succ -
        M (Equiv.swap 0 r i.succ) 0 * M r j.succ) = e • T := by
    ext i j
    exact (h.exact_div i j).symm
  simp only [submatrix_apply, Equiv.swap_apply_left, id_eq] at key
  rw [hT, det_smul, Fintype.card_fin, det_swap] at key
  rw [key, mul_assoc]

/-- A declared value `D` is the determinant of `M` once it satisfies the stage relation with
the determinant `D'` of the next table. -/
theorem Stage.det_eq {n : ℕ} {e : ℤ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    {r : Fin (n + 1)} {T : Matrix (Fin n) (Fin n) ℤ} (h : Stage e M r T) {D D' : ℤ}
    (hT : T.det = D') (hD : M r 0 ^ n * (rowSign r * D) = M r 0 * e ^ n * D') :
    M.det = D := by
  have h1 := h.pow_mul_det
  rw [hT, ← hD] at h1
  have h2 := mul_left_cancel₀ (pow_ne_zero n h.pivot_ne) h1
  linear_combination rowSign r * h2 + (D - M.det) * rowSign_mul_self r

/-! ### A full history -/

/-- A history of exact elimination ending with a `1 × 1` table. `Chain e M D` declares the
value `D` for the determinant of `M`, where `e` is the previous pivot. The tables and the
declared values may come from outside, since every condition is stated over `ℤ`. -/
inductive Chain : {n : ℕ} → ℤ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ → ℤ → Prop
  | one (e : ℤ) (M : Matrix (Fin 1) (Fin 1) ℤ) : Chain e M (M 0 0)
  | step {n : ℕ} {e : ℤ} {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ} (r : Fin (n + 2))
      {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} {D D' : ℤ} (h : Stage e M r T)
      (hT : Chain (M r 0) T D')
      (hD : M r 0 ^ (n + 1) * (rowSign r * D) = M r 0 * e ^ (n + 1) * D') : Chain e M D

/-- The declared value of a history is the determinant, proved backwards from the last table. -/
theorem Chain.det_eq {n : ℕ} {e : ℤ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} {D : ℤ}
    (h : Chain e M D) : M.det = D := by
  induction h with
  | one e M => exact det_fin_one M
  | step r h _ hD ih => exact h.det_eq ih hD

/-! ### The checker -/

/-- The square matrix of size `n` described by a list of rows. Missing entries are zero. -/
def table (n : ℕ) (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (rows.getD i []).getD j 0

/-- The first `n` entries of `(d * xs - c * ys) / e`. -/
def stepRow (d c e : ℤ) : ℕ → List ℤ → List ℤ → List ℤ
  | 0, _, _ => []
  | n + 1, xs, ys =>
    (d * xs.headD 0 - c * ys.headD 0) / e :: stepRow d c e n xs.tail ys.tail

/-- Check `e * ts = d * xs - c * ys` on the first `n` entries. -/
def exactRow (d c e : ℤ) : ℕ → List ℤ → List ℤ → List ℤ → Bool
  | 0, _, _, _ => true
  | n + 1, xs, ys, ts =>
    decide (e * ts.headD 0 = d * xs.headD 0 - c * ys.headD 0) &&
      exactRow d c e n xs.tail ys.tail ts.tail

/-- The next table. `top` is the pivot row without its pivot `d`, `m` the number of columns. -/
def stepRows (d e : ℤ) (top : List ℤ) (m : ℕ) : ℕ → List (List ℤ) → List (List ℤ)
  | 0, _ => []
  | k + 1, rows =>
    stepRow d ((rows.headD []).headD 0) e m (rows.headD []).tail top ::
      stepRows d e top m k rows.tail

/-- Check all rows of the next table. -/
def exactRows (d e : ℤ) (top : List ℤ) (m : ℕ) : ℕ → List (List ℤ) → List (List ℤ) → Bool
  | 0, _, _ => true
  | k + 1, rows, ts =>
    exactRow d ((rows.headD []).headD 0) e m (rows.headD []).tail top (ts.headD []) &&
      exactRows d e top m k rows.tail ts.tail

/-- The first row with a nonzero leading entry. Soundness does not depend on this choice. -/
def findPivot (rows : List (List ℤ)) : ℕ :=
  rows.findIdx fun row => !decide (row.headD 0 = 0)

/-- The rows below the pivot row after exchanging row `0` with row `r`. -/
def below (r : ℕ) (rows : List (List ℤ)) : List (List ℤ) :=
  (rows.set r (rows.headD [])).tail

/-- Eliminate a table of size `n + 1` with previous pivot `e`. The result is the last pivot
times the signs of the exchanges, or `none` if a check fails or no pivot is found. -/
def run : ℕ → ℤ → List (List ℤ) → Option ℤ
  | 0, _, rows => some ((rows.headD []).headD 0)
  | n + 1, e, rows =>
    let r := findPivot rows
    let top := rows.getD r []
    let d := top.headD 0
    let ts := stepRows d e top.tail (n + 1) (n + 1) (below r rows)
    if Nat.ble r (n + 1) && !decide (d = 0) &&
        exactRows d e top.tail (n + 1) (n + 1) (below r rows) ts then
      match run n d ts with
      | some D => some (if r = 0 then D else -D)
      | none => none
    else none

/-- The rows of a matrix as lists. -/
def rowsOf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn (A i)

/-- The determinant by exact elimination, with every division checked. The value `none` says
nothing about the determinant. It occurs in particular for singular matrices without a pivot. -/
def bareiss : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → Option ℤ
  | 0, _ => some 1
  | n + 1, A => run n 1 (rowsOf A)

/-! ### Soundness -/

theorem headD_eq_getD {α : Type*} (l : List α) (a : α) : l.headD a = l.getD 0 a := by
  cases l <;> rfl

theorem getD_tail {α : Type*} (l : List α) (a : α) (j : ℕ) :
    l.tail.getD j a = l.getD (j + 1) a := by
  cases l <;> simp

theorem table_rowsOf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : table n (rowsOf A) = A := by
  ext i j
  simp [table, rowsOf, List.getD]

theorem exactRow_spec {d c e : ℤ} : ∀ {n : ℕ} {xs ys ts : List ℤ},
    exactRow d c e n xs ys ts = true → ∀ j < n,
      e * ts.getD j 0 = d * xs.getD j 0 - c * ys.getD j 0
  | 0, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, xs, ys, ts, h, j, hj => by
    simp only [exactRow, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa only [headD_eq_getD] using h.1
    | succ j =>
      simpa only [getD_tail] using exactRow_spec h.2 j (Nat.lt_of_succ_lt_succ hj)

theorem exactRows_spec {d e : ℤ} {top : List ℤ} {m : ℕ} : ∀ {k : ℕ} {rows ts : List (List ℤ)},
    exactRows d e top m k rows ts = true → ∀ i < k, ∀ j < m,
      e * (ts.getD i []).getD j 0 =
        d * (rows.getD i []).getD (j + 1) 0 - (rows.getD i []).getD 0 0 * top.getD j 0
  | 0, _, _, _, i, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | k + 1, rows, ts, h, i, hi, j, hj => by
    simp only [exactRows, Bool.and_eq_true] at h
    cases i with
    | zero => simpa only [headD_eq_getD, getD_tail] using exactRow_spec h.1 j hj
    | succ i =>
      simpa only [getD_tail] using exactRows_spec h.2 i (Nat.lt_of_succ_lt_succ hi) j hj

/-- `below` lists the rows of the exchanged matrix from row `1` onwards. -/
theorem getD_below {n : ℕ} (rows : List (List ℤ)) (r : Fin (n + 1)) (hr : r.val < rows.length)
    (i : Fin n) :
    (below r rows).getD i [] = rows.getD (Equiv.swap 0 r i.succ : Fin (n + 1)) [] := by
  rw [below, getD_tail]
  by_cases h : i.succ = r
  · subst h
    rw [Equiv.swap_apply_right, headD_eq_getD]
    have hr' : i.val + 1 < rows.length := by simpa using hr
    simp [List.getD, hr']
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) h]
    have h' : r.val ≠ i.val + 1 := fun h0 => h (Fin.ext (by simpa using h0.symm))
    simp [List.getD, h']

/-- A successful run gives a history. The declared determinant of a table of size `n + 1` with
previous pivot `e` is `e ^ n` times the result. -/
theorem chain_of_run : ∀ {n : ℕ} {e : ℤ} {rows : List (List ℤ)} {D : ℤ}, e ≠ 0 →
    run n e rows = some D → Chain e (table (n + 1) rows) (e ^ n * D)
  | 0, e, rows, D, _, h => by
    have hD : table 1 rows 0 0 = D := by
      simp only [run, headD_eq_getD, Option.some.injEq] at h
      exact h
    rw [pow_zero, one_mul, ← hD]
    exact Chain.one e _
  | n + 1, e, rows, D, he, h => by
    simp only [run] at h
    split at h
    case isFalse => cases h
    case isTrue hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      obtain ⟨⟨hr, hd⟩, hx⟩ := hc
      split at h
      case h_2 => cases h
      case h_1 D₁ hrun =>
        have hr' : findPivot rows < n + 2 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hr)
        have hlen : findPivot rows < rows.length := by
          by_contra hlen
          apply hd
          simp [List.getD, List.getElem?_eq_none (not_lt.mp hlen)]
        have hpiv : table (n + 2) rows ⟨findPivot rows, hr'⟩ 0 =
            (rows.getD (findPivot rows) []).headD 0 := by
          rw [headD_eq_getD]
          rfl
        have hchain := chain_of_run hd hrun
        rw [← hpiv] at hchain
        refine Chain.step ⟨findPivot rows, hr'⟩ ⟨he, by rwa [hpiv], fun i j => ?_⟩ hchain ?_
        · have hij := exactRows_spec hx i i.isLt j j.isLt
          rw [getD_below rows ⟨findPivot rows, hr'⟩ hlen i, getD_tail, ← hpiv] at hij
          exact hij
        · have hsign : D = rowSign (⟨findPivot rows, hr'⟩ : Fin (n + 2)) * D₁ := by
            rw [← Option.some.inj h]
            simp only [rowSign, Fin.ext_iff, Fin.val_zero]
            split_ifs <;> simp
          rw [hsign]
          linear_combination (table (n + 2) rows ⟨findPivot rows, hr'⟩ 0 ^ (n + 1) *
            e ^ (n + 1) * D₁) * rowSign_mul_self (⟨findPivot rows, hr'⟩ : Fin (n + 2))

/-- The checker returns the exact determinant, including its sign. -/
theorem det_of_bareiss {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {D : ℤ}
    (h : bareiss A = some D) : A.det = D := by
  cases n with
  | zero => rw [det_fin_zero]; exact Option.some.inj h
  | succ n =>
    have hc := (chain_of_run one_ne_zero h).det_eq
    rwa [one_pow, one_mul, table_rowsOf] at hc

/-- The exact determinant after mapping to a commutative ring. -/
theorem det_map_of_bareiss (K : Type*) [CommRing K] {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {D : ℤ} (h : bareiss A = some D) : (A.map (Int.cast : ℤ → K)).det = (D : K) := by
  rw [← det_of_bareiss h]
  exact ((Int.castRingHom K).map_det A).symm

/-- The same for a matrix with any finite index type, numbered by an equivalence. The rows
and columns use the same numbering, so no sign appears. -/
theorem det_of_bareiss_reindex {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (f : Fin n ≃ ι) {A : Matrix ι ι ℤ} {D : ℤ} (h : bareiss (A.submatrix f f) = some D) :
    A.det = D := by
  rw [← det_submatrix_equiv_self f A]
  exact det_of_bareiss h

/-! ### Small cases -/

section Example

/-- No exchange, a negative value and a division by a pivot other than `1`. -/
example : (!![2, 1, 3; 4, -1, 5; -2, 7, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = -8 :=
  det_of_bareiss (by decide +kernel)

/-- An exchange at the first stage. -/
example : (!![0, 2; 3, 5] : Matrix (Fin 2) (Fin 2) ℤ).det = -6 :=
  det_of_bareiss (by decide +kernel)

/-- An exchange at the second stage only, with previous pivot `2`. -/
example : (!![2, 1, 3; 4, 2, 5; -2, 7, 1] : Matrix (Fin 3) (Fin 3) ℤ).det = 16 :=
  det_of_bareiss (by decide +kernel)

/-- Exchanges at two stages. The signs cancel. -/
example : (!![0, 0, 2; 3, 1, 4; 0, 5, 6] : Matrix (Fin 3) (Fin 3) ℤ).det = 30 :=
  det_of_bareiss (by decide +kernel)

/-- A singular matrix is not certified. -/
example : bareiss (!![0, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) = none := by decide +kernel

/-- An inexact quotient is rejected. -/
example : exactRow 3 1 2 1 [1] [0] (stepRow 3 1 2 1 [1] [0]) = false := by decide +kernel

/-- A history with an outside table. The declared value of the first table is not a pivot. -/
example : Chain 2 (!![0, 2; 3, 5] : Matrix (Fin 2) (Fin 2) ℤ) (-6) :=
  Chain.step 1 (T := !![3]) (D' := 3)
    ⟨by decide, by decide, by decide⟩ (Chain.one _ _) (by decide)

end Example

end ExactDet

end Unlabeled
