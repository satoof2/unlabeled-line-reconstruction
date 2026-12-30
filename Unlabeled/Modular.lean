module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum.Prime

/-!
# Transfer of nonzero minors from a finite field to characteristic zero

An integer matrix whose determinant is nonzero modulo `p` has nonzero determinant over the
integers, hence over every commutative ring of characteristic zero. For a rectangular matrix
a selected square minor gives a lower bound for the rank.

Only nonvanishing is transferred. A determinant that vanishes modulo `p` may be nonzero, and
solutions of a congruence are not lifted here.

Selections are functions `r : ι → m` and `c : ι → n`. Row `i` of the minor is row `r i` of the
matrix and column `j` is column `c j`, so the order of selection is part of the data.
-/

namespace Unlabeled

namespace Modular

variable {ι m n : Type*}

/-- The modulus shared by the six, seven and eight line certificates. -/
public abbrev certPrime : ℕ := 1000003

public theorem prime_certPrime : Nat.Prime certPrime := by
  norm_num

public instance fact_prime_certPrime : Fact (Nat.Prime certPrime) := ⟨prime_certPrime⟩

section Square

variable [Fintype ι] [DecidableEq ι]

/-- A determinant that is nonzero modulo `p` is nonzero over the integers. Primality of `p` is
not needed. -/
public theorem det_ne_zero_of_zmod (p : ℕ) {A : Matrix ι ι ℤ}
    (h : (A.map (Int.cast : ℤ → ZMod p)).det ≠ 0) : A.det ≠ 0 := by
  intro h0
  apply h
  have hdet := (Int.castRingHom (ZMod p)).map_det A
  rw [h0, map_zero] at hdet
  exact hdet.symm

/-- An integer matrix with nonzero determinant keeps it in characteristic zero. -/
public theorem det_map_ne_zero (K : Type*) [CommRing K] [CharZero K] {A : Matrix ι ι ℤ}
    (h : A.det ≠ 0) : (A.map (Int.cast : ℤ → K)).det ≠ 0 := by
  have hdet : ((A.det : ℤ) : K) = (A.map (Int.cast : ℤ → K)).det :=
    (Int.castRingHom K).map_det A
  rw [← hdet]
  exact Int.cast_ne_zero.mpr h

/-- Transfer of a nonzero determinant from `ZMod p` to characteristic zero. -/
public theorem det_map_ne_zero_of_zmod (p : ℕ) (K : Type*) [CommRing K] [CharZero K]
    {A : Matrix ι ι ℤ} (h : (A.map (Int.cast : ℤ → ZMod p)).det ≠ 0) :
    (A.map (Int.cast : ℤ → K)).det ≠ 0 :=
  det_map_ne_zero K (det_ne_zero_of_zmod p h)

/-- A right inverse over `ZMod p` certifies a nonzero determinant modulo `p`. -/
public theorem det_zmod_ne_zero_of_mul_eq_one (p : ℕ) [Fact p.Prime] {A : Matrix ι ι ℤ}
    {B : Matrix ι ι (ZMod p)} (h : A.map (Int.cast : ℤ → ZMod p) * B = 1) :
    (A.map (Int.cast : ℤ → ZMod p)).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse h

/-- An integer candidate `B` with `A * B ≡ 1` entrywise modulo `p` certifies a nonzero
determinant modulo `p`. The hypothesis involves integer arithmetic only. -/
public theorem det_zmod_ne_zero_of_modEq_one (p : ℕ) [Fact p.Prime] {A B : Matrix ι ι ℤ}
    (h : ∀ i j, (A * B) i j ≡ (1 : Matrix ι ι ℤ) i j [ZMOD p]) :
    (A.map (Int.cast : ℤ → ZMod p)).det ≠ 0 := by
  apply det_zmod_ne_zero_of_mul_eq_one p (B := B.map (Int.cast : ℤ → ZMod p))
  have hmul : (A * B).map (Int.cast : ℤ → ZMod p) =
      A.map (Int.cast : ℤ → ZMod p) * B.map (Int.cast : ℤ → ZMod p) :=
    Matrix.map_mul (f := Int.castRingHom (ZMod p))
  rw [← hmul]
  ext i j
  rw [Matrix.map_apply, (ZMod.intCast_eq_intCast_iff _ _ p).mpr (h i j)]
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact Int.cast_one
  · exact Int.cast_zero

/-- A right inverse over `ZMod p` gives a nonzero determinant in characteristic zero. -/
public theorem det_map_ne_zero_of_mul_eq_one (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    [CharZero K] {A : Matrix ι ι ℤ} {B : Matrix ι ι (ZMod p)}
    (h : A.map (Int.cast : ℤ → ZMod p) * B = 1) : (A.map (Int.cast : ℤ → K)).det ≠ 0 :=
  det_map_ne_zero_of_zmod p K (det_zmod_ne_zero_of_mul_eq_one p h)

/-- An integer right inverse modulo `p` gives a nonzero determinant in characteristic zero. -/
public theorem det_map_ne_zero_of_modEq_one (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    [CharZero K] {A B : Matrix ι ι ℤ}
    (h : ∀ i j, (A * B) i j ≡ (1 : Matrix ι ι ℤ) i j [ZMOD p]) :
    (A.map (Int.cast : ℤ → K)).det ≠ 0 :=
  det_map_ne_zero_of_zmod p K (det_zmod_ne_zero_of_modEq_one p h)

end Square

section Rank

variable [Fintype n] [Fintype ι]

/-- A nonzero square minor bounds the rank from below. -/
public theorem card_le_rank_of_minor {K : Type*} [CommRing K] [IsDomain K] [DecidableEq ι]
    (A : Matrix m n K) (r : ι → m) (c : ι → n) (h : (A.submatrix r c).det ≠ 0) :
    Fintype.card ι ≤ A.rank := by
  rw [← Matrix.rank_of_det_ne_zero h]
  exact A.rank_submatrix_le r c

/-- A minor that is nonzero modulo `p` bounds the rank in characteristic zero from below. -/
public theorem card_le_rank_of_zmod (p : ℕ) (K : Type*) [CommRing K] [IsDomain K] [CharZero K]
    [DecidableEq ι] (A : Matrix m n ℤ) (r : ι → m) (c : ι → n)
    (h : ((A.submatrix r c).map (Int.cast : ℤ → ZMod p)).det ≠ 0) :
    Fintype.card ι ≤ (A.map (Int.cast : ℤ → K)).rank :=
  card_le_rank_of_minor _ r c (det_map_ne_zero_of_zmod p K h)

/-- The rank bound with the minor certified by an integer right inverse modulo `p`. -/
public theorem card_le_rank_of_modEq_one (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K]
    [IsDomain K] [CharZero K] [DecidableEq ι] (A : Matrix m n ℤ) (r : ι → m) (c : ι → n)
    (B : Matrix ι ι ℤ)
    (h : ∀ i j, (A.submatrix r c * B) i j ≡ (1 : Matrix ι ι ℤ) i j [ZMOD p]) :
    Fintype.card ι ≤ (A.map (Int.cast : ℤ → K)).rank :=
  card_le_rank_of_zmod p K A r c (det_zmod_ne_zero_of_modEq_one p h)

/-- A minor using as many rows as the matrix has, nonzero modulo `p`, gives full row rank. -/
public theorem rank_eq_card_rows_of_zmod (p : ℕ) (K : Type*) [CommRing K] [IsDomain K]
    [CharZero K] [DecidableEq ι] [Fintype m] (A : Matrix m n ℤ) (r : ι → m) (c : ι → n)
    (hcard : Fintype.card ι = Fintype.card m)
    (h : ((A.submatrix r c).map (Int.cast : ℤ → ZMod p)).det ≠ 0) :
    (A.map (Int.cast : ℤ → K)).rank = Fintype.card m :=
  (Matrix.rank_le_card_height _).antisymm (hcard ▸ card_le_rank_of_zmod p K A r c h)

/-- A minor using as many columns as the matrix has, nonzero modulo `p`, gives full column
rank. -/
public theorem rank_eq_card_cols_of_zmod (p : ℕ) (K : Type*) [CommRing K] [IsDomain K]
    [CharZero K] [DecidableEq ι] (A : Matrix m n ℤ) (r : ι → m) (c : ι → n)
    (hcard : Fintype.card ι = Fintype.card n)
    (h : ((A.submatrix r c).map (Int.cast : ℤ → ZMod p)).det ≠ 0) :
    (A.map (Int.cast : ℤ → K)).rank = Fintype.card n :=
  (Matrix.rank_le_card_width _).antisymm (hcard ▸ card_le_rank_of_zmod p K A r c h)

end Rank

/-! ### Clearing denominators

Here `N` is the integer matrix obtained from `A` by multiplying row `i` by `d i`.
Nonvanishing passes from `N` to `A` for arbitrary `d`. The converse needs every `d i` to be
nonzero. -/

section Scaling

variable {K : Type*} [CommRing K]

/-- Scaling the rows by `d` multiplies the determinant by the product of the `d i`. -/
public theorem det_scaled [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K} {N : Matrix ι ι ℤ}
    {d : ι → K} (hN : ∀ i j, (N i j : K) = d i * A i j) :
    (N.map (Int.cast : ℤ → K)).det = (∏ i, d i) * A.det := by
  have h : N.map (Int.cast : ℤ → K) = Matrix.diagonal d * A := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.map_apply, hN]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]

/-- From the scaled matrix to the original one. No condition on `d` is needed. -/
public theorem det_ne_zero_of_scaled [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K}
    {N : Matrix ι ι ℤ} {d : ι → K} (hN : ∀ i j, (N i j : K) = d i * A i j)
    (h : (N.map (Int.cast : ℤ → K)).det ≠ 0) : A.det ≠ 0 := by
  rw [det_scaled hN] at h
  exact right_ne_zero_of_mul h

/-- With nonzero row factors the two determinants vanish together. -/
public theorem det_scaled_ne_zero_iff [IsDomain K] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} {N : Matrix ι ι ℤ} {d : ι → K}
    (hN : ∀ i j, (N i j : K) = d i * A i j) (hd : ∀ i, d i ≠ 0) :
    (N.map (Int.cast : ℤ → K)).det ≠ 0 ↔ A.det ≠ 0 := by
  rw [det_scaled hN]
  exact mul_ne_zero_iff_left (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)

/-- A determinant with denominators cleared, checked modulo `p`. -/
public theorem det_ne_zero_of_scaled_zmod (p : ℕ) [CharZero K] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} {N : Matrix ι ι ℤ} {d : ι → K}
    (hN : ∀ i j, (N i j : K) = d i * A i j)
    (h : (N.map (Int.cast : ℤ → ZMod p)).det ≠ 0) : A.det ≠ 0 :=
  det_ne_zero_of_scaled hN (det_map_ne_zero_of_zmod p K h)

/-- The rank bound with denominators cleared. The factors `d` may vanish on unselected rows. -/
public theorem card_le_rank_of_scaled_zmod (p : ℕ) [IsDomain K] [CharZero K] [Fintype n]
    [Fintype ι] [DecidableEq ι] {A : Matrix m n K} {N : Matrix m n ℤ} {d : m → K}
    (hN : ∀ i j, (N i j : K) = d i * A i j) (r : ι → m) (c : ι → n)
    (h : ((N.submatrix r c).map (Int.cast : ℤ → ZMod p)).det ≠ 0) :
    Fintype.card ι ≤ A.rank :=
  card_le_rank_of_minor A r c
    (det_ne_zero_of_scaled_zmod p (d := d ∘ r) (fun i j => hN (r i) (c j)) h)

end Scaling

/-! ### Selection order on a small matrix -/

section Example

private def sample : Matrix (Fin 3) (Fin 4) ℤ := !![1, 2, 3, 4; 5, 6, 7, 8; 9, 10, 11, 13]

/-- Rows 2, 0 and columns 3, 1, in this order. -/
private theorem sample_minor : sample.submatrix ![2, 0] ![3, 1] = !![13, 10; 4, 2] := by
  decide

example : (sample.submatrix ![2, 0] ![3, 1]).det = -14 := by
  rw [sample_minor, Matrix.det_fin_two_of]
  norm_num

/-- Exchanging the two selected rows changes the sign. -/
example : (sample.submatrix ![0, 2] ![3, 1]).det = 14 := by
  have h : sample.submatrix ![0, 2] ![3, 1] = !![4, 2; 13, 10] := by decide
  rw [h, Matrix.det_fin_two_of]
  norm_num

/-- Exchanging the two selected columns changes the sign. -/
example : (sample.submatrix ![2, 0] ![1, 3]).det = 14 := by
  have h : sample.submatrix ![2, 0] ![1, 3] = !![10, 13; 2, 4] := by decide
  rw [h, Matrix.det_fin_two_of]
  norm_num

/-- The integer inverse candidate has rows and columns in the selected order. -/
example : 2 ≤ (sample.map (Int.cast : ℤ → ℚ)).rank := by
  simpa using card_le_rank_of_modEq_one (ι := Fin 2) certPrime ℚ sample ![2, 0] ![3, 1]
    !![285715, 571431; 428573, 357143]
    (by simp only [Int.ModEq]; decide)

end Example

end Modular

end Unlabeled
