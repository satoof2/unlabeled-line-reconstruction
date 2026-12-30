module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cubic minors of a pencil of matrices (Section 5, Lemma 8 (B) for eight lines)

For two matrices `M, N` the minors of order three of `a M + b N` are binary cubic forms in `(a, b)`.
Four of them have a coefficient matrix `C = coeffs M N r c` with respect to
`a³, a² b, a b², b³`. Their values in the directions `(1,0), (1,1), (1,-1), (0,1)` form the table
`G = table M N r c`, and `G = C Q` for the integer matrix `Q = monomialTable` of determinant `2`.

If `G` is invertible then so is `C`. Hence the four minors span all binary cubic forms, they have
no common zero except `(0, 0)`, and `a M + b N` has rank at least three in every nonzero direction.
The regularity of `G` is a hypothesis. It is not enough that the four matrices
at the sampled directions have rank three.

The selections `r : Fin 4 → Fin 3 → m` and `c : Fin 3 → n` are arbitrary. The appendix uses
`rows, cols` for matrices of size `5 × 11`, numbered from zero.
-/

@[expose] public section

namespace Unlabeled.CubicPencil

open Matrix

variable {R S m n : Type*} [CommRing R] [CommRing S]

/-! ### The expansion -/

/-- The cubic monomials `a³, a² b, a b², b³`. -/
def monomials (a b : R) : Fin 4 → R := ![a ^ 3, a ^ 2 * b, a * b ^ 2, b ^ 3]

/-- The coefficients of `det (a A + b B)`. The entry `k` collects the determinants with `k` columns
from `B` and the others from `A`. -/
def coeffRow (A B : Matrix (Fin 3) (Fin 3) R) : Fin 4 → R :=
  ![A.det, ∑ j, (A.updateCol j (B.col j)).det, ∑ j, (B.updateCol j (A.col j)).det, B.det]

theorem det_pencil (A B : Matrix (Fin 3) (Fin 3) R) (a b : R) :
    (a • A + b • B).det = coeffRow A B ⬝ᵥ monomials a b := by
  simp [coeffRow, monomials, dotProduct, Fin.sum_univ_succ, det_fin_three, updateCol_apply]
  ring

/-- The four selected minors of `a M + b N`. -/
def minors (M N : Matrix m n R) (r : Fin 4 → Fin 3 → m) (c : Fin 3 → n) (a b : R) : Fin 4 → R :=
  fun i => ((a • M + b • N).submatrix (r i) c).det

/-- The coefficient matrix of the four selected minors. -/
def coeffs (M N : Matrix m n R) (r : Fin 4 → Fin 3 → m) (c : Fin 3 → n) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i => coeffRow (M.submatrix (r i) c) (N.submatrix (r i) c)

/-- The minors are the coefficient matrix times the vector of monomials. -/
theorem minors_eq (M N : Matrix m n R) (r : Fin 4 → Fin 3 → m) (c : Fin 3 → n) (a b : R) :
    minors M N r c a b = coeffs M N r c *ᵥ monomials a b := by
  funext i
  exact det_pencil (M.submatrix (r i) c) (N.submatrix (r i) c) a b

/-! ### The table of values -/

/-- First coordinates of the directions `(1,0), (1,1), (1,-1), (0,1)`. -/
def dirA (R : Type*) [CommRing R] : Fin 4 → R := ![1, 1, 1, 0]

/-- Second coordinates of the directions `(1,0), (1,1), (1,-1), (0,1)`. -/
def dirB (R : Type*) [CommRing R] : Fin 4 → R := ![0, 1, -1, 1]

/-- The table `G`. The entry `(i, k)` is the minor `i` in the direction `k`. -/
def table (M N : Matrix m n R) (r : Fin 4 → Fin 3 → m) (c : Fin 3 → n) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i k => minors M N r c (dirA R k) (dirB R k) i

/-- The matrix `Q` of values of the monomials in the four directions. -/
def monomialTable (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun j k => monomials (dirA R k) (dirB R k) j

theorem monomialTable_eq :
    monomialTable R = !![1, 1, 1, 0; 0, 1, -1, 0; 0, 1, 1, 0; 0, 1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [monomialTable, monomials, dirA, dirB]

theorem det_monomialTable : (monomialTable R).det = 2 := by
  rw [monomialTable_eq, det_succ_column_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
  norm_num

theorem table_eq_mul (M N : Matrix m n R) (r : Fin 4 → Fin 3 → m) (c : Fin 3 → n) :
    table M N r c = coeffs M N r c * monomialTable R := by
  ext i k
  exact congrFun (minors_eq M N r c (dirA R k) (dirB R k)) i

theorem det_table (M N : Matrix m n R) (r : Fin 4 → Fin 3 → m) (c : Fin 3 → n) :
    (table M N r c).det = (coeffs M N r c).det * 2 := by
  rw [table_eq_mul, det_mul, det_monomialTable]

variable {M N : Matrix m n R} {r : Fin 4 → Fin 3 → m} {c : Fin 3 → n}

theorem coeffs_det_ne_zero (h : (table M N r c).det ≠ 0) : (coeffs M N r c).det ≠ 0 := by
  rw [det_table] at h
  exact left_ne_zero_of_mul h

theorem isUnit_coeffs_det (h : IsUnit (table M N r c).det) : IsUnit (coeffs M N r c).det := by
  rw [det_table] at h
  exact isUnit_of_mul_isUnit_left h

/-- Every combination of the monomials is a combination of the four minors, with weights that do
not depend on the direction. -/
theorem exists_weights (h : IsUnit (table M N r c).det) (p : Fin 4 → R) :
    ∃ w : Fin 4 → R, ∀ a b, w ⬝ᵥ minors M N r c a b = p ⬝ᵥ monomials a b := by
  refine ⟨p ᵥ* (coeffs M N r c)⁻¹, fun a b => ?_⟩
  rw [minors_eq, dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ (isUnit_coeffs_det h),
    vecMul_one]

/-! ### All nonzero directions -/

section Domain

variable [IsDomain R]

/-- The four minors have no common zero except `(0, 0)`. -/
theorem minors_eq_zero_iff (h : (table M N r c).det ≠ 0) {a b : R} :
    minors M N r c a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h0
    rw [minors_eq] at h0
    have hm := eq_zero_of_mulVec_eq_zero (coeffs_det_ne_zero h) h0
    have ha : a ^ 3 = 0 := congrFun hm 0
    have hb : b ^ 3 = 0 := congrFun hm 3
    exact ⟨eq_zero_of_pow_eq_zero ha, eq_zero_of_pow_eq_zero hb⟩
  · rintro ⟨rfl, rfl⟩
    rw [minors_eq]
    have : monomials (0 : R) 0 = 0 := by
      ext j
      fin_cases j <;> simp [monomials]
    rw [this, mulVec_zero]

theorem exists_minor_ne_zero (h : (table M N r c).det ≠ 0) {a b : R} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ i, ((a • M + b • N).submatrix (r i) c).det ≠ 0 := by
  by_contra! h0
  have := (minors_eq_zero_iff h).mp (funext h0)
  tauto

/-- The pencil has rank at least three in every nonzero direction. -/
theorem three_le_rank [Fintype n] (h : (table M N r c).det ≠ 0) {a b : R} (hab : a ≠ 0 ∨ b ≠ 0) :
    3 ≤ (a • M + b • N).rank := by
  obtain ⟨i, hi⟩ := exists_minor_ne_zero h hab
  have h3 := rank_of_det_ne_zero hi
  rw [Fintype.card_fin] at h3
  exact h3 ▸ rank_submatrix_le _ (r i) c

end Domain

/-! ### Binary cubic forms -/

theorem map_monomials (f : R →+* S) (a b : R) (j : Fin 4) :
    f (monomials a b j) = monomials (f a) (f b) j := by
  fin_cases j <;> simp [monomials]

theorem coeffs_map (f : R →+* S) (M N : Matrix m n R) (r : Fin 4 → Fin 3 → m) (c : Fin 3 → n) :
    coeffs (M.map f) (N.map f) r c = (coeffs M N r c).map f := by
  ext i j
  fin_cases j <;>
    simp [coeffs, coeffRow, Fin.sum_univ_succ, det_fin_three, updateCol_apply]

/-- The four minors of `X₀ M + X₁ N` as polynomials in two variables. -/
noncomputable def forms (M N : Matrix m n R) (r : Fin 4 → Fin 3 → m) (c : Fin 3 → n) :
    Fin 4 → MvPolynomial (Fin 2) R :=
  minors (M.map MvPolynomial.C) (N.map MvPolynomial.C) r c (MvPolynomial.X 0) (MvPolynomial.X 1)

theorem forms_eq (M N : Matrix m n R) (r : Fin 4 → Fin 3 → m) (c : Fin 3 → n) (i : Fin 4) :
    forms M N r c i = ∑ j, MvPolynomial.C (coeffs M N r c i j) *
      monomials (MvPolynomial.X 0) (MvPolynomial.X 1) j := by
  rw [forms, minors_eq, coeffs_map]
  rfl

theorem eval_forms (M N : Matrix m n R) (r : Fin 4 → Fin 3 → m) (c : Fin 3 → n) (x : Fin 2 → R)
    (i : Fin 4) : MvPolynomial.eval x (forms M N r c i) = minors M N r c (x 0) (x 1) i := by
  rw [forms_eq, minors_eq, map_sum]
  change _ = ∑ j, coeffs M N r c i j * monomials (x 0) (x 1) j
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.eval_C, map_monomials, MvPolynomial.eval_X, MvPolynomial.eval_X]

theorem isHomogeneous_monomials (j : Fin 4) :
    (monomials (MvPolynomial.X 0) (MvPolynomial.X 1) j : MvPolynomial (Fin 2) R).IsHomogeneous
      3 := by
  have h (k l : ℕ) : (MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ l :
      MvPolynomial (Fin 2) R).IsHomogeneous (k + l) :=
    (MvPolynomial.isHomogeneous_X_pow 0 k).mul (MvPolynomial.isHomogeneous_X_pow 1 l)
  fin_cases j
  · simpa [monomials] using h 3 0
  · simpa [monomials] using h 2 1
  · simpa [monomials] using h 1 2
  · simpa [monomials] using h 0 3

theorem isHomogeneous_forms (M N : Matrix m n R) (r : Fin 4 → Fin 3 → m) (c : Fin 3 → n)
    (i : Fin 4) : (forms M N r c i).IsHomogeneous 3 := by
  rw [forms_eq]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_monomials j).C_mul _

/-- The four monomials span the binary cubic forms. -/
theorem span_monomials :
    Submodule.span R (Set.range
      (monomials (MvPolynomial.X 0) (MvPolynomial.X 1) : Fin 4 → MvPolynomial (Fin 2) R)) =
      MvPolynomial.homogeneousSubmodule (Fin 2) R 3 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact isHomogeneous_monomials j
  · intro p hp
    rw [← MvPolynomial.support_sum_monomial_coeff p]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdeg : d.degree = 3 := by
      by_contra hne
      exact MvPolynomial.mem_support_iff.mp hd
        (((MvPolynomial.mem_homogeneousSubmodule 3 p).mp hp).coeff_eq_zero hne)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
      ← MvPolynomial.smul_eq_C_mul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have h1 : d 1 = 3 - d 0 := by omega
    have h0 : d 0 ≤ 3 := by omega
    rw [h1]
    generalize d 0 = e at h0
    interval_cases e
    · exact ⟨3, by simp [monomials]⟩
    · exact ⟨2, by simp [monomials]⟩
    · exact ⟨1, by simp [monomials]⟩
    · exact ⟨0, by simp [monomials]⟩

/-- The four minors span the binary cubic forms. -/
theorem span_forms (h : IsUnit (table M N r c).det) :
    Submodule.span R (Set.range (forms M N r c)) =
      MvPolynomial.homogeneousSubmodule (Fin 2) R 3 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact isHomogeneous_forms M N r c i
  · rw [← span_monomials, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hinv := nonsing_inv_mul _ (isUnit_coeffs_det h)
    have hj : monomials (MvPolynomial.X 0) (MvPolynomial.X 1) j =
        ∑ i, (coeffs M N r c)⁻¹ j i • forms M N r c i := by
      simp_rw [forms_eq, Finset.smul_sum, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hinv, Matrix.one_apply]
      simp
    rw [hj]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The four minors are linearly independent forms. -/
theorem linearIndependent_forms [IsDomain R] (h : (table M N r c).det ≠ 0) :
    LinearIndependent R (forms M N r c) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  refine congrFun (eq_zero_of_vecMul_eq_zero h (funext fun k => ?_))
  have hk := congrArg (MvPolynomial.eval ![dirA R k, dirB R k]) hw
  simpa [MvPolynomial.smul_eval, eval_forms, vecMul, dotProduct, table] using hk

/-! ### The selection of the appendix -/

/-- The row triples `012, 013, 014, 023`. -/
def rows : Fin 4 → Fin 3 → Fin 5 := ![![0, 1, 2], ![0, 1, 3], ![0, 1, 4], ![0, 2, 3]]

/-- The columns `0, 4, 8`. -/
def cols : Fin 3 → Fin 11 := ![0, 4, 8]

section Appendix

variable {K : Type*} [Field K] {M N : Matrix (Fin 5) (Fin 11) K}

theorem appendix_span (h : (table M N rows cols).det ≠ 0) :
    Submodule.span K (Set.range (forms M N rows cols)) =
      MvPolynomial.homogeneousSubmodule (Fin 2) K 3 :=
  span_forms (isUnit_iff_ne_zero.mpr h)

/-- The form of the statement used in test (B) for eight lines. -/
theorem appendix_three_le_rank (h : (table M N rows cols).det ≠ 0) (a b : K)
    (hab : a ≠ 0 ∨ b ≠ 0) : 3 ≤ (a • M + b • N).rank :=
  three_le_rank h hab

end Appendix

end Unlabeled.CubicPencil
