module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Unlabeled.Modular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elimination certificates modulo `p`

A kernel-computable check for the determinant of a square matrix over `ZMod p`. A row is
stored as one natural number in base `B`, lowest column first, so a row operation is one
multiplication and one addition of naturals. The digits are reduced only when a row becomes
the pivot row, and a bound on `B` excludes carries.

The certificate `us` lists, for each stage, the reduced row from its pivot column onwards and
the inverse of its pivot. It is a witness only. Every entry is recomputed from the rows, and
the rows themselves are packed from the integer matrix by `packRow`.

Row `i` of the reordered matrix `A.submatrix σ τ` is row `σ i` of `A`, and column `j` is
column `τ j`. Both signs enter the value of the determinant.
-/

@[expose] public section

namespace Unlabeled

namespace Elimination

open Matrix

/-! ### Packed rows -/

section Packed

/-- The base `B` digit of `v` at position `j`. -/
def dig (B : ℕ) : ℕ → ℕ → ℕ
  | v, 0 => v % B
  | v, j + 1 => dig B (v / B) j

/-- Pack a list of digits, lowest position first. -/
def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + B * pack B l

/-- Reduce the first `m` digits modulo `p` and drop the others. -/
def redRow (p B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, v => v % B % p + B * redRow p B m (v / B)

/-- Check row `i` of an `m`-column system. The certificate contains each reduced row from
its pivot column onwards, with the inverse of its pivot. -/
def rowCheck (p B : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → ℕ → Bool
  | _, _, [], _ => false
  | 0, m, (u, q) :: _, v => Nat.beq (redRow p B m v) u && Nat.beq (u % B * q % p) 1
  | i + 1, m, (u, q) :: us, v =>
    rowCheck p B i (m - 1) us ((v + (p - v % B * q % p) * u) / B)

/-- The product of the first `n` pivots in a certificate. -/
def pivotProduct (p B : ℕ) : ℕ → List (ℕ × ℕ) → ZMod p
  | 0, _ => 1
  | _ + 1, [] => 1
  | n + 1, (u, _) :: us => ((u % B : ℕ) : ZMod p) * pivotProduct p B n us

/-- The matrix over `ZMod p` described by packed rows. -/
def packedMatrix (p B n : ℕ) (rows : ℕ → ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j => (dig B (rows i) j : ZMod p)

/-- The representative of an integer in `0, ..., p - 1`. -/
def residue (p : ℕ) (a : ℤ) : ℕ := (a % (p : ℤ)).toNat

/-- Row `i` of an integer matrix, reduced modulo `p` and packed in base `B`. -/
def packRow {ι : Type*} (p B : ℕ) {n : ℕ} (A : Matrix ι (Fin n) ℤ) (i : ι) : ℕ :=
  pack B (List.ofFn fun j => residue p (A i j))

theorem dig_pack {B : ℕ} (hB : 0 < B) : ∀ (l : List ℕ), (∀ a ∈ l, a < B) → ∀ j,
    dig B (pack B l) j = l.getD j 0
  | [], _, j => by
    have h : ∀ j, dig B 0 j = 0 := fun j => by
      induction j with
      | zero => simp [dig]
      | succ j ih => simpa [dig] using ih
    simpa [pack] using h j
  | a :: l, h, 0 => by
    simp [pack, dig, Nat.mod_eq_of_lt (h a List.mem_cons_self)]
  | a :: l, h, j + 1 => by
    have ha := h a List.mem_cons_self
    have hd : (a + B * pack B l) / B = pack B l := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha, zero_add]
    simpa [pack, dig, hd] using dig_pack hB l (fun b hb => h b (List.mem_cons_of_mem _ hb)) j

theorem residue_lt {p : ℕ} (hp : 0 < p) (a : ℤ) : residue p a < p := by
  have h0 : (0 : ℤ) < p := by exact_mod_cast hp
  have h1 := Int.emod_nonneg a h0.ne'
  have h2 := Int.emod_lt_of_pos a h0
  unfold residue
  omega

theorem residue_cast {p : ℕ} (hp : 0 < p) (a : ℤ) : (residue p a : ZMod p) = (a : ZMod p) := by
  have h0 : (0 : ℤ) < p := by exact_mod_cast hp
  have h : ((residue p a : ℕ) : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a h0.ne')
  rw [← Int.cast_natCast, h, ZMod.intCast_mod]

/-- The digits of a packed row are the residues of the entries. -/
theorem dig_packRow {ι : Type*} {p B n : ℕ} (hp : 0 < p) (hpB : p ≤ B)
    (A : Matrix ι (Fin n) ℤ) (i : ι) (j : Fin n) :
    dig B (packRow p B A i) j = residue p (A i j) := by
  rw [packRow, dig_pack (hp.trans_le hpB)]
  · simp [List.getD]
  · intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact (residue_lt hp _).trans_le hpB

/-- Digits are linear as long as no digit overflows. -/
theorem dig_add_mul {B : ℕ} (hB : 0 < B) (c : ℕ) : ∀ (j v u : ℕ),
    (∀ k ≤ j, dig B v k + c * dig B u k < B) →
    dig B (v + c * u) j = dig B v j + c * dig B u j := by
  have key : ∀ v u : ℕ, v % B + c * (u % B) < B →
      (v + c * u) % B = v % B + c * (u % B) ∧ (v + c * u) / B = v / B + c * (u / B) := by
    intro v u h
    have e : v + c * u = (v % B + c * (u % B)) + B * (v / B + c * (u / B)) := by
      conv_lhs => rw [← Nat.mod_add_div v B, ← Nat.mod_add_div u B]
      ring
    rw [e]
    exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h],
      by rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h, zero_add]⟩
  intro j
  induction j with
  | zero => intro v u h; exact (key v u (h 0 le_rfl)).1
  | succ j ih =>
    intro v u h
    simp only [dig]
    rw [(key v u (h 0 (Nat.zero_le _))).2]
    exact ih _ _ fun k hk => h (k + 1) (Nat.succ_le_succ hk)

theorem dig_redRow {p B : ℕ} (hp : 0 < p) (hpB : p ≤ B) : ∀ (m j v : ℕ), j < m →
    dig B (redRow p B m v) j = dig B v j % p
  | m + 1, j, v, hj => by
    have hB := hp.trans_le hpB
    have hlt : v % B % p < B := (Nat.mod_lt _ hp).trans_le hpB
    cases j with
    | zero => simp [redRow, dig, Nat.mod_eq_of_lt hlt]
    | succ j =>
      have hd : (v % B % p + B * redRow p B m (v / B)) / B = redRow p B m (v / B) := by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hlt, zero_add]
      simp only [redRow, dig, hd]
      exact dig_redRow hp hpB m j (v / B) (Nat.lt_of_succ_lt_succ hj)

end Packed

/-! ### Determinants over a commutative ring -/

section General

variable {R : Type*} [CommRing R]

/-- One step of elimination with an explicit inverse `q` of the pivot. -/
theorem det_eq_pivot_mul {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (q : R)
    (hq : M 0 0 * q = 1) :
    M.det = M 0 0 * (Matrix.of fun i j : Fin n =>
      M i.succ j.succ - M i.succ 0 * q * M 0 j.succ).det := by
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => M i j - (Fin.cases 0 (fun r => M r.succ 0 * q) i : R) * M 0 j
  have hN : M.det = N.det := by
    refine det_eq_of_forall_row_eq_smul_add_const
      (fun i => (Fin.cases 0 (fun r => M r.succ 0 * q) i : R)) 0 rfl fun i j => ?_
    simp [N]
  have h0 : ∀ i : Fin n, N i.succ 0 = 0 := fun i => by
    simp only [N, of_apply, Fin.cases_succ]
    linear_combination (-M i.succ 0) * hq
  rw [hN, det_succ_column_zero, Fin.sum_univ_succ]
  simp only [h0]
  simp [N, Matrix.submatrix]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant from a reordering of the rows by `σ` and of the columns by `τ`. -/
theorem det_eq_sign_mul_submatrix (A : Matrix ι ι R) (σ τ : Equiv.Perm ι) :
    A.det = ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * (A.submatrix σ τ).det := by
  have h : A.submatrix σ τ = (A.submatrix σ id).submatrix id τ := rfl
  rw [h, det_permute', det_permute, ← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul,
    ← Units.val_mul, ← Units.val_mul,
    show Equiv.Perm.sign σ * Equiv.Perm.sign τ * Equiv.Perm.sign τ * Equiv.Perm.sign σ = 1 by
      rw [mul_assoc (Equiv.Perm.sign σ), Int.units_mul_self, mul_one, Int.units_mul_self]]
  simp

/-- The order obtained from a list of exchanges. The rightmost factor acts first when the
original index at a final position is looked up. -/
def order : List (ι × ι) → Equiv.Perm ι
  | [] => 1
  | (a, b) :: xs => Equiv.swap a b * order xs

/-- The sign of an order given by genuine exchanges. -/
theorem sign_order (xs : List (ι × ι)) (h : ∀ x ∈ xs, x.1 ≠ x.2) :
    Equiv.Perm.sign (order xs) = (-1) ^ xs.length := by
  induction xs with
  | nil => simp [order]
  | cons x xs ih =>
    rcases x with ⟨a, b⟩
    rw [order, map_mul, Equiv.Perm.sign_swap (h _ List.mem_cons_self),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons, pow_succ']

end General

/-! ### Soundness of the check -/

section Soundness

/-- Soundness of the packed checker. The modulus need not be prime. -/
theorem det_packedMatrix {p B : ℕ} (hp : 0 < p) : ∀ (n b : ℕ) (rows : ℕ → ℕ)
    (us : List (ℕ × ℕ)), b + n * (p * p) < B → p ≤ B →
    (∀ i < n, ∀ j < n, dig B (rows i) j ≤ b) →
    (∀ i < n, rowCheck p B i n us (rows i) = true) →
    (packedMatrix p B n rows).det = pivotProduct p B n us ∧
      IsUnit (packedMatrix p B n rows).det
  | 0, _, _, _, _, _, _, _ => by simp [pivotProduct]
  | n + 1, b, rows, [], _, _, _, h => by
    have := h 0 (Nat.succ_pos n)
    simp [rowCheck] at this
  | n + 1, b, rows, (u, q) :: us, hb, hpB, hd, h => by
    have hB := hp.trans_le hpB
    have h0 := h 0 (Nat.succ_pos n)
    simp only [rowCheck, Bool.and_eq_true, Nat.beq_eq] at h0
    obtain ⟨hu, hq⟩ := h0
    have hud : ∀ j < n + 1, dig B u j = dig B (rows 0) j % p := fun j hj => by
      rw [← hu, dig_redRow hp hpB _ _ _ hj]
    have hul : ∀ j < n + 1, dig B u j ≤ p := fun j hj => by
      rw [hud j hj]; exact (Nat.mod_lt _ hp).le
    have huc : ∀ j < n + 1, ((dig B u j : ℕ) : ZMod p) = dig B (rows 0) j := fun j hj => by
      rw [hud j hj, ZMod.natCast_mod]
    have hqc : ((u % B : ℕ) : ZMod p) * q = 1 := by
      have := congrArg (Nat.cast : ℕ → ZMod p) hq
      simpa using this
    let c : ℕ → ℕ := fun i => p - rows (i + 1) % B * q % p
    have hc : ∀ i, c i ≤ p := fun i => Nat.sub_le _ _
    have hcc : ∀ i, ((c i : ℕ) : ZMod p) = -((rows (i + 1) % B : ℕ) * q) := fun i => by
      simp only [c]
      rw [Nat.cast_sub (Nat.mod_lt _ hp).le, ZMod.natCast_self, ZMod.natCast_mod]
      push_cast
      ring
    let rows' : ℕ → ℕ := fun i => (rows (i + 1) + c i * u) / B
    have hcu : ∀ i, ∀ j < n + 1, c i * dig B u j ≤ p * p := fun i j hj =>
      Nat.mul_le_mul (hc i) (hul j hj)
    have hbig : b + p * p < B := by nlinarith [Nat.zero_le (n * (p * p))]
    have hdig : ∀ i < n, ∀ j < n, dig B (rows' i) j =
        dig B (rows (i + 1)) (j + 1) + c i * dig B u (j + 1) := fun i hi j hj => by
      change dig B (rows (i + 1) + c i * u) (j + 1) = _
      refine dig_add_mul hB _ _ _ _ fun k hk => ?_
      have hk' : k < n + 1 := by omega
      exact (Nat.add_le_add (hd _ (by omega) k hk') (hcu i k hk')).trans_lt hbig
    obtain ⟨ih, ihu⟩ := det_packedMatrix hp n (b + p * p) rows' us (by nlinarith) hpB
      (fun i hi j hj => by
        rw [hdig i hi j hj]
        exact Nat.add_le_add (hd _ (by omega) _ (by omega)) (hcu i _ (by omega)))
      (fun i hi => by simpa [rowCheck] using h (i + 1) (by omega))
    have h00 : packedMatrix p B (n + 1) rows 0 0 = ((u % B : ℕ) : ZMod p) :=
      (huc 0 (Nat.succ_pos n)).symm
    have hS : (Matrix.of fun i j : Fin n =>
        packedMatrix p B (n + 1) rows i.succ j.succ -
          packedMatrix p B (n + 1) rows i.succ 0 * q *
            packedMatrix p B (n + 1) rows 0 j.succ) = packedMatrix p B n rows' := by
      ext i j
      have hj := huc (j + 1) (by omega)
      simp only [packedMatrix, of_apply, Fin.val_succ, Fin.val_zero, hdig i i.2 j j.2]
      push_cast
      rw [hcc, hj]
      simp only [dig]
      ring
    have hdet := det_eq_pivot_mul (packedMatrix p B (n + 1) rows) (q : ZMod p) (by rw [h00, hqc])
    rw [hS, h00] at hdet
    rw [hdet]
    exact ⟨by rw [ih]; rfl, (IsUnit.of_mul_eq_one _ hqc).mul ihu⟩

/-- A certificate for a matrix over `ZMod p` whose rows are packed in the order `σ`, with
columns in the order `τ`. The determinant is the signed product of the pivots, and it is a
unit. -/
theorem det_of_rowCheck {p B n : ℕ} (hp : 0 < p) (hB : p + n * (p * p) < B)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (σ τ : Equiv.Perm (Fin n)) (rows : ℕ → ℕ)
    (us : List (ℕ × ℕ)) (hd : ∀ i < n, ∀ j < n, dig B (rows i) j ≤ p)
    (hA : ∀ i j : Fin n, A (σ i) (τ j) = (dig B (rows i) j : ZMod p))
    (h : ∀ i < n, rowCheck p B i n us (rows i) = true) :
    A.det = ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * pivotProduct p B n us ∧
      IsUnit A.det := by
  have e : A.submatrix σ τ = packedMatrix p B n rows := by
    ext i j; exact hA i j
  obtain ⟨h1, h2⟩ := det_packedMatrix hp n p rows us hB (by omega) hd h
  have hs := det_eq_sign_mul_submatrix A σ τ
  rw [e, h1] at hs
  refine ⟨hs, ?_⟩
  rw [hs, ← h1]
  exact ((Equiv.Perm.sign σ * Equiv.Perm.sign τ).isUnit.map (Int.castRingHom (ZMod p))).mul h2

/-- The check applied to an integer matrix. The rows are packed from the entries, so there is
no separate hypothesis on digits. -/
theorem det_of_packRow {p B n : ℕ} (hp : 0 < p) (hB : p + n * (p * p) < B)
    (A : Matrix (Fin n) (Fin n) ℤ) (σ τ : Equiv.Perm (Fin n)) (us : List (ℕ × ℕ))
    (h : ∀ i : Fin n, rowCheck p B i n us (packRow p B (A.submatrix σ τ) i) = true) :
    (A.map (Int.cast : ℤ → ZMod p)).det =
        ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * pivotProduct p B n us ∧
      IsUnit (A.map (Int.cast : ℤ → ZMod p)).det := by
  have hpB : p ≤ B := by omega
  let rows : ℕ → ℕ := fun i =>
    if hi : i < n then packRow p B (A.submatrix σ τ) ⟨i, hi⟩ else 0
  have hrows : ∀ i : Fin n, rows i = packRow p B (A.submatrix σ τ) i := fun i => by
    simp [rows]
  refine det_of_rowCheck hp hB _ σ τ rows us (fun i hi j hj => ?_) (fun i j => ?_)
    fun i hi => ?_
  · rw [hrows ⟨i, hi⟩, dig_packRow hp hpB _ _ ⟨j, hj⟩]
    exact (residue_lt hp _).le
  · rw [hrows, dig_packRow hp hpB, residue_cast hp]
    rfl
  · rw [hrows ⟨i, hi⟩]
    exact h ⟨i, hi⟩

end Soundness

/-! ### The modulus and base of the certificates -/

section Certificate

open Modular (certPrime)

/-- The base of the packed rows. -/
abbrev radix : ℕ := 2 ^ 48

/-- No digit overflows for matrices of size at most 108. -/
theorem radix_bound {n : ℕ} (hn : n ≤ 108) :
    certPrime + n * (certPrime * certPrime) < radix :=
  (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _).trans_lt (by norm_num)

/-- All rows of the selected minor `A.submatrix r c` pass the check. The orders `r` and `c`
are those of the elimination. -/
def Passes {m k : Type*} {n : ℕ} (A : Matrix m k ℤ) (r : Fin n → m) (c : Fin n → k)
    (us : List (ℕ × ℕ)) : Prop :=
  ∀ i : Fin n, rowCheck certPrime radix i n us (packRow certPrime radix (A.submatrix r c) i) = true

instance {m k : Type*} {n : ℕ} (A : Matrix m k ℤ) (r : Fin n → m) (c : Fin n → k)
    (us : List (ℕ × ℕ)) : Decidable (Passes A r c us) :=
  inferInstanceAs (Decidable (∀ _ : Fin n, _ = true))

/-- The determinant modulo `1000003` of an integer matrix, from a check after reordering its
rows by `σ` and its columns by `τ`. -/
theorem det_of_passes {n : ℕ} (hn : n ≤ 108) {A : Matrix (Fin n) (Fin n) ℤ}
    {σ τ : Equiv.Perm (Fin n)} {us : List (ℕ × ℕ)} (h : Passes A σ τ us) :
    (A.map (Int.cast : ℤ → ZMod certPrime)).det =
        ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) *
          pivotProduct certPrime radix n us ∧
      IsUnit (A.map (Int.cast : ℤ → ZMod certPrime)).det :=
  det_of_packRow (by norm_num) (radix_bound hn) A σ τ us h

/-- The determinant of a selected minor in the order of the elimination. No sign occurs. -/
theorem det_submatrix_of_passes {m k : Type*} {n : ℕ} (hn : n ≤ 108) {A : Matrix m k ℤ}
    {r : Fin n → m} {c : Fin n → k} {us : List (ℕ × ℕ)} (h : Passes A r c us) :
    ((A.submatrix r c).map (Int.cast : ℤ → ZMod certPrime)).det =
        pivotProduct certPrime radix n us ∧
      IsUnit ((A.submatrix r c).map (Int.cast : ℤ → ZMod certPrime)).det := by
  have h' : Passes (A.submatrix r c) (1 : Equiv.Perm (Fin n)) (1 : Equiv.Perm (Fin n)) us := h
  simpa using det_of_passes hn h'

/-- The form of the determinant hypothesis used in `Unlabeled.Modular`. -/
theorem det_submatrix_ne_zero_of_passes {m k : Type*} {n : ℕ} (hn : n ≤ 108)
    {A : Matrix m k ℤ} {r : Fin n → m} {c : Fin n → k} {us : List (ℕ × ℕ)}
    (h : Passes A r c us) :
    ((A.submatrix r c).map (Int.cast : ℤ → ZMod certPrime)).det ≠ 0 :=
  (det_submatrix_of_passes hn h).2.ne_zero

/-- A checked minor bounds the rank in characteristic zero from below. -/
theorem le_rank_of_passes (K : Type*) [CommRing K] [IsDomain K] [CharZero K] {m k : Type*}
    [Fintype k] {n : ℕ} (hn : n ≤ 108) {A : Matrix m k ℤ} {r : Fin n → m} {c : Fin n → k}
    {us : List (ℕ × ℕ)} (h : Passes A r c us) :
    n ≤ (A.map (Int.cast : ℤ → K)).rank := by
  simpa using Modular.card_le_rank_of_zmod certPrime K A r c
    (det_submatrix_ne_zero_of_passes hn h)

end Certificate

/-! ### Small matrices -/

section Example

open Modular (certPrime)

/-- No exchange. -/
example : ((!![2, -1, 0; -1, 2, -1; 0, -1, 2] : Matrix (Fin 3) (Fin 3) ℤ).map
    (Int.cast : ℤ → ZMod certPrime)).det = 4 := by
  have h : Passes !![2, -1, 0; -1, 2, -1; 0, -1, 2] (1 : Equiv.Perm (Fin 3))
      (1 : Equiv.Perm (Fin 3)) [(281475539660609421314, 500002),
        (281475539660609921315, 333335), (666670, 750003)] := by decide +kernel
  exact (det_of_passes (by norm_num) h).1.trans (by decide +kernel)

private def exchanged : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 2; 1, 3, -4; 2, 5, 1]

/-- The leading entry is zero, so the first two rows are exchanged. The product of the pivots
is 11 and the determinant is -11. -/
example : (exchanged.map (Int.cast : ℤ → ZMod certPrime)).det = -11 ∧
    IsUnit (exchanged.map (Int.cast : ℤ → ZMod certPrime)).det := by
  have h : Passes exchanged (order [((0 : Fin 3), (1 : Fin 3))]) (1 : Equiv.Perm (Fin 3))
      [(79228083286101823330050781722181633, 1), (562949953421313, 1), (11, 727275)] := by
    decide +kernel
  have hd := det_of_passes (by norm_num) h
  rw [sign_order _ (by decide)] at hd
  exact ⟨hd.1.trans (by decide +kernel), hd.2⟩

/-- The same determinant with the first two columns exchanged instead. -/
example : (exchanged.map (Int.cast : ℤ → ZMod certPrime)).det = -11 := by
  have h : Passes exchanged (1 : Equiv.Perm (Fin 3)) (Equiv.swap (0 : Fin 3) 1)
      [(158456325028528675187087900673, 1), (281473006385819025409, 1), (11, 727275)] := by
    decide +kernel
  exact (det_of_passes (by norm_num) h).1.trans (by decide +kernel)

/-- One exchange of rows and one of columns. The two signs cancel. -/
example : (exchanged.map (Int.cast : ℤ → ZMod certPrime)).det = -11 := by
  have h : Passes exchanged (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
      [(237684487824267708016311140353, 1), (281474976710658, 500002), (499996, 545456)] := by
    decide +kernel
  exact (det_of_passes (by norm_num) h).1.trans (by decide +kernel)

/-- Without the exchange no certificate exists, since the first pivot is zero. -/
example (us : List (ℕ × ℕ)) :
    ¬ Passes exchanged (1 : Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 3)) us := by
  intro h
  have h0 := h 0
  match us, h0 with
  | [], h0 => simp [rowCheck] at h0
  | (u, q) :: us, h0 =>
    simp only [rowCheck, Bool.and_eq_true, Nat.beq_eq] at h0
    have hu : redRow certPrime radix 3 (packRow certPrime radix
        (exchanged.submatrix (1 : Equiv.Perm (Fin 3)) (1 : Equiv.Perm (Fin 3))) 0) % radix = 0 := by
      decide +kernel
    rw [← h0.1, hu] at h0
    simp at h0

/-- A wrong inverse of a pivot is rejected. -/
example : ¬ Passes exchanged (Equiv.swap (0 : Fin 3) 1) (1 : Equiv.Perm (Fin 3))
    [(79228083286101823330050781722181633, 1), (562949953421313, 1), (11, 727276)] := by
  decide +kernel

/-- Rows 2, 0 and columns 3, 1 of a rectangular matrix, in this order. -/
example : 2 ≤ ((!![1, 2, 3, 4; 5, 6, 7, 8; 9, 10, 11, 13] : Matrix (Fin 3) (Fin 4) ℤ).map
    (Int.cast : ℤ → ℚ)).rank :=
  le_rank_of_passes ℚ (by norm_num) (r := ![2, 0]) (c := ![3, 1])
    (us := [(2814749767106573, 230770), (769232, 357143)]) (by decide +kernel)

end Example

end Elimination

end Unlabeled
