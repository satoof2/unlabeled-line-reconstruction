module

public import Unlabeled.SixPerm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two lifts for six lines (Proposition prop:six and Appendix app:cert)

The incidence matrices `JA` and `JB` of the two worlds have 108 rows and 156 columns. This file
runs the elimination of the appendix on both and collects the certificate for six lines.

* `normalizedRows` and `residual` are the elimination over a field. Each row is reduced against
  the previous normalized rows in the order of their pivots.
* `IsLeftmost` says that every pivot is the leftmost nonzero entry of its residual row, among all
  columns and not only the chosen ones. `det_eq_prod_residual` says that the minor in the order of
  the pivots is the product of the pivots.
* `run` is the same elimination on rows packed in natural numbers. All 156 columns are updated.
  `run_sound` is its soundness.
* `det_minorA` and `det_minorB` are the two pivot products 177120 and 67331 modulo `1000003`.
* `certificate` collects validity, the equality of the ordered images, the two ranks 108 and the
  720 determinants for the extra view, over any field of characteristic zero.

The lists `pivotsA` and `pivotsB` come from the Python program. They are witnesses, checked by
`run`. The matrices are built from the integer inputs in `Unlabeled.SixInput`.
-/

@[expose] public section

open scoped Matrix

namespace Unlabeled.SixCert

open SixInput Elimination
open Modular (certPrime)

/-! ### Elimination with chosen pivot columns -/

section General

variable {K : Type*} [Field K] {N : ℕ}

/-- Reduce a row against normalized rows, in the order of the list. Each comes with its pivot
column. -/
def reduce (L : List (Fin N × (Fin N → K))) (v : Fin N → K) : Fin N → K :=
  L.foldl (fun v q => v - v q.1 • q.2) v

/-- The first `i` normalized rows of the elimination of the rows `M` with pivot columns `c`. -/
def normalizedRows (M : ℕ → Fin N → K) (c : ℕ → Fin N) : ℕ → List (Fin N × (Fin N → K))
  | 0 => []
  | i + 1 => normalizedRows M c i ++
      [(c i, (reduce (normalizedRows M c i) (M i) (c i))⁻¹ • reduce (normalizedRows M c i) (M i))]

/-- Row `i` after reduction against all previous normalized rows. -/
def residual (M : ℕ → Fin N → K) (c : ℕ → Fin N) (i : ℕ) : Fin N → K :=
  reduce (normalizedRows M c i) (M i)

/-- For each of the first `m` rows, `c i` is the leftmost nonzero column of the residual row. -/
def IsLeftmost (M : ℕ → Fin N → K) (c : ℕ → Fin N) (m : ℕ) : Prop :=
  ∀ i < m, residual M c i (c i) ≠ 0 ∧ ∀ j < c i, residual M c i j = 0

variable (M : ℕ → Fin N → K) (c : ℕ → Fin N)

theorem length_normalizedRows (i : ℕ) : (normalizedRows M c i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [normalizedRows, ih]

theorem reduce_succ (i : ℕ) (v : Fin N → K) :
    reduce (normalizedRows M c (i + 1)) v = reduce (normalizedRows M c i) v -
      reduce (normalizedRows M c i) v (c i) • (residual M c i (c i))⁻¹ • residual M c i := by
  simp only [normalizedRows, reduce, List.foldl_append, List.foldl_cons, List.foldl_nil, residual]

/-- Reduction clears all previous pivot columns. -/
theorem reduce_pivot {m : ℕ} (h : ∀ i < m, residual M c i (c i) ≠ 0) :
    ∀ i ≤ m, ∀ (v : Fin N → K), ∀ k < i, reduce (normalizedRows M c i) v (c k) = 0 := by
  intro i
  induction i with
  | zero => intro _ _ k hk; omega
  | succ i ih =>
    intro hi v k hk
    rw [reduce_succ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [ih (by omega) v k hk, show residual M c i (c k) = 0 from ih (by omega) (M i) k hk]
      ring
    · rw [inv_mul_cancel₀ (h k (by omega))]
      ring

/-- A row differs from its reduction by a combination of the previous residual rows. -/
theorem exists_coeff (i : ℕ) (v : Fin N → K) : ∃ a : ℕ → K,
    v = reduce (normalizedRows M c i) v + ∑ k ∈ Finset.range i, a k • residual M c k := by
  induction i with
  | zero => exact ⟨0, by simp [normalizedRows, reduce]⟩
  | succ i ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨fun k => if k = i then
      reduce (normalizedRows M c i) v (c i) * (residual M c i (c i))⁻¹ else a k, ?_⟩
    have hs : ∑ k ∈ Finset.range i, (if k = i then
        reduce (normalizedRows M c i) v (c i) * (residual M c i (c i))⁻¹ else a k) •
          residual M c k = ∑ k ∈ Finset.range i, a k • residual M c k :=
      Finset.sum_congr rfl fun k hk => by
        rw [ite_eq_right (Finset.mem_range.mp hk).ne]
    rw [Finset.sum_range_succ, hs, reduce_succ]
    beta_reduce
    rw [ite_eq_left rfl, mul_smul]
    conv_lhs => rw [ha]
    abel

/-- The minor with columns in the order of the pivots is the product of the pivots. -/
theorem det_eq_prod_residual {m : ℕ} (h : ∀ i < m, residual M c i (c i) ≠ 0) :
    (Matrix.of fun i j : Fin m => M i (c j)).det = ∏ i : Fin m, residual M c i (c i) := by
  choose a ha using fun i => exists_coeff M c i (M i)
  let l : ℕ → ℕ → K := fun i k => if k < i then a i k else if k = i then 1 else 0
  let L : Matrix (Fin m) (Fin m) K := Matrix.of fun i k => l i k
  let R : Matrix (Fin m) (Fin m) K := Matrix.of fun k j => residual M c k (c j)
  have e : (Matrix.of fun i j : Fin m => M i (c j)) = L * R := by
    ext i j
    have h1 := congrFun (ha i) (c j)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : (L * R) i j = ∑ k ∈ Finset.range m, l i k * residual M c k (c j) := by
      rw [Matrix.mul_apply]
      exact Fin.sum_univ_eq_sum_range (fun k => l i k * residual M c k (c j)) m
    have h3 : ∑ k ∈ Finset.range (i + 1), l i k * residual M c k (c j) =
        ∑ k ∈ Finset.range m, l i k * residual M c k (c j) := by
      refine Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_
      · have := Finset.mem_range.mp hk
        exact Finset.mem_range.mpr (by omega)
      · have hk' : ¬ k < (i : ℕ) + 1 := fun h' => hk (Finset.mem_range.mpr h')
        have hl : l i k = 0 := by
          simp only [l]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hl, zero_mul]
    have h4 : ∑ k ∈ Finset.range i, l i k * residual M c k (c j) =
        ∑ k ∈ Finset.range i, a i k * residual M c k (c j) :=
      Finset.sum_congr rfl fun k hk => by
        simp only [l]
        rw [ite_eq_left (Finset.mem_range.mp hk)]
    have h5 : l i i = 1 := by simp [l]
    rw [h2, ← h3, Finset.sum_range_succ, h4, h5, one_mul, add_comm]
    exact h1
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L fun i j hij => ?_]
    · exact Finset.prod_eq_one fun i _ => by simp [L, l]
    · have hij' : (i : ℕ) < j := hij
      simp only [L, l, Matrix.of_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hR : R.det = ∏ i : Fin m, residual M c i (c i) :=
    Matrix.det_of_isUpperTriangular fun i j hij =>
      reduce_pivot M c h i i.2.le (M i) j hij
  rw [e, Matrix.det_mul, hL, hR, one_mul]

end General

/-! ### The same elimination on packed rows -/

section Packed

theorem dig_eq (B : ℕ) : ∀ j v : ℕ, dig B v j = v / B ^ j % B
  | 0, v => by simp [dig]
  | j + 1, v => by rw [dig, dig_eq B j, Nat.div_div_eq_div_mul, ← pow_succ']

theorem certPrime_pos : 0 < certPrime := by norm_num

theorem certPrime_le_radix : certPrime ≤ radix := by norm_num

theorem radix_pos : 0 < radix := by norm_num

/-- The digits of `v` represent the row `f` and are at most `b`. -/
def Rep {N : ℕ} (b v : ℕ) (f : Fin N → ZMod certPrime) : Prop :=
  ∀ j : Fin N, dig radix v j ≤ b ∧ ((dig radix v j : ℕ) : ZMod certPrime) = f j

/-- Subtract a multiple of the packed row `q.2` to clear column `q.1`. -/
def clear (v : ℕ) (q : ℕ × ℕ) : ℕ :=
  v + (certPrime - v / radix ^ q.1 % radix % certPrime) * q.2

variable {N : ℕ} {b v u : ℕ} {f g : Fin N → ZMod certPrime}

theorem Rep.clear (hv : Rep b v f) (hu : Rep certPrime u g) (c : Fin N)
    (hb : b + certPrime * certPrime < radix) :
    Rep (b + certPrime * certPrime) (SixCert.clear v (c, u)) (f - f c • g) := by
  intro j
  have hc : certPrime - v / radix ^ (c : ℕ) % radix % certPrime ≤ certPrime := Nat.sub_le _ _
  have hle : ∀ k : Fin N, (certPrime - v / radix ^ (c : ℕ) % radix % certPrime) * dig radix u k ≤
      certPrime * certPrime := fun k => Nat.mul_le_mul hc (hu k).1
  have hd : dig radix (SixCert.clear v (c, u)) j = dig radix v j +
      (certPrime - v / radix ^ (c : ℕ) % radix % certPrime) * dig radix u j :=
    dig_add_mul radix_pos _ _ _ _ fun k hk =>
      (Nat.add_le_add (hv ⟨k, by omega⟩).1 (hle ⟨k, by omega⟩)).trans_lt hb
  rw [hd]
  refine ⟨Nat.add_le_add (hv j).1 (hle j), ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ certPrime_pos).le,
    ZMod.natCast_self, ZMod.natCast_mod, ← dig_eq, (hv c).2, (hv j).2, (hu j).2]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem Rep.redRow (hv : Rep b v f) : Rep certPrime (redRow certPrime radix N v) f := by
  intro j
  rw [dig_redRow certPrime_pos certPrime_le_radix N j v j.2, ZMod.natCast_mod]
  exact ⟨(Nat.mod_lt _ certPrime_pos).le, (hv j).2⟩

theorem Rep.scale (hv : Rep certPrime v f) {q : ℕ} (hq : q ≤ certPrime) :
    Rep (certPrime * certPrime) (v * q) ((q : ZMod certPrime) • f) := by
  intro j
  have h0 : ∀ k, dig radix 0 k = 0 := fun k => by rw [dig_eq, Nat.zero_div, Nat.zero_mod]
  have hd : dig radix (v * q) j = q * dig radix v j := by
    have := dig_add_mul radix_pos q j 0 v fun k hk => by
      rw [h0, zero_add]
      exact (Nat.mul_le_mul hq (hv ⟨k, by omega⟩).1).trans_lt (by norm_num)
    rwa [zero_add, h0, zero_add, mul_comm q v] at this
  rw [hd, Nat.cast_mul, (hv j).2]
  exact ⟨Nat.mul_le_mul hq (hv j).1, rfl⟩

/-- A packed normalized row with its pivot column. -/
def RepRow (q : ℕ × ℕ) (r : Fin N × (Fin N → ZMod certPrime)) : Prop :=
  q.1 = r.1 ∧ Rep certPrime q.2 r.2

theorem rep_foldl {us : List (ℕ × ℕ)} {L : List (Fin N × (Fin N → ZMod certPrime))}
    (h : List.Forall₂ RepRow us L) : ∀ {b v : ℕ} {f : Fin N → ZMod certPrime}, Rep b v f →
      b + L.length * (certPrime * certPrime) < radix →
      Rep (b + L.length * (certPrime * certPrime)) (us.foldl clear v) (reduce L f) := by
  induction h with
  | nil => intro b v f hv _; simpa [reduce] using hv
  | @cons q r us L hq _ ih =>
    intro b v f hv hb
    obtain ⟨q1, q2⟩ := q
    obtain ⟨h1, h2⟩ := hq
    simp only at h1 h2
    subst h1
    rw [List.length_cons, Nat.succ_mul, add_comm (L.length * _), ← add_assoc] at hb ⊢
    exact ih (hv.clear h2 r.1 (by omega)) hb

/-- Eliminate the rows `i, ..., i + n - 1` in all `N` columns. The pivot in row `i` is in column
`col i`. The check requires zeros to its left. The list contains the previous normalized rows and
`d` is the product of the previous pivots modulo `1000003`, to be compared with `t` at the end. -/
def run (N t : ℕ) (row col : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, _, d => Nat.beq (d % certPrime) t
  | n + 1, i, us, d =>
    let w := redRow certPrime radix N (us.foldl clear (row i))
    let a := w / radix ^ col i % radix
    let q := SixPerm.inverse a
    Nat.beq (w % radix ^ col i) 0 && (Nat.beq (a * q % certPrime) 1 &&
      run N t row col n (i + 1) (us ++ [(col i, redRow certPrime radix N (w * q))])
        (d * a % certPrime))

theorem inverse_le (a : ℕ) : SixPerm.inverse a ≤ certPrime := (Nat.mod_lt _ certPrime_pos).le

/-- Soundness of the packed elimination. -/
theorem run_sound {m t : ℕ} (hm : m ≤ 108) {row col : ℕ → ℕ} {M : ℕ → Fin N → ZMod certPrime}
    {c : ℕ → Fin N} (hrow : ∀ i < m, Rep certPrime (row i) (M i))
    (hcol : ∀ i < m, col i = c i) : ∀ (n i : ℕ) (us : List (ℕ × ℕ)) (d : ℕ), i + n = m →
      List.Forall₂ RepRow us (normalizedRows M c i) → run N t row col n i us d = true →
      (∀ k, i ≤ k → k < m →
        residual M c k (c k) ≠ 0 ∧ ∀ j < c k, residual M c k j = 0) ∧
      (d : ZMod certPrime) * ∏ k ∈ Finset.Ico i m, residual M c k (c k) = t := by
  intro n
  induction n with
  | zero =>
    intro i us d hi _ h
    obtain rfl : i = m := by omega
    refine ⟨fun k h1 h2 => by omega, ?_⟩
    have h' : d % certPrime = t := Nat.eq_of_beq_eq_true h
    rw [Finset.Ico_self, Finset.prod_empty, mul_one, ← h', ZMod.natCast_mod]
  | succ n ih =>
    intro i us d hi hus h
    have him : i < m := by omega
    simp only [run, Bool.and_eq_true] at h
    obtain ⟨h0, h1, h2⟩ := h
    replace h0 := Nat.eq_of_beq_eq_true h0
    replace h1 := Nat.eq_of_beq_eq_true h1
    rw [hcol i him] at h0 h1 h2
    have hB := radix_bound hm
    have hlen := length_normalizedRows M c i
    have hbound : certPrime + (normalizedRows M c i).length * (certPrime * certPrime) < radix := by
      rw [hlen]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ him.le) _).trans_lt hB
    have hw : Rep certPrime (redRow certPrime radix N (us.foldl clear (row i)))
        (residual M c i) := (rep_foldl hus (hrow i him) hbound).redRow
    generalize redRow certPrime radix N (us.foldl clear (row i)) = w at h0 h1 h2 hw
    have ha : ((w / radix ^ (c i : ℕ) % radix : ℕ) : ZMod certPrime) = residual M c i (c i) := by
      rw [← dig_eq]; exact (hw (c i)).2
    generalize w / radix ^ (c i : ℕ) % radix = a at h1 h2 ha
    have hq : residual M c i (c i) * (SixPerm.inverse a : ZMod certPrime) = 1 := by
      have := congrArg (Nat.cast : ℕ → ZMod certPrime) h1
      rwa [ZMod.natCast_mod, Nat.cast_mul, ha, Nat.cast_one] at this
    have hne : residual M c i (c i) ≠ 0 := left_ne_zero_of_mul_eq_one hq
    have hu : Rep certPrime (redRow certPrime radix N (w * SixPerm.inverse a))
        ((residual M c i (c i))⁻¹ • residual M c i) := by
      rw [← eq_inv_of_mul_eq_one_right hq]
      exact (hw.scale (inverse_le a)).redRow
    have hus' : List.Forall₂ RepRow
        (us ++ [((c i : ℕ), redRow certPrime radix N (w * SixPerm.inverse a))])
        (normalizedRows M c (i + 1)) :=
      List.rel_append hus (List.Forall₂.cons ⟨rfl, hu⟩ List.Forall₂.nil)
    obtain ⟨h3, h4⟩ := ih (i + 1) _ _ (by omega) hus' h2
    refine ⟨fun k hk hkm => ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · refine ⟨hne, fun j hj => ?_⟩
        have hj' : (j : ℕ) < c i := hj
        obtain ⟨z, hz⟩ := Nat.dvd_of_mod_eq_zero h0
        have hz' : w = radix ^ (j : ℕ) * (radix * (radix ^ ((c i : ℕ) - j - 1) * z)) := by
          rw [hz, ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
          congr 2
          omega
        rw [← (hw j).2, dig_eq, hz', Nat.mul_div_cancel_left _ (Nat.pow_pos radix_pos),
          Nat.mul_mod_right, Nat.cast_zero]
      · exact h3 k hk hkm
    · rw [Finset.prod_eq_prod_Ico_succ_bot him, ← h4, ZMod.natCast_mod, Nat.cast_mul, ha]
      ring

/-- For the single row `(1, 1)` the first column is accepted. The second is rejected, although its
entry is also nonzero, because it is not the leftmost. -/
example : run 2 1 (fun _ => 1 + radix) (fun _ => 0) 1 0 [] 1 = true ∧
    run 2 1 (fun _ => 1 + radix) (fun _ => 1) 1 0 [] 1 = false := by decide +kernel

end Packed

/-! ### The rows of the two incidence matrices -/

section Rows

/-- The number with digits `f 0, ..., f (n - 1)`. -/
def tabulate (n : ℕ) (f : ℕ → ℕ) : ℕ := pack radix ((List.range n).map f)

/-- The digit `k` of a table. -/
def look (T k : ℕ) : ℕ := T / radix ^ k % radix

theorem dig_tabulate {n : ℕ} {f : ℕ → ℕ} (hf : ∀ k, f k ≤ certPrime) {k : ℕ} (hk : k < n) :
    dig radix (tabulate n f) k = f k := by
  rw [tabulate, dig_pack radix_pos]
  · simp [List.getD, hk]
  · intro a ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    exact (hf j).trans_lt (by norm_num)

theorem look_tabulate {n : ℕ} {f : ℕ → ℕ} (hf : ∀ k, f k ≤ certPrime) {k : ℕ} (hk : k < n) :
    look (tabulate n f) k = f k := by
  rw [look, ← dig_eq, dig_tabulate hf hk]

/-- A row of a camera applied to a vector. -/
def dot4 (M : Cam) (x : Fin 4 → ℤ) (a : Fin 3) : ℤ :=
  M a 0 * x 0 + M a 1 * x 1 + M a 2 * x 2 + M a 3 * x 3

/-- The cross product `h` in a form suited to evaluation. -/
def image3 (M : Cam) (x : Fin 2 → Fin 4 → ℤ) : Fin 3 → ℤ
  | 0 => dot4 M (x 0) 1 * dot4 M (x 1) 2 - dot4 M (x 0) 2 * dot4 M (x 1) 1
  | 1 => dot4 M (x 0) 2 * dot4 M (x 1) 0 - dot4 M (x 0) 0 * dot4 M (x 1) 2
  | 2 => dot4 M (x 0) 0 * dot4 M (x 1) 1 - dot4 M (x 0) 1 * dot4 M (x 1) 0

theorem image3_eq (L : Lines) (M : Cam) (i : Fin 6) (a : Fin 3) :
    image3 M (L i) a = h L M i a := by
  fin_cases a <;>
    simp [image3, dot4, h, lineVec, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

variable (L : Lines) (D : Fin 9 → Cam)

/-- The images `h` modulo `1000003`, at position `18 v + 3 i + a`. -/
def imageTable : ℕ := tabulate 162 fun k =>
  residue certPrime (image3 (D (Fin.ofNat 9 (k / 18))) (L (Fin.ofNat 6 (k / 3))) (Fin.ofNat 3 k))

/-- The basis vectors, at position `8 i + 4 s + b`. -/
def baseTable : ℕ := tabulate 48 fun k =>
  residue certPrime (L (Fin.ofNat 6 (k / 8)) (Fin.ofNat 2 (k / 4)) (Fin.ofNat 4 k))

/-- The products `Cᵀ h`, at position `24 v + 4 i + b`. -/
def worldTable : ℕ := tabulate 216 fun k =>
  (residue certPrime (D (Fin.ofNat 9 (k / 24)) 0 (Fin.ofNat 4 k)) *
      look (imageTable L D) (3 * (k / 4)) +
    residue certPrime (D (Fin.ofNat 9 (k / 24)) 1 (Fin.ofNat 4 k)) *
      look (imageTable L D) (3 * (k / 4) + 1) +
    residue certPrime (D (Fin.ofNat 9 (k / 24)) 2 (Fin.ofNat 4 k)) *
      look (imageTable L D) (3 * (k / 4) + 2)) % certPrime

/-- The entry in row `r` and column `j` modulo `1000003`, from the three tables. -/
def entry (H X W r j : ℕ) : ℕ :=
  bif Nat.beq (j / 12) (r / 12) then
    look H (3 * (r / 2) + j % 12 / 4) * look X (4 * (r % 12) + j % 4) % certPrime
  else bif Nat.beq (j / 4) (27 + r % 12) then look W (4 * (r / 2) + j % 4) % certPrime else 0

/-- Row `r` with all 156 columns, packed. -/
def packedRow (r : ℕ) : ℕ :=
  tabulate 156 (entry (imageTable L D) (baseTable L) (worldTable L D) r)

/-- The rows of an integer matrix modulo `1000003`. -/
def rowsMod (J : Matrix (Fin 108) (Fin 156) ℤ) (i : ℕ) (j : Fin 156) : ZMod certPrime :=
  if hi : i < 108 then ((J ⟨i, hi⟩ j : ℤ) : ZMod certPrime) else 0

theorem residue_le (a : ℤ) : residue certPrime a ≤ certPrime := (residue_lt certPrime_pos a).le

theorem look_imageTable (v : Fin 9) (i : Fin 6) (a : Fin 3) :
    ((look (imageTable L D) (3 * (6 * v + i) + a) : ℕ) : ZMod certPrime) =
      ((h L (D v) i a : ℤ) : ZMod certPrime) := by
  rw [imageTable, look_tabulate (fun _ => residue_le _) (by omega), residue_cast certPrime_pos,
    image3_eq]
  have h1 : Fin.ofNat 9 ((3 * (6 * (v : ℕ) + i) + a) / 18) = v :=
    Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have h2 : Fin.ofNat 6 ((3 * (6 * (v : ℕ) + i) + a) / 3) = i :=
    Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have h3 : Fin.ofNat 3 (3 * (6 * (v : ℕ) + i) + a) = a :=
    Fin.ext (by simp only [Fin.val_ofNat]; omega)
  rw [h1, h2, h3]

theorem look_baseTable (i : Fin 6) (s : Fin 2) (b : Fin 4) :
    ((look (baseTable L) (4 * (2 * i + s) + b) : ℕ) : ZMod certPrime) =
      ((L i s b : ℤ) : ZMod certPrime) := by
  rw [baseTable, look_tabulate (fun _ => residue_le _) (by omega), residue_cast certPrime_pos]
  have h1 : Fin.ofNat 6 ((4 * (2 * (i : ℕ) + s) + b) / 8) = i :=
    Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have h2 : Fin.ofNat 2 ((4 * (2 * (i : ℕ) + s) + b) / 4) = s :=
    Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have h3 : Fin.ofNat 4 (4 * (2 * (i : ℕ) + s) + b) = b :=
    Fin.ext (by simp only [Fin.val_ofNat]; omega)
  rw [h1, h2, h3]

theorem look_worldTable (v : Fin 9) (i : Fin 6) (b : Fin 4) :
    ((look (worldTable L D) (4 * (6 * v + i) + b) : ℕ) : ZMod certPrime) =
      ((∑ a, D v a b * h L (D v) i a : ℤ) : ZMod certPrime) := by
  rw [worldTable, look_tabulate (fun _ => (Nat.mod_lt _ certPrime_pos).le) (by omega),
    ZMod.natCast_mod]
  have h1 : Fin.ofNat 9 ((4 * (6 * (v : ℕ) + i) + b) / 24) = v :=
    Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have h2 : (4 * (6 * (v : ℕ) + i) + b) / 4 = 6 * v + i := by omega
  have h3 : Fin.ofNat 4 (4 * (6 * (v : ℕ) + i) + b) = b :=
    Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have e0 := look_imageTable L D v i 0
  have e1 := look_imageTable L D v i 1
  have e2 := look_imageTable L D v i 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero] at e0 e1 e2
  rw [h1, h2, h3]
  simp only [Nat.cast_add, Nat.cast_mul, residue_cast certPrime_pos, e0, e1, e2,
    Fin.sum_univ_three, Int.cast_add, Int.cast_mul]

/-- The table entries are the entries of the incidence matrix. -/
theorem entry_cast (r : Fin 108) (j : Fin 156) :
    ((entry (imageTable L D) (baseTable L) (worldTable L D) r j : ℕ) : ZMod certPrime) =
      ((jac L D r j : ℤ) : ZMod certPrime) := by
  obtain ⟨⟨v, i, s⟩, rfl⟩ := (rowEquiv 9 6).surjective r
  obtain ⟨q, rfl⟩ := (rawColEquiv 9 6).surjective j
  have hr : ((rowEquiv 9 6 (v, i, s) : Fin (9 * (6 * 2))) : ℕ) = 12 * v + 2 * i + s := by
    rw [rowEquiv_val]
  have r1 : (12 * (v : ℕ) + 2 * i + s) / 12 = v := by omega
  have r2 : (12 * (v : ℕ) + 2 * i + s) / 2 = 6 * v + i := by omega
  have r3 : (12 * (v : ℕ) + 2 * i + s) % 12 = 2 * i + s := by omega
  rw [jac, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, entry, hr,
    r1, r2, r3]
  rcases q with ⟨v', a, b⟩ | ⟨i', s', b⟩
  · have hj := rawColEquiv_camera (m := 9) (n := 6) v' a b
    have j1 : (12 * (v' : ℕ) + 4 * a + b) / 12 = v' := by omega
    have j2 : (12 * (v' : ℕ) + 4 * a + b) % 12 / 4 = a := by omega
    have j3 : (12 * (v' : ℕ) + 4 * a + b) % 4 = b := by omega
    have j4 : (12 * (v' : ℕ) + 4 * a + b) / 4 ≠ 27 + (2 * i + s) := by omega
    rw [hj, j1, j2, j3, incidence_camera, cameraBlock_raw]
    by_cases hv : v = v'
    · subst hv
      rw [Nat.beq_refl, Bool.cond_true, ite_eq_left rfl, ZMod.natCast_mod, Nat.cast_mul,
        look_imageTable, look_baseTable, Int.cast_mul]
    · have hv' : Nat.beq (v' : ℕ) v = false :=
        Bool.eq_false_iff.mpr fun e => hv (Fin.ext (Nat.eq_of_beq_eq_true e).symm)
      have hj' : Nat.beq ((12 * (v' : ℕ) + 4 * a + b) / 4) (27 + (2 * i + s)) = false :=
        Bool.eq_false_iff.mpr fun e => j4 (Nat.eq_of_beq_eq_true e)
      rw [hv', Bool.cond_false, hj', Bool.cond_false, ite_eq_right hv, Nat.cast_zero, Int.cast_zero]
  · have hj := rawColEquiv_world (m := 9) (n := 6) i' s' b
    have j1 : Nat.beq ((12 * 9 + 8 * (i' : ℕ) + 4 * s' + b) / 12) v = false :=
      Bool.eq_false_iff.mpr fun e => by
        have := Nat.eq_of_beq_eq_true e
        omega
    have j2 : (12 * 9 + 8 * (i' : ℕ) + 4 * s' + b) / 4 = 27 + (2 * i' + s') := by omega
    have j3 : (12 * 9 + 8 * (i' : ℕ) + 4 * s' + b) % 4 = b := by omega
    rw [hj, j1, Bool.cond_false, j2, j3, incidence_world, worldBlock_raw]
    by_cases hi : i = i' ∧ s = s'
    · obtain ⟨rfl, rfl⟩ := hi
      rw [Nat.beq_refl, Bool.cond_true, ite_eq_left ⟨rfl, rfl⟩, ZMod.natCast_mod, look_worldTable]
    · have hi' : Nat.beq (27 + (2 * (i' : ℕ) + s')) (27 + (2 * i + s)) = false :=
        Bool.eq_false_iff.mpr fun e => hi (by
          have := Nat.eq_of_beq_eq_true e
          exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)
      rw [hi', Bool.cond_false, ite_eq_right hi, Nat.cast_zero, Int.cast_zero]

theorem entry_le (H X W r j : ℕ) : entry H X W r j ≤ certPrime := by
  unfold entry
  cases Nat.beq (j / 12) (r / 12) <;> cases Nat.beq (j / 4) (27 + r % 12) <;>
    simp only [Bool.cond_true, Bool.cond_false]
  · exact Nat.zero_le _
  all_goals exact (Nat.mod_lt _ certPrime_pos).le

theorem rep_packedRow (r : ℕ) (hr : r < 108) :
    Rep certPrime (packedRow L D r) (rowsMod (jac L D) r) := by
  intro j
  rw [packedRow, dig_tabulate (entry_le _ _ _ r) j.2]
  refine ⟨entry_le _ _ _ _ _, ?_⟩
  rw [rowsMod, dite_eq_left hr]
  exact entry_cast L D ⟨r, hr⟩ j

end Rows

/-! ### The two eliminations -/

/-- The pivot columns for the first world, in the order of the rows. -/
def pivotsA : List ℕ :=
  [4, 5, 2, 3, 0, 1, 6, 7, 8, 9, 10, 110, 20, 21, 14, 15, 12, 13, 16, 17, 19, 18, 22, 111, 28, 29,
    26, 27, 24, 25, 30, 31, 32, 33, 34, 114, 44, 45, 38, 39, 36, 37, 43, 42, 40, 41, 46, 115, 52,
    53, 50, 51, 48, 49, 54, 55, 56, 57, 58, 116, 64, 65, 62, 63, 60, 61, 66, 67, 68, 69, 70, 117,
    76, 77, 74, 75, 72, 73, 78, 79, 80, 81, 120, 82, 88, 89, 86, 87, 84, 85, 90, 91, 92, 93, 94,
    124, 100, 101, 98, 99, 96, 97, 102, 103, 104, 105, 106, 125]

/-- The pivot columns for the second world, in the order of the rows. -/
def pivotsB : List ℕ :=
  [6, 7, 0, 1, 2, 3, 4, 5, 8, 9, 10, 108, 22, 23, 12, 13, 14, 15, 16, 17, 18, 19, 20, 112, 30, 31,
    24, 25, 26, 27, 28, 29, 32, 33, 34, 109, 46, 47, 36, 37, 38, 39, 41, 40, 42, 43, 44, 113, 54,
    55, 48, 49, 50, 51, 52, 53, 56, 57, 58, 118, 66, 67, 60, 61, 62, 63, 64, 65, 68, 69, 70, 119,
    78, 79, 72, 73, 74, 75, 76, 77, 80, 81, 82, 122, 90, 91, 84, 85, 86, 87, 88, 89, 92, 93, 94,
    124, 102, 103, 96, 97, 98, 99, 100, 101, 104, 105, 106, 125]

/-- Column `i` of a list of pivots. -/
def pivotCol (cols : List ℕ) (i : ℕ) : Fin 156 := Fin.ofNat 156 (cols.getD i 0)

theorem runA : run 156 177120 (packedRow LINES A) (fun i => pivotsA.getD i 0) 108 0 [] 1 = true := by
  decide +kernel

theorem runB : run 156 67331 (packedRow DUAL B) (fun i => pivotsB.getD i 0) 108 0 [] 1 = true := by
  decide +kernel

section Results

/-- The pivots are leftmost and their product is the minor in their order. -/
theorem minor_of_run {L : Lines} {D : Fin 9 → Cam} {cols : List ℕ} {t : ℕ}
    (hc : ∀ i < 108, cols.getD i 0 < 156)
    (h : run 156 t (packedRow L D) (fun i => cols.getD i 0) 108 0 [] 1 = true) :
    IsLeftmost (rowsMod (jac L D)) (pivotCol cols) 108 ∧
      (((jac L D).submatrix id fun i : Fin 108 => pivotCol cols i).map
        (Int.cast : ℤ → ZMod certPrime)).det = t := by
  obtain ⟨h1, h2⟩ := run_sound (M := rowsMod (jac L D)) (c := pivotCol cols) le_rfl
    (rep_packedRow L D) (fun i hi => (Nat.mod_eq_of_lt (hc i hi)).symm) 108 0 [] 1 (by norm_num)
    List.Forall₂.nil h
  have h3 : IsLeftmost (rowsMod (jac L D)) (pivotCol cols) 108 :=
    fun i hi => h1 i (Nat.zero_le i) hi
  refine ⟨h3, ?_⟩
  have e : ((jac L D).submatrix id fun i : Fin 108 => pivotCol cols i).map
      (Int.cast : ℤ → ZMod certPrime) =
      Matrix.of fun i j : Fin 108 => rowsMod (jac L D) i (pivotCol cols j) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply, rowsMod]
    rw [dite_eq_left i.2]
  rw [e, det_eq_prod_residual _ _ fun i hi => (h3 i hi).1, ← h2, Nat.cast_one, one_mul,
    Nat.Ico_zero_eq_range]
  exact Fin.prod_univ_eq_prod_range
    (fun i => residual (rowsMod (jac L D)) (pivotCol cols) i (pivotCol cols i)) 108

theorem pivotsA_lt : ∀ i < 108, pivotsA.getD i 0 < 156 := by decide +kernel
theorem pivotsB_lt : ∀ i < 108, pivotsB.getD i 0 < 156 := by decide +kernel

/-- For the first world the elimination of the appendix finds the pivot columns `pivotsA`. -/
theorem isLeftmostA : IsLeftmost (rowsMod JA) (pivotCol pivotsA) 108 :=
  (minor_of_run pivotsA_lt runA).1

/-- For the second world the elimination of the appendix finds the pivot columns `pivotsB`. -/
theorem isLeftmostB : IsLeftmost (rowsMod JB) (pivotCol pivotsB) 108 :=
  (minor_of_run pivotsB_lt runB).1

/-- The pivot product for the first world. -/
theorem det_minorA : ((JA.submatrix id fun i : Fin 108 => pivotCol pivotsA i).map
    (Int.cast : ℤ → ZMod certPrime)).det = 177120 :=
  (minor_of_run pivotsA_lt runA).2

/-- The pivot product for the second world. -/
theorem det_minorB : ((JB.submatrix id fun i : Fin 108 => pivotCol pivotsB i).map
    (Int.cast : ℤ → ZMod certPrime)).det = 67331 :=
  (minor_of_run pivotsB_lt runB).2

theorem det_minorA_ne_zero : ((JA.submatrix id fun i : Fin 108 => pivotCol pivotsA i).map
    (Int.cast : ℤ → ZMod certPrime)).det ≠ 0 := by
  rw [det_minorA]; decide +kernel

theorem det_minorB_ne_zero : ((JB.submatrix id fun i : Fin 108 => pivotCol pivotsB i).map
    (Int.cast : ℤ → ZMod certPrime)).det ≠ 0 := by
  rw [det_minorB]; decide +kernel

end Results

/-! ### Characteristic zero -/

section Ranks

variable (F : Type*)

theorem rank_JA [CommRing F] [IsDomain F] [CharZero F] :
    (JA.map (Int.cast : ℤ → F)).rank = 108 :=
  Modular.rank_eq_card_rows_of_zmod certPrime F JA id _ rfl det_minorA_ne_zero

theorem rank_JB [CommRing F] [IsDomain F] [CharZero F] :
    (JB.map (Int.cast : ℤ → F)).rank = 108 :=
  Modular.rank_eq_card_rows_of_zmod certPrime F JB id _ rfl det_minorB_ne_zero

variable [Field F]

/-- The incidence matrix of the integral input over `F`, with the cross products as fixed
representatives of the images. -/
def fieldJac (L : Lines) (D : Fin 9 → Cam) :
    Matrix (IncRow (Fin 9) (Fin 6)) (IncCol (Fin 9) (Fin 3 × Fin 4) (Fin 6 × Fin 2 × Fin 4)) F :=
  incidence (fun j => y F L (D j)) (fun j => mat F (D j)) (x F L) (fun _ => rawCamera) rawWorld

theorem map_jac (L : Lines) (D : Fin 9 → Cam) :
    (jac L D).map (Int.cast : ℤ → F) =
      (fieldJac F L D).submatrix (rowEquiv 9 6).symm (rawColEquiv 9 6).symm := by
  have e := map_incidence (Int.castRingHom F) (fun j => h L (D j)) D L
    (fun _ : Fin 9 => rawCamera) rawWorld
  have e' : (incidence (fun j => h L (D j)) D L (fun _ : Fin 9 => rawCamera) rawWorld).map
      (Int.castRingHom F) = fieldJac F L D := by
    rw [e]
    simp only [map_rawCamera, map_rawWorld]
    rfl
  rw [← e']
  rfl

variable [CharZero F]

theorem rank_fieldJacA : (fieldJac F LINES A).rank = 108 := by
  have h := rank_JA F
  rw [JA, map_jac] at h
  exact (Matrix.rank_submatrix _ _ _).symm.trans h

theorem rank_fieldJacB : (fieldJac F DUAL B).rank = 108 := by
  have h := rank_JB F
  rw [JB, map_jac] at h
  exact (Matrix.rank_submatrix _ _ _).symm.trans h

omit [CharZero F] in
theorem surjective_of_rank {L : Lines} {D : Fin 9 → Cam} (h : (fieldJac F L D).rank = 108) :
    Function.Surjective (fieldJac F L D).mulVec := by
  have ht : LinearMap.range (fieldJac F L D).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact h
  exact LinearMap.range_eq_top.mp ht

theorem surjectiveA : Function.Surjective (fieldJac F LINES A).mulVec :=
  surjective_of_rank F (rank_fieldJacA F)

theorem surjectiveB : Function.Surjective (fieldJac F DUAL B).mulVec :=
  surjective_of_rank F (rank_fieldJacB F)

/-- The certificate for six lines. The two worlds have the same ordered images in nine valid
views, both incidence matrices have full row rank 108, the extra view of the first world is valid,
and its equations for a camera on the second world are independent for all 720 matchings. The two
worlds are inequivalent. -/
theorem certificate :
    (∀ v, ∃ (hA : Valid (Camera.mk' _ (rankA F v)) (world F goodC))
      (hB : Valid (Camera.mk' _ (rankB F v)) (world F (goodB 0))), hA.ordered = hB.ordered) ∧
    (fieldJac F LINES A).rank = 108 ∧ (fieldJac F DUAL B).rank = 108 ∧
    Valid (Camera.mk' _ (rankC F)) (world F goodC) ∧
    (∀ π : LinePerm 6, (SixPerm.cameraMatrix (fun i => y F LINES C (π i)) (x F DUAL)).det ≠ 0) ∧
    World.toClass (world F goodC) ≠ World.toClass (world F (goodB 0)) :=
  ⟨fun v => ⟨validA F v, validB F v, ordered_eq F v⟩, rank_fieldJacA F, rank_fieldJacB F, validC F,
    SixPerm.det_cameraMatrix_ne_zero F, SixPerm.worlds_ne F⟩

end Ranks

end Unlabeled.SixCert
