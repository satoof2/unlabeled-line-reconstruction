module

public import Unlabeled.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Large-degree Hilbert sum for Proposition 11

This module proves the purely numerical identity used in the bigraded exact-sequence proof of
Proposition 11: for `k = 0, 1, 2` and `d = 14 + 2 * k`, if the integer triple sum `tripleSum k n n`
takes a constant value `c` on five consecutive natural numbers (in particular, for all sufficiently
large `n`), then `c = Count.bicoeff k k Count.segre` (namely `1`, `33`, `297`).

No exactness at degree `0` is assumed, and no identification with the number of zeros of a section
is asserted here; those belong to the geometric modules (`BundleRelation`, `Push`).
-/

@[expose] public section

namespace Unlabeled.HilbertSum

/-! ### Basic definitions -/

/-- The fixed fiber degree `d = 14 + 2k` for `k = 0, 1, 2`. -/
def fiberDeg (k : ℕ) : ℕ := 14 + 2 * k

/-- The Hilbert function `H_k(n) = choose (n + k) k` of `ℙ^k`, valued in `ℤ`. -/
def hilbert (k n : ℕ) : ℤ := ((n + k).choose k : ℤ)

/-- The `(N, M)` bidegree dimension of the fiber polynomial space `P_m`. -/
def fiberDim (k m N M : ℕ) : ℤ :=
  ∑ p ∈ Finset.range (m + 1),
    ((8 + p).choose 8 : ℤ) * ((8 + (m - p)).choose 8 : ℤ) *
      hilbert k (N + p) * hilbert k (M + (m - p))

/-- The alternating sum of the first exact sequence at fiber degree `m` and bidegree `(N, M)`. -/
def kernelAltSum (k m N M : ℕ) : ℤ :=
  ∑ h ∈ Finset.range (min 3 m + 1),
    (-1 : ℤ) ^ h * ((3 : ℕ).choose h : ℤ) * fiberDim k (m - h) (N + h) (M + h)

/-- A single summand of the triple sum at `(t, h, p)` and bidegree `(N, M)`. -/
def term (k t h p N M : ℕ) : ℤ :=
  (-1 : ℤ) ^ (t + h) * ((fiberDeg k).choose t : ℤ) * ((3 : ℕ).choose h : ℤ) *
    ((8 + p).choose 8 : ℤ) * ((8 + (fiberDeg k - t - h - p)).choose 8 : ℤ) *
    hilbert k (N + p + h) * hilbert k (M + (fiberDeg k - t - h - p) + h)

/-- The integer triple sum obtained by substituting the first exact sequence into the second. -/
def tripleSum (k N M : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (fiberDeg k + 1),
    ∑ h ∈ Finset.range (min 3 (fiberDeg k - t) + 1),
      ∑ p ∈ Finset.range (fiberDeg k - t - h + 1),
        term k t h p N M

/-- The signed subtotal of `tripleSum` for a fixed exterior degree `h ∈ {0, 1, 2, 3}`. -/
def subtotalByH (k h N M : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (fiberDeg k - h + 1),
    ∑ p ∈ Finset.range (fiberDeg k - t - h + 1),
      term k t h p N M

/-! ### Structural identities -/

/-- `tripleSum` equals the alternating sum over `t` of `kernelAltSum` at fiber degree `d - t`. -/
theorem tripleSum_eq_altSum_kernelAltSum (k N M : ℕ) :
    tripleSum k N M =
      ∑ t ∈ Finset.range (fiberDeg k + 1),
        (-1 : ℤ) ^ t * ((fiberDeg k).choose t : ℤ) *
          kernelAltSum k (fiberDeg k - t) N M := by
  unfold tripleSum kernelAltSum fiberDim term
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hN : N + h + p = N + p + h := by omega
  have hM : M + h + (fiberDeg k - t - h - p) = M + (fiberDeg k - t - h - p) + h := by omega
  rw [hN, hM, pow_add]
  ring

/-- Reordering the outer two sums groups `tripleSum` by `h = 0, 1, 2, 3`. -/
theorem tripleSum_eq_sum_subtotalByH (k N M : ℕ) :
    tripleSum k N M = ∑ h ∈ Finset.range 4, subtotalByH k h N M := by
  unfold tripleSum subtotalByH
  have hd : 3 ≤ fiberDeg k := by unfold fiberDeg; omega
  let f : ℕ → ℕ → ℤ := fun t h =>
    ∑ p ∈ Finset.range (fiberDeg k - t - h + 1), term k t h p N M
  change (∑ t ∈ Finset.range (fiberDeg k + 1),
      ∑ h ∈ Finset.range (min 3 (fiberDeg k - t) + 1), f t h) =
    ∑ h ∈ Finset.range 4, ∑ t ∈ Finset.range (fiberDeg k - h + 1), f t h
  have hL :
      (∑ t ∈ Finset.range (fiberDeg k + 1),
          ∑ h ∈ Finset.range (min 3 (fiberDeg k - t) + 1), f t h) =
        ∑ t ∈ Finset.range (fiberDeg k + 1),
          ∑ h ∈ Finset.range 4, if h ≤ fiberDeg k - t then f t h else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext h
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have hR :
      (∑ h ∈ Finset.range 4, ∑ t ∈ Finset.range (fiberDeg k - h + 1), f t h) =
        ∑ h ∈ Finset.range 4,
          ∑ t ∈ Finset.range (fiberDeg k + 1), if h ≤ fiberDeg k - t then f t h else 0 := by
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [Finset.mem_range] at hh
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [hL, hR, Finset.sum_comm]

/-! ### Degree-at-most-4 polynomiality on the diagonal `N = M = n` -/

theorem hilbert_zero (m : ℕ) : hilbert 0 m = 1 := by
  simp [hilbert]

theorem hilbert_one (m : ℕ) : hilbert 1 m = (m : ℤ) + 1 := by
  simp [hilbert, Nat.choose_one_right]

theorem two_mul_hilbert_two (m : ℕ) :
    2 * hilbert 2 m = ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
  unfold hilbert
  have hnat : 2 * (m + 2).choose 2 = (m + 1) * (m + 2) := by
    have h1 := Nat.choose_two_right (m + 2)
    have h2 : 2 ∣ (m + 2) * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      · exact ⟨(2 * r + 3) * (r + 1), by ring⟩
    have hsub : m + 2 - 1 = m + 1 := rfl
    rw [h1, hsub, Nat.mul_div_cancel' h2]
    ring
  exact_mod_cast hnat

/-- After clearing the denominator `4`, each Hilbert product on the diagonal is a polynomial in `n`
of degree at most `4` with integer coefficients. -/
theorem four_mul_hilbert_mul_eq_poly {k : ℕ} (hk : k ≤ 2) (a b : ℕ) :
    ∃ c₀ c₁ c₂ c₃ c₄ : ℤ, ∀ n : ℕ,
      4 * (hilbert k (n + a) * hilbert k (n + b)) =
        c₀ + c₁ * (n : ℤ) + c₂ * (n : ℤ) ^ 2 + c₃ * (n : ℤ) ^ 3 + c₄ * (n : ℤ) ^ 4 := by
  interval_cases k
  · refine ⟨4, 0, 0, 0, 0, fun n => ?_⟩
    simp [hilbert_zero]
  · refine ⟨4 * ((a : ℤ) + 1) * ((b : ℤ) + 1), 4 * ((a : ℤ) + (b : ℤ) + 2), 4, 0, 0, fun n => ?_⟩
    simp only [hilbert_one, Nat.cast_add]
    ring
  · let A : ℤ := (a : ℤ) + 1
    let B : ℤ := (b : ℤ) + 1
    refine ⟨A * (A + 1) * B * (B + 1),
      (2 * A + 1) * B * (B + 1) + A * (A + 1) * (2 * B + 1),
      B * (B + 1) + (2 * A + 1) * (2 * B + 1) + A * (A + 1),
      (2 * A + 1) + (2 * B + 1),
      1, fun n => ?_⟩
    have hmul :
        4 * (hilbert 2 (n + a) * hilbert 2 (n + b)) =
          (2 * hilbert 2 (n + a)) * (2 * hilbert 2 (n + b)) := by ring
    rw [hmul, two_mul_hilbert_two, two_mul_hilbert_two]
    simp only [Nat.cast_add, A, B]
    ring

private theorem sum_poly_deg4 {α : Type*} (s : Finset α) (f : α → ℕ → ℤ)
    (hf : ∀ x ∈ s, ∃ c₀ c₁ c₂ c₃ c₄ : ℤ, ∀ n : ℕ,
      f x n = c₀ + c₁ * (n : ℤ) + c₂ * (n : ℤ) ^ 2 + c₃ * (n : ℤ) ^ 3 + c₄ * (n : ℤ) ^ 4) :
    ∃ a₀ a₁ a₂ a₃ a₄ : ℤ, ∀ n : ℕ,
      ∑ x ∈ s, f x n =
        a₀ + a₁ * (n : ℤ) + a₂ * (n : ℤ) ^ 2 + a₃ * (n : ℤ) ^ 3 + a₄ * (n : ℤ) ^ 4 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 0, 0, 0, 0, fun n => by simp⟩
  | @insert x s hx ih =>
    obtain ⟨c₀, c₁, c₂, c₃, c₄, hfx⟩ := hf x (Finset.mem_insert_self x s)
    obtain ⟨a₀, a₁, a₂, a₃, a₄, hfs⟩ :=
      ih fun y hy => hf y (Finset.mem_insert_of_mem hy)
    refine ⟨c₀ + a₀, c₁ + a₁, c₂ + a₂, c₃ + a₃, c₄ + a₄, fun n => ?_⟩
    rw [Finset.sum_insert hx, hfx n, hfs n]
    ring

/-- After multiplying by `4`, the diagonal triple sum `tripleSum k n n` is a polynomial in `n`
of degree at most `4` with integer coefficients. -/
theorem four_mul_tripleSum_diag_eq_poly {k : ℕ} (hk : k ≤ 2) :
    ∃ a₀ a₁ a₂ a₃ a₄ : ℤ, ∀ n : ℕ,
      4 * tripleSum k n n =
        a₀ + a₁ * (n : ℤ) + a₂ * (n : ℤ) ^ 2 + a₃ * (n : ℤ) ^ 3 + a₄ * (n : ℤ) ^ 4 := by
  unfold tripleSum
  simp_rw [Finset.mul_sum]
  refine sum_poly_deg4 _ _ fun t _ => ?_
  refine sum_poly_deg4 _ _ fun h _ => ?_
  refine sum_poly_deg4 _ _ fun p _ => ?_
  obtain ⟨c₀, c₁, c₂, c₃, c₄, hpoly⟩ :=
    four_mul_hilbert_mul_eq_poly hk (p + h) ((fiberDeg k - t - h - p) + h)
  let w : ℤ :=
    (-1 : ℤ) ^ (t + h) * ((fiberDeg k).choose t : ℤ) * ((3 : ℕ).choose h : ℤ) *
      ((8 + p).choose 8 : ℤ) * ((8 + (fiberDeg k - t - h - p)).choose 8 : ℤ)
  refine ⟨w * c₀, w * c₁, w * c₂, w * c₃, w * c₄, fun n => ?_⟩
  have hterm :
      4 * term k t h p n n =
        w * (4 * (hilbert k (n + (p + h)) * hilbert k (n + ((fiberDeg k - t - h - p) + h)))) := by
    unfold term
    have h1 : n + p + h = n + (p + h) := by omega
    have h2 : n + (fiberDeg k - t - h - p) + h = n + ((fiberDeg k - t - h - p) + h) := by omega
    rw [h1, h2]
    dsimp only [w]
    ring
  rw [hterm, hpoly n]
  ring

/-! ### Reduction from five consecutive points to `n = 0` -/

/-- A degree-at-most-4 integer polynomial taking a constant value `C` at five consecutive integers
is identically equal to `C`. -/
theorem deg4_eq_const_of_five_consecutive {a₀ a₁ a₂ a₃ a₄ C n₀ : ℤ}
    (h0 : a₀ + a₁ * n₀ + a₂ * n₀ ^ 2 + a₃ * n₀ ^ 3 + a₄ * n₀ ^ 4 = C)
    (h1 : a₀ + a₁ * (n₀ + 1) + a₂ * (n₀ + 1) ^ 2 + a₃ * (n₀ + 1) ^ 3 + a₄ * (n₀ + 1) ^ 4 = C)
    (h2 : a₀ + a₁ * (n₀ + 2) + a₂ * (n₀ + 2) ^ 2 + a₃ * (n₀ + 2) ^ 3 + a₄ * (n₀ + 2) ^ 4 = C)
    (h3 : a₀ + a₁ * (n₀ + 3) + a₂ * (n₀ + 3) ^ 2 + a₃ * (n₀ + 3) ^ 3 + a₄ * (n₀ + 3) ^ 4 = C)
    (h4 : a₀ + a₁ * (n₀ + 4) + a₂ * (n₀ + 4) ^ 2 + a₃ * (n₀ + 4) ^ 3 + a₄ * (n₀ + 4) ^ 4 = C) :
    a₀ = C ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ a₄ = 0 := by
  have hd4 : 24 * a₄ = 0 := by linear_combination h4 - 4 * h3 + 6 * h2 - 4 * h1 + h0
  have ha4 : a₄ = 0 := by omega
  subst ha4
  have hd3 : 6 * a₃ = 0 := by linear_combination h3 - 3 * h2 + 3 * h1 - h0
  have ha3 : a₃ = 0 := by omega
  subst ha3
  have hd2 : 2 * a₂ = 0 := by linear_combination h2 - 2 * h1 + h0
  have ha2 : a₂ = 0 := by omega
  subst ha2
  have ha1 : a₁ = 0 := by linear_combination h1 - h0
  subst ha1
  have ha0 : a₀ = C := by linear_combination h0
  exact ⟨ha0, rfl, rfl, rfl, rfl⟩

/-- If `tripleSum k n n` equals `c` on five consecutive natural numbers, then `c = tripleSum k 0 0`. -/
theorem eq_tripleSum_zero_of_five_consecutive {k : ℕ} (hk : k ≤ 2) {c : ℤ} {n₀ : ℕ}
    (h : ∀ i < 5, tripleSum k (n₀ + i) (n₀ + i) = c) :
    c = tripleSum k 0 0 := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄, hpoly⟩ := four_mul_tripleSum_diag_eq_poly hk
  have hi : ∀ i : ℕ, i < 5 →
      a₀ + a₁ * ((n₀ : ℤ) + i) + a₂ * ((n₀ : ℤ) + i) ^ 2 +
        a₃ * ((n₀ : ℤ) + i) ^ 3 + a₄ * ((n₀ : ℤ) + i) ^ 4 = 4 * c := by
    intro i hi
    have hp := hpoly (n₀ + i)
    rw [h i hi] at hp
    push_cast at hp
    exact hp.symm
  have h0 : a₀ + a₁ * (n₀ : ℤ) + a₂ * (n₀ : ℤ) ^ 2 + a₃ * (n₀ : ℤ) ^ 3 + a₄ * (n₀ : ℤ) ^ 4 = 4 * c := by
    simpa using hi 0 (by omega)
  have h1 := hi 1 (by omega)
  have h2 := hi 2 (by omega)
  have h3 := hi 3 (by omega)
  have h4 := hi 4 (by omega)
  obtain ⟨ha0, _, _, _, _⟩ := deg4_eq_const_of_five_consecutive h0 h1 h2 h3 h4
  have hz := hpoly 0
  simp only [Nat.cast_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), add_zero] at hz
  omega

/-- If `tripleSum k n n` equals `c` for all sufficiently large `n`, then `c = tripleSum k 0 0`. -/
theorem eq_tripleSum_zero_of_eventually_const {k : ℕ} (hk : k ≤ 2) {c : ℤ} {N₀ : ℕ}
    (h : ∀ n ≥ N₀, tripleSum k n n = c) :
    c = tripleSum k 0 0 :=
  eq_tripleSum_zero_of_five_consecutive hk (n₀ := N₀) fun i _ => h (N₀ + i) (by omega)

/-! ### Exact evaluation at `N = M = 0` via signed `h`-subtotals -/

private def fastChoose : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k + 1 => fastChoose n k * (n - k) / (k + 1)

private theorem fastChoose_eq_choose (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    rw [fastChoose, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def fastRangeSum : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => fastRangeSum n f + f n

private theorem fastRangeSum_eq_sum_range (n : ℕ) (f : ℕ → ℤ) :
    fastRangeSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [fastRangeSum]
  | succ n ih => rw [fastRangeSum, ih, Finset.sum_range_succ]

private def fastSubtotalByH (k h : ℕ) : ℤ :=
  fastRangeSum (fiberDeg k - h + 1) fun t =>
    fastRangeSum (fiberDeg k - t - h + 1) fun p =>
      (-1 : ℤ) ^ (t + h) * (fastChoose (fiberDeg k) t : ℤ) * (fastChoose 3 h : ℤ) *
        (fastChoose (8 + p) 8 : ℤ) *
        (fastChoose (8 + (fiberDeg k - t - h - p)) 8 : ℤ) *
        (fastChoose (p + h + k) k : ℤ) *
        (fastChoose ((fiberDeg k - t - h - p) + h + k) k : ℤ)

private theorem fastSubtotalByH_eq_subtotalByH (k h : ℕ) :
    fastSubtotalByH k h = subtotalByH k h 0 0 := by
  unfold fastSubtotalByH subtotalByH term hilbert
  rw [fastRangeSum_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [fastRangeSum_eq_sum_range]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [fastChoose_eq_choose, zero_add]

theorem subtotalByH_two_zero : subtotalByH 2 0 0 0 = 1604394 := by
  rw [← fastSubtotalByH_eq_subtotalByH]; decide

theorem subtotalByH_two_one : subtotalByH 2 1 0 0 = -4325238 := by
  rw [← fastSubtotalByH_eq_subtotalByH]; decide

theorem subtotalByH_two_two : subtotalByH 2 2 0 0 = 3868641 := by
  rw [← fastSubtotalByH_eq_subtotalByH]; decide

theorem subtotalByH_two_three : subtotalByH 2 3 0 0 = -1147500 := by
  rw [← fastSubtotalByH_eq_subtotalByH]; decide

theorem tripleSum_two_zero : tripleSum 2 0 0 = 297 := by
  rw [tripleSum_eq_sum_subtotalByH]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    subtotalByH_two_zero, subtotalByH_two_one, subtotalByH_two_two, subtotalByH_two_three]
  norm_num

theorem subtotalByH_one_zero : subtotalByH 1 0 0 0 = 57545 := by
  rw [← fastSubtotalByH_eq_subtotalByH]; decide

theorem subtotalByH_one_one : subtotalByH 1 1 0 0 = -149232 := by
  rw [← fastSubtotalByH_eq_subtotalByH]; decide

theorem subtotalByH_one_two : subtotalByH 1 2 0 0 = 127980 := by
  rw [← fastSubtotalByH_eq_subtotalByH]; decide

theorem subtotalByH_one_three : subtotalByH 1 3 0 0 = -36260 := by
  rw [← fastSubtotalByH_eq_subtotalByH]; decide

theorem tripleSum_one_zero : tripleSum 1 0 0 = 33 := by
  rw [tripleSum_eq_sum_subtotalByH]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    subtotalByH_one_zero, subtotalByH_one_one, subtotalByH_one_two, subtotalByH_one_three]
  norm_num

theorem subtotalByH_zero_zero : subtotalByH 0 0 0 0 = 680 := by
  rw [← fastSubtotalByH_eq_subtotalByH]; decide

theorem subtotalByH_zero_one : subtotalByH 0 1 0 0 = -1680 := by
  rw [← fastSubtotalByH_eq_subtotalByH]; decide

theorem subtotalByH_zero_two : subtotalByH 0 2 0 0 = 1365 := by
  rw [← fastSubtotalByH_eq_subtotalByH]; decide

theorem subtotalByH_zero_three : subtotalByH 0 3 0 0 = -364 := by
  rw [← fastSubtotalByH_eq_subtotalByH]; decide

theorem tripleSum_zero_zero : tripleSum 0 0 0 = 1 := by
  rw [tripleSum_eq_sum_subtotalByH]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    subtotalByH_zero_zero, subtotalByH_zero_one, subtotalByH_zero_two, subtotalByH_zero_three]
  norm_num

/-! ### Connection to `Count.bicoeff k k Count.segre` -/

theorem tripleSum_two_zero_eq_segre : tripleSum 2 0 0 = Count.bicoeff 2 2 Count.segre := by
  rw [tripleSum_two_zero, Count.bicoeff_segre_two]

theorem tripleSum_one_zero_eq_segre : tripleSum 1 0 0 = Count.bicoeff 1 1 Count.segre := by
  rw [tripleSum_one_zero, Count.bicoeff_segre_one]

theorem tripleSum_zero_zero_eq_segre : tripleSum 0 0 0 = Count.bicoeff 0 0 Count.segre := by
  rw [tripleSum_zero_zero, Count.bicoeff_segre_zero]

theorem tripleSum_zero_eq_segre {k : ℕ} (hk : k ≤ 2) :
    tripleSum k 0 0 = Count.bicoeff k k Count.segre := by
  interval_cases k
  · exact tripleSum_zero_zero_eq_segre
  · exact tripleSum_one_zero_eq_segre
  · exact tripleSum_two_zero_eq_segre

/-- Main theorem (5-point version): for `k ≤ 2`, if `tripleSum k n n = c` on five consecutive
natural numbers, then `c = Count.bicoeff k k Count.segre`. -/
theorem eq_bicoeff_segre_of_five_consecutive {k : ℕ} (hk : k ≤ 2) {c : ℤ} {n₀ : ℕ}
    (h : ∀ i < 5, tripleSum k (n₀ + i) (n₀ + i) = c) :
    c = Count.bicoeff k k Count.segre := by
  rw [eq_tripleSum_zero_of_five_consecutive hk h, tripleSum_zero_eq_segre hk]

/-- Main theorem (eventual-constancy version): for `k ≤ 2`, if `tripleSum k n n = c` for all
sufficiently large `n`, then `c = Count.bicoeff k k Count.segre`. -/
theorem eq_bicoeff_segre_of_eventually_const {k : ℕ} (hk : k ≤ 2) {c : ℤ} {N₀ : ℕ}
    (h : ∀ n ≥ N₀, tripleSum k n n = c) :
    c = Count.bicoeff k k Count.segre := by
  rw [eq_tripleSum_zero_of_eventually_const hk h, tripleSum_zero_eq_segre hk]

end Unlabeled.HilbertSum
