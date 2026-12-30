module

public import Unlabeled.Count
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# The numerical recurrence for the degrees in Proposition 11

Let `chern` be the formal quotient `(1 - u) ^ 9 * (1 - v) ^ 9 / (1 - u - v) ^ 3`. Integers `D a b`
for `a, b ≤ k` with `D 0 0 = 1` whose convolution with the coefficients of `chern` vanishes in
every other bidegree at most `(k, k)` are the coefficients of `Count.segre`.

* `series_mod` is the congruence for the generating polynomial of `D` modulo
  `(u ^ (k + 1), v ^ (k + 1))`, and `diagonal_eq_segre` reads off `D k k`;
* `recurrence_of_relation` derives the recurrence from one relation of degree `15` in a commutative
  ring with an additive map to `ℤ`. No independence of the classes is assumed.

The variables `u` and `v` are formal and distinct from the classes `x` and `y` in that ring. The
relation, the nilpotence of the classes and the normalization `D 0 0 = 1` are hypotheses to be
supplied by the geometric modules.
-/

@[expose] public section

namespace Unlabeled.DegreeRecurrence

open Unlabeled.Count PowerSeries

/-! ### Coefficients and truncation -/

/-- The coefficients of a product are the convolution of the coefficients. -/
theorem bicoeff_mul (a b : ℕ) (F G : Series) :
    bicoeff a b (F * G) = ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
      bicoeff p q F * bicoeff (a - p) (b - q) G := by
  rw [bicoeff_apply, coeff_mul, map_sum, Finset.sum_comm,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem bicoeff_one (a b : ℕ) : bicoeff a b 1 = if a = 0 ∧ b = 0 then 1 else 0 := by
  rw [bicoeff_apply, coeff_one]
  by_cases hb : b = 0 <;> simp [hb, coeff_one]

/-- The truncation ideal consists of the series without coefficients of bidegree at most
`(k, k)`. -/
theorem mem_truncation_iff {k : ℕ} {F : Series} :
    F ∈ truncation k ↔ ∀ i ≤ k, ∀ j ≤ k, bicoeff i j F = 0 := by
  refine ⟨fun h i hi j hj => bicoeff_eq_zero_of_mem hi hj h, fun h => ?_⟩
  have hdvd (j : ℕ) (hj : j ≤ k) : ∃ g : PowerSeries ℤ, coeff j F = X ^ (k + 1) * g :=
    X_pow_dvd_iff.mpr fun i hi => h i (by omega) j hj
  choose! g hg using hdvd
  obtain ⟨B, hB⟩ : (X : Series) ^ (k + 1) ∣ F - u ^ (k + 1) * mk g := by
    refine X_pow_dvd_iff.mpr fun j hj => ?_
    rw [map_sub, u, ← map_pow, coeff_C_mul, coeff_mk, hg j (by omega), sub_self]
  refine Ideal.mem_span_pair.mpr ⟨mk g, B, ?_⟩
  rw [v, mul_comm B, ← hB]
  ring

/-! ### The formal total Chern class -/

/-- The inverse of `(1 - u - v) ^ 3`. -/
noncomputable def invW : Series := invOfUnit ((1 - u - v) ^ 3) (invOneSubPow ℤ 3)⁻¹

theorem mul_invW : (1 - u - v) ^ 3 * invW = 1 := by
  refine mul_invOfUnit _ _ ?_
  rw [map_pow, map_sub, map_sub, map_one, u, v, constantCoeff_C, constantCoeff_X, sub_zero]
  rfl

/-- The expansion of `(1 - u) ^ 9 * (1 - v) ^ 9 / (1 - u - v) ^ 3`. -/
noncomputable def chern : Series := (1 - u) ^ 9 * (1 - v) ^ 9 * invW

/-- The defining equation of the quotient, without division. -/
theorem chern_mul : chern * (1 - u - v) ^ 3 = (1 - u) ^ 9 * (1 - v) ^ 9 := by
  rw [chern, mul_assoc, mul_comm invW, mul_invW, mul_one]

/-- The quotient is the only solution of its defining equation. -/
theorem eq_chern {C : Series} (h : C * (1 - u - v) ^ 3 = (1 - u) ^ 9 * (1 - v) ^ 9) :
    C = chern := by
  rw [chern, ← h, mul_assoc, mul_invW, mul_one]

theorem chern_mul_segre : chern * segre = 1 := by
  calc
    chern * segre = chern * (1 - u - v) ^ 3 * (invU * invV) := by rw [segre]; ring
    _ = (invU * (1 - u) ^ 9) * (invV * (1 - v) ^ 9) := by rw [chern_mul]; ring
    _ = 1 := by rw [invU_mul, invV_mul, mul_one]

/-- The constant term is `1`. -/
theorem bicoeff_chern_zero : bicoeff 0 0 chern = 1 := by
  have h := congrArg (bicoeff 0 0) chern_mul_segre
  simpa [bicoeff_mul, bicoeff_segre_zero, bicoeff_one] using h

/-! ### The recurrence -/

/-- The normalized recurrence in bidegrees at most `(k, k)`. -/
structure Recurrence (k : ℕ) (D : ℕ → ℕ → ℤ) : Prop where
  /-- The normalization. -/
  zero : D 0 0 = 1
  /-- The convolution with the coefficients of `chern` vanishes in positive degree. -/
  conv : ∀ a ≤ k, ∀ b ≤ k, 0 < a + b →
    ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
      bicoeff p q chern * D (a - p) (b - q) = 0

/-- The generating polynomial of `D` in bidegrees at most `(k, k)`. -/
noncomputable def series (k : ℕ) (D : ℕ → ℕ → ℤ) : Series :=
  ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1), D a b • (u ^ a * v ^ b)

theorem bicoeff_monomial (a b i j : ℕ) :
    bicoeff i j (u ^ a * v ^ b) = if a = i ∧ b = j then 1 else 0 := by
  rw [← mul_one (u ^ a * v ^ b), bicoeff_monomial_mul, bicoeff_one]
  split_ifs <;> first | rfl | omega

theorem bicoeff_series {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (D : ℕ → ℕ → ℤ) :
    bicoeff i j (series k D) = D i j := by
  simp only [series, map_sum, map_zsmul, bicoeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

variable {k : ℕ} {D : ℕ → ℕ → ℤ}

/-- The generating polynomial inverts the formal total Chern class modulo the relations. -/
theorem chern_mul_series_mod (h : Recurrence k D) : chern * series k D - 1 ∈ truncation k := by
  refine mem_truncation_iff.mpr fun a ha b hb => ?_
  have e : bicoeff a b (chern * series k D) = ∑ p ∈ Finset.range (a + 1),
      ∑ q ∈ Finset.range (b + 1), bicoeff p q chern * D (a - p) (b - q) := by
    rw [bicoeff_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [bicoeff_series (by omega) (by omega)]
  rw [map_sub, e, bicoeff_one]
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp [bicoeff_chern_zero, h.zero]
  · rw [h.conv a ha b hb (by omega)]
    simp [h0]

/-- The congruence `S * (1 - u) ^ 9 * (1 - v) ^ 9 ≡ (1 - u - v) ^ 3` modulo
`(u ^ (k + 1), v ^ (k + 1))`. -/
theorem series_mod (h : Recurrence k D) :
    series k D * ((1 - u) ^ 9 * (1 - v) ^ 9) - (1 - u - v) ^ 3 ∈ truncation k := by
  have e : series k D * ((1 - u) ^ 9 * (1 - v) ^ 9) - (1 - u - v) ^ 3 =
      (chern * series k D - 1) * (1 - u - v) ^ 3 := by
    rw [← chern_mul]; ring
  rw [e]
  exact Ideal.mul_mem_right _ _ (chern_mul_series_mod h)

/-- The recurrence determines all the numbers in its range. -/
theorem eq_segre_of_recurrence (h : Recurrence k D) {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) :
    D a b = bicoeff a b segre := by
  rw [← bicoeff_series ha hb D]
  exact bicoeff_eq_segre_of_mod ha hb (series_mod h)

/-- The last number is the diagonal coefficient. -/
theorem diagonal_eq_segre (h : Recurrence k D) : D k k = bicoeff k k segre :=
  eq_segre_of_recurrence h le_rfl le_rfl

theorem diagonal_two (h : Recurrence 2 D) : D 2 2 = 297 :=
  (diagonal_eq_segre h).trans bicoeff_segre_two

theorem diagonal_one (h : Recurrence 1 D) : D 1 1 = 33 :=
  (diagonal_eq_segre h).trans bicoeff_segre_one

/-- The coefficients of `segre` satisfy the recurrence, so its hypotheses are consistent. -/
theorem recurrence_segre (k : ℕ) : Recurrence k fun a b => bicoeff a b segre where
  zero := bicoeff_segre_zero
  conv a _ b _ hab := by
    rw [← bicoeff_mul, chern_mul_segre, bicoeff_one, ite_eq_right (by omega)]

/-! ### From a relation in a ring to the recurrence -/

section Ring

variable {A : Type*} [CommRing A] (x y ξ : A) (deg : A →+ ℤ)

/-- The part of degree `i` of `chern`, evaluated at two classes. -/
noncomputable def chernPart (i : ℕ) : A :=
  ∑ p ∈ Finset.antidiagonal i, bicoeff p.1 p.2 chern • (x ^ p.1 * y ^ p.2)

/-- The mixed degrees, with total exponent `14 + 2 * k`. -/
def mixedDegree (k a b : ℕ) : ℤ := deg (x ^ (k - a) * y ^ (k - b) * ξ ^ (14 + a + b))

variable {x y ξ deg}

/-- The degree `15` relation and the vanishing of the powers of the two classes imply the
recurrence for the mixed degrees. The bound on `k` ensures `a + b ≤ 15`. -/
theorem recurrence_of_relation (hk : k ≤ 7) (hx : x ^ (k + 1) = 0) (hy : y ^ (k + 1) = 0)
    (rel : ∑ i ∈ Finset.range 16, chernPart x y i * ξ ^ (15 - i) = 0)
    (norm : deg (x ^ k * y ^ k * ξ ^ 14) = 1) :
    Recurrence k (mixedDegree x y ξ deg k) where
  zero := by simpa [mixedDegree] using norm
  conv a ha b hb hab := by
    let m : A := x ^ (k - a) * y ^ (k - b) * ξ ^ (a + b - 1)
    let f : ℕ × ℕ → ℤ := fun p =>
      bicoeff p.1 p.2 chern * deg (m * (x ^ p.1 * y ^ p.2 * ξ ^ (15 - (p.1 + p.2))))
    have hzero (p : ℕ × ℕ) (hp : ¬(p.1 ≤ a ∧ p.2 ≤ b)) : f p = 0 := by
      have : m * (x ^ p.1 * y ^ p.2 * ξ ^ (15 - (p.1 + p.2))) =
          x ^ (k - a + p.1) * y ^ (k - b + p.2) *
            (ξ ^ (a + b - 1) * ξ ^ (15 - (p.1 + p.2))) := by
        simp only [m, pow_add]; ring
      simp only [f, this]
      rcases not_and_or.mp hp with h | h
      · rw [pow_eq_zero_of_le (by omega) hx]; simp
      · rw [pow_eq_zero_of_le (by omega) hy]; simp
    have hsum : ∑ i ∈ Finset.range 16, ∑ p ∈ Finset.antidiagonal i, f p = 0 := by
      have h := congrArg (fun z => deg (m * z)) rel
      simp only [mul_zero, map_zero, Finset.mul_sum, map_sum] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [chernPart, Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      simp only [f, hp, smul_mul_assoc, mul_smul_comm, map_zsmul, smul_eq_mul]
    rw [← Finset.sum_product', ← hsum,
      ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
        (t := Finset.range 16)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      trans ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = i, f p
      · refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        obtain ⟨⟨h₁, h₂⟩, -⟩ := hp
        simp only [f, mixedDegree]
        congr 2
        rw [show k - (a - p.1) = k - a + p.1 by omega,
          show k - (b - p.2) = k - b + p.2 by omega,
          show 14 + (a - p.1) + (b - p.2) = a + b - 1 + (15 - (p.1 + p.2)) by omega]
        simp only [m, pow_add]; ring
      · refine Finset.sum_subset (fun p hp => ?_) fun p hp hn => hzero p fun h => hn ?_
        · exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega⟩, Finset.mem_antidiagonal.mp hp⟩
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      omega

/-- Under the same hypotheses the top power of `ξ` has degree the diagonal coefficient. -/
theorem degree_eq_segre (hk : k ≤ 7) (hx : x ^ (k + 1) = 0) (hy : y ^ (k + 1) = 0)
    (rel : ∑ i ∈ Finset.range 16, chernPart x y i * ξ ^ (15 - i) = 0)
    (norm : deg (x ^ k * y ^ k * ξ ^ 14) = 1) :
    deg (ξ ^ (14 + 2 * k)) = bicoeff k k segre := by
  rw [← diagonal_eq_segre (recurrence_of_relation hk hx hy rel norm), mixedDegree]
  simp [two_mul, add_assoc]

end Ring

end Unlabeled.DegreeRecurrence
