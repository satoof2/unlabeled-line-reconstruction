module

public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# The arithmetic of the nine-line count

This file contains the two elementary ingredients of equation `eq:36` in Proposition 11:

* the coefficients of `u ^ k * v ^ k` in `(1 - u - v) ^ 3 / ((1 - u) ^ 9 * (1 - v) ^ 9)`
  for `k = 2, 1, 0` are `297`, `33`, `1`, and they only depend on the series modulo
  `(u ^ (k + 1), v ^ (k + 1))`;
* a finite set of points with nine base conditions, having these numbers of points through zero,
  one and two prescribed conditions and none through three, has exactly `36`, `225`, `36` points
  satisfying exactly two, one and zero conditions.

Nothing here asserts that the coefficients count zeros of a section. The projective bundle formula,
the simplicity of the zeros and the exclusion of triple base points are hypotheses to be supplied by
the geometric modules.
-/

@[expose] public section

namespace Unlabeled.Count

open PowerSeries

/-! ### Bivariate series -/

/-- Integral power series in `u` and `v`, as series in `v` over series in `u`. -/
abbrev Series := PowerSeries (PowerSeries ℤ)

/-- The first hyperplane class. -/
noncomputable def u : Series := C X

/-- The second hyperplane class. -/
noncomputable def v : Series := X

/-- The coefficient of `u ^ i * v ^ j`. -/
noncomputable def bicoeff (i j : ℕ) : Series →+ ℤ :=
  (coeff (R := ℤ) i).toAddMonoidHom.comp (coeff (R := PowerSeries ℤ) j).toAddMonoidHom

theorem bicoeff_apply (i j : ℕ) (F : Series) : bicoeff i j F = coeff i (coeff j F) := rfl

/-- Multiplication by a monomial shifts the coefficients. -/
theorem bicoeff_monomial_mul (a b i j : ℕ) (F : Series) :
    bicoeff i j (u ^ a * v ^ b * F) = if a ≤ i ∧ b ≤ j then bicoeff (i - a) (j - b) F else 0 := by
  have h : u ^ a * v ^ b * F = C (X ^ a) * (X ^ b * F) := by
    rw [u, v, map_pow, mul_assoc]
  rw [h, bicoeff_apply, coeff_C_mul, coeff_X_pow_mul']
  by_cases hb : b ≤ j
  · simp [hb, bicoeff_apply, coeff_X_pow_mul']
  · simp [hb, coeff_X_pow_mul']

/-- The expansion of `(1 - u) ^ (-9)`. -/
noncomputable def invU : Series := C (mk fun n => ((8 + n).choose 8 : ℤ))

/-- The expansion of `(1 - v) ^ (-9)`. -/
noncomputable def invV : Series := mk fun n => ((8 + n).choose 8 : PowerSeries ℤ)

theorem invU_mul : invU * (1 - u) ^ 9 = 1 := by
  have h := congrArg (C (R := PowerSeries ℤ)) (mk_add_choose_mul_one_sub_pow_eq_one ℤ 8)
  rw [map_mul, map_pow, map_sub, map_one] at h
  exact h

theorem invV_mul : invV * (1 - v) ^ 9 = 1 :=
  mk_add_choose_mul_one_sub_pow_eq_one (PowerSeries ℤ) 8

/-- The product of the two inverse series has product coefficients. -/
theorem bicoeff_invU_mul_invV (i j : ℕ) :
    bicoeff i j (invU * invV) = ((8 + i).choose 8 : ℤ) * ((8 + j).choose 8 : ℤ) := by
  have h : (((8 + j).choose 8 : ℕ) : PowerSeries ℤ) = C (((8 + j).choose 8 : ℕ) : ℤ) := by
    simp
  rw [bicoeff_apply, invU, invV, coeff_C_mul, coeff_mk, h, coeff_mul_C, coeff_mk]

/-- The expansion of `(1 - u - v) ^ 3 / ((1 - u) ^ 9 * (1 - v) ^ 9)`. -/
noncomputable def segre : Series := (1 - u - v) ^ 3 * (invU * invV)

/-- The defining equation of the quotient, without division. -/
theorem segre_mul : segre * ((1 - u) ^ 9 * (1 - v) ^ 9) = (1 - u - v) ^ 3 := by
  calc
    _ = (1 - u - v) ^ 3 * (invU * (1 - u) ^ 9) * (invV * (1 - v) ^ 9) := by
      rw [segre]; ring
    _ = _ := by rw [invU_mul, invV_mul, mul_one, mul_one]

/-- The quotient is the only solution of its defining equation. -/
theorem eq_segre {S : Series}
    (h : S * ((1 - u) ^ 9 * (1 - v) ^ 9) = (1 - u - v) ^ 3) : S = segre := by
  calc
    S = S * (invU * (1 - u) ^ 9) * (invV * (1 - v) ^ 9) := by
      rw [invU_mul, invV_mul, mul_one, mul_one]
    _ = S * ((1 - u) ^ 9 * (1 - v) ^ 9) * (invU * invV) := by ring
    _ = segre := by rw [h, segre]

/-- The trinomial expansion of the numerator. -/
theorem numerator_expansion :
    (1 - u - v) ^ 3 = ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
      ((-1) ^ (a + b) * (Nat.choose 3 a : ℤ) * (Nat.choose (3 - a) b : ℤ)) •
        (u ^ a * v ^ b) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zsmul_eq_mul]
  norm_num [Nat.choose]
  ring

/-- Every coefficient is the convolution of the trinomial and the two negative binomials. -/
theorem bicoeff_segre (i j : ℕ) :
    bicoeff i j segre = ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
      if a ≤ i ∧ b ≤ j then
        (-1) ^ (a + b) * (Nat.choose 3 a : ℤ) * (Nat.choose (3 - a) b : ℤ) *
          (((8 + (i - a)).choose 8 : ℤ) * ((8 + (j - b)).choose 8 : ℤ))
      else 0 := by
  rw [segre, numerator_expansion]
  simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_zsmul, bicoeff_monomial_mul,
    bicoeff_invU_mul_invV, smul_eq_mul, mul_ite, mul_zero]

theorem bicoeff_segre_two : bicoeff 2 2 segre = 297 := by
  rw [bicoeff_segre]; decide

theorem bicoeff_segre_one : bicoeff 1 1 segre = 33 := by
  rw [bicoeff_segre]; decide

theorem bicoeff_segre_zero : bicoeff 0 0 segre = 1 := by
  rw [bicoeff_segre]; decide

/-! ### Truncation -/

/-- The relations in the intersection ring of a product of two projective spaces of dimension
`k`. -/
noncomputable def truncation (k : ℕ) : Ideal Series := Ideal.span {u ^ (k + 1), v ^ (k + 1)}

/-- Elements of the truncation ideal have no coefficient of bidegree at most `(k, k)`. -/
theorem bicoeff_eq_zero_of_mem {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) {F : Series}
    (hF : F ∈ truncation k) : bicoeff i j F = 0 := by
  obtain ⟨A, B, rfl⟩ := Ideal.mem_span_pair.mp hF
  have hu := bicoeff_monomial_mul (k + 1) 0 i j A
  have hv := bicoeff_monomial_mul 0 (k + 1) i j B
  rw [ite_eq_right (by omega), pow_zero, mul_one] at hu
  rw [ite_eq_right (by omega), pow_zero, one_mul] at hv
  rw [map_add, mul_comm A, mul_comm B, hu, hv, add_zero]

/-- Truncation preserves the coefficients of bidegree at most `(k, k)`. -/
theorem bicoeff_eq_of_sub_mem {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) {F G : Series}
    (h : F - G ∈ truncation k) : bicoeff i j F = bicoeff i j G := by
  rw [← sub_eq_zero, ← map_sub]
  exact bicoeff_eq_zero_of_mem hi hj h

/-- An inverse computed modulo the relations suffices to read off the coefficients. -/
theorem bicoeff_eq_segre_of_mod {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) {S : Series}
    (h : S * ((1 - u) ^ 9 * (1 - v) ^ 9) - (1 - u - v) ^ 3 ∈ truncation k) :
    bicoeff i j S = bicoeff i j segre := by
  apply bicoeff_eq_of_sub_mem hi hj
  have h' := (truncation k).mul_mem_right (invU * invV) h
  have e : (S * ((1 - u) ^ 9 * (1 - v) ^ 9) - (1 - u - v) ^ 3) * (invU * invV) = S - segre := by
    calc
      _ = S * (invU * (1 - u) ^ 9) * (invV * (1 - v) ^ 9) -
          (1 - u - v) ^ 3 * (invU * invV) := by ring
      _ = _ := by rw [invU_mul, invV_mul, mul_one, mul_one, segre]
  rwa [e] at h'

/-! ### Reversal of both signs -/

/-- The substitution `u ↦ -u`, `v ↦ -v`. -/
noncomputable def reverse : Series →+* Series :=
  (rescale (-1)).comp (PowerSeries.map (rescale (-1)))

theorem reverse_u : reverse u = -u := by
  have h (f : PowerSeries ℤ) : rescale (-1 : PowerSeries ℤ) (C f) = C f := by
    ext1 n
    rw [coeff_rescale, coeff_C]
    split_ifs with hn <;> simp [hn]
  rw [reverse, u, RingHom.comp_apply, PowerSeries.map_C, h, rescale_neg_one_X, map_neg]

theorem reverse_v : reverse v = -v := by
  rw [reverse, v, RingHom.comp_apply, PowerSeries.map_X, rescale_neg_one_X]

theorem bicoeff_reverse (i j : ℕ) (F : Series) :
    bicoeff i j (reverse F) = (-1) ^ (i + j) * bicoeff i j F := by
  have h : ((-1 : PowerSeries ℤ) ^ j) = C ((-1 : ℤ) ^ j) := by simp
  simp only [bicoeff_apply, reverse, RingHom.comp_apply, coeff_rescale, coeff_map]
  rw [h, coeff_C_mul, coeff_rescale]
  ring

/-- With both signs reversed, the diagonal coefficients are unchanged. -/
theorem bicoeff_eq_segre_of_plus {S : Series}
    (h : S * ((1 + u) ^ 9 * (1 + v) ^ 9) = (1 + u + v) ^ 3) (k : ℕ) :
    bicoeff k k S = bicoeff k k segre := by
  have h' := congrArg reverse h
  simp only [map_mul, map_pow, map_add, map_one, reverse_u, reverse_v, ← sub_eq_add_neg] at h'
  rw [← eq_segre h', bicoeff_reverse, Even.neg_one_pow ⟨k, rfl⟩, one_mul]

/-! ### Inclusion and exclusion -/

section Points

variable {P ι : Type*} [Fintype ι] (Z : Finset P) (base : ι → P → Prop)
  [∀ i p, Decidable (base i p)]

/-- The base conditions satisfied by a point. -/
def baseSet (p : P) : Finset ι := {i | base i p}

@[simp]
theorem mem_baseSet {p : P} {i : ι} : i ∈ baseSet base p ↔ base i p := by
  simp [baseSet]

/-- The points of `Z` satisfying exactly `r` base conditions. -/
def exactly (r : ℕ) : Finset P := {p ∈ Z | (baseSet base p).card = r}

@[simp]
theorem mem_exactly {r : ℕ} {p : P} :
    p ∈ exactly Z base r ↔ p ∈ Z ∧ (baseSet base p).card = r := by
  simp [exactly]

/-- Double counting of points together with `r` of their base conditions. -/
theorem sum_choose_card (r : ℕ) :
    ∑ p ∈ Z, (baseSet base p).card.choose r =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard r, {p ∈ Z | ∀ i ∈ s, base i p}.card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.card_powersetCard]
  trans {s ∈ (Finset.univ : Finset ι).powersetCard r | ∀ i ∈ s, base i p}.card
  swap
  · rw [Finset.card_filter]
    congr!
  congr 1
  ext s
  simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff,
    Finset.mem_univ, implies_true, true_and, mem_baseSet]
  exact and_comm

variable {Z base}

/-- If at most two conditions hold at each point, the prescribed counts determine the exact
ones. -/
theorem exact_counts {a b : ℕ}
    (single : ∀ i, {p ∈ Z | base i p}.card = a)
    (pair : ∀ i j, i ≠ j → {p ∈ Z | base i p ∧ base j p}.card = b)
    (two : ∀ p ∈ Z, (baseSet base p).card ≤ 2) :
    (exactly Z base 2).card = (Fintype.card ι).choose 2 * b ∧
      (exactly Z base 1).card + 2 * (exactly Z base 2).card = Fintype.card ι * a ∧
      (exactly Z base 0).card + (exactly Z base 1).card + (exactly Z base 2).card = Z.card := by
  classical
  have h₁ : ∑ p ∈ Z, (baseSet base p).card = Fintype.card ι * a := by
    have h := sum_choose_card Z base 1
    simpa [Finset.powersetCard_one, single] using h
  have h₂ : ∑ p ∈ Z, (baseSet base p).card.choose 2 = (Fintype.card ι).choose 2 * b := by
    rw [sum_choose_card, Finset.sum_congr rfl (g := fun _ => b), Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    intro s hs
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    simpa using pair i j hij
  refine ⟨?_, ?_, ?_⟩
  · rw [← h₂, exactly, Finset.card_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := two p hp
    interval_cases (baseSet base p).card <;> rfl
  · rw [← h₁, exactly, exactly, Finset.card_filter, Finset.card_filter, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := two p hp
    interval_cases (baseSet base p).card <;> rfl
  · rw [exactly, exactly, exactly, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := two p hp
    interval_cases (baseSet base p).card <;> rfl

/-- Excluding three simultaneous conditions bounds the number of conditions at each point. -/
theorem card_baseSet_le_two
    (triple : ∀ p ∈ Z, ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬(base i p ∧ base j p ∧ base k p)) :
    ∀ p ∈ Z, (baseSet base p).card ≤ 2 := by
  classical
  intro p hp
  by_contra h
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp (not_le.mp h)
  simp only [mem_baseSet] at hi hj hk
  exact triple p hp i j k hij hik hjk ⟨hi, hj, hk⟩

/-- Numerical inclusion and exclusion for the nine base tracks. -/
theorem nine_counts (nine : Fintype.card ι = 9) (total : Z.card = 297)
    (single : ∀ i, {p ∈ Z | base i p}.card = 33)
    (pair : ∀ i j, i ≠ j → {p ∈ Z | base i p ∧ base j p}.card = 1)
    (triple : ∀ p ∈ Z, ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬(base i p ∧ base j p ∧ base k p)) :
    (exactly Z base 2).card = 36 ∧ (exactly Z base 1).card = 225 ∧
      (exactly Z base 0).card = 36 := by
  obtain ⟨h₂, h₁, h₀⟩ := exact_counts single pair (card_baseSet_le_two triple)
  rw [nine] at h₂ h₁
  have : Nat.choose 9 2 = 36 := by decide
  omega

/-- Equation `eq:36`. If the points through `r` prescribed base conditions are counted by the
coefficient of `(u * v) ^ (2 - r)`, exactly `36` points satisfy none of them. The hypotheses are
the geometric input and are not proved here. -/
theorem nine_counts_of_segre (nine : Fintype.card ι = 9)
    (total : (Z.card : ℤ) = bicoeff 2 2 segre)
    (single : ∀ i, ({p ∈ Z | base i p}.card : ℤ) = bicoeff 1 1 segre)
    (pair : ∀ i j, i ≠ j → ({p ∈ Z | base i p ∧ base j p}.card : ℤ) = bicoeff 0 0 segre)
    (triple : ∀ p ∈ Z, ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬(base i p ∧ base j p ∧ base k p)) :
    (exactly Z base 2).card = 36 ∧ (exactly Z base 1).card = 225 ∧
      (exactly Z base 0).card = 36 := by
  simp only [bicoeff_segre_two, bicoeff_segre_one, bicoeff_segre_zero] at total single pair
  exact nine_counts nine (by exact_mod_cast total) (fun i => by exact_mod_cast single i)
    (fun i j hij => by exact_mod_cast pair i j hij) triple

/-- The ordinary points are those satisfying none of the base conditions. -/
theorem mem_exactly_zero {p : P} : p ∈ exactly Z base 0 ↔ p ∈ Z ∧ ∀ i, ¬base i p := by
  simp [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]

end Points

end Unlabeled.Count
