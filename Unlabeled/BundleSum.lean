module

public import Unlabeled.ResidualSystem
public import Unlabeled.HilbertSum
import Mathlib.Tactic.Ring

/-! Alternating dimensions of the two restricted complexes in Proposition 11. -/
@[expose] public noncomputable section
namespace Unlabeled.BundleSum
open Module Bigraded EventualExact KernelComplex ResidualSystem HilbertSum
open scoped Classical

variable {k d m h : ℕ}

theorem piece_dimension (k : ℕ) (hm : h ≤ m) (N M : ℕ) :
    (finrank ℂ ((P k m h).part (N,M)) : ℤ) =
      fiberDim k (m-h) (N+h) (M+h) := by
  rw [finrank_P k (Nat.sub_add_cancel hm),fiberDim]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    (8+i).choose 8 * (8+j).choose 8 * (H k (N+i+h) * H k (M+j+h))) (m-h)]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_right_comm N i h,Nat.add_right_comm M (m-h-i) h]
  simp only [Nat.cast_mul,H,hilbert,mul_assoc]

theorem kernel_dimension (C : Columns k) (m N M : ℕ)
    (he : (C.seq m).ExactIn (N,M)) :
    (finrank ℂ ((C.kernel m).part (N,M)) : ℤ) = kernelAltSum k m N M := by
  let F := fun h : ℕ => (-1 : ℤ)^h * ((3 : ℕ).choose h : ℤ) *
    (finrank ℂ ((P k m h).part (N,M)) : ℤ)
  calc
    _ = ∑ h ∈ Finset.range 4, F h := by
      rw [C.finrank_kernel m he]
      simp only [F,Finset.sum_range_succ,Finset.sum_range_zero]
      norm_num [Nat.choose]
      ring
    _ = ∑ h ∈ Finset.range (min 3 m + 1), F h := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro h hh hn
      simp only [Finset.mem_range] at hh hn
      simp [F,finrank_P_of_lt k (show m < h by omega)]
    _ = _ := by
      unfold kernelAltSum
      refine Finset.sum_congr rfl fun h hh => ?_
      have hm : h ≤ m := by simp only [Finset.mem_range] at hh; omega
      unfold F
      rw [piece_dimension k hm]

theorem faces_card (hm : m ≤ d) :
    Fintype.card (System.Faces d m) = d.choose (d-m) := by
  have e : System.Faces d m ≃ {s : Finset (Fin d) // s.card = d-m} :=
    Equiv.subtypeEquivRight fun s => by omega
  rw [Fintype.card_congr e,Fintype.card_finset_len,Fintype.card_fin]

theorem term_dimension (S : ResidualSystem.System k d) (hm : m ≤ d) (N M : ℕ)
    (he : (S.cols.seq m).ExactIn (N,M)) :
    (finrank ℂ ((S.term m).part (N,M)) : ℤ) =
      (d.choose (d-m) : ℤ) * kernelAltSum k m N M := by
  rw [System.term,GMod.finrank_pi,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    faces_card hm,Nat.cast_mul,kernel_dimension _ _ _ _ he]

section Second
variable {Z : Type} [Finite Z] (S : ResidualSystem.System k d)
    (z : Z → Point k) (v : Z → G → ℂ)

theorem second_sum (N M : ℕ) (he : (S.seq z v).ExactIn (N,M)) :
    ∑ m ∈ Finset.range (d+1), (-1 : ℤ)^m * (finrank ℂ ((S.term m).part (N,M)) : ℤ) =
      (-1 : ℤ)^d * Nat.card Z := by
  let := Fintype.ofFinite Z
  have h := he.sum
  rw [Fin.sum_univ_castSucc] at h
  have hlast : (S.seq z v).obj (Fin.last (d+1)) = GMod.points z d := by
    change S.obj z (d+1) = _
    simp [System.obj]
  have hi (i : Fin (d+1)) : (S.seq z v).obj i.castSucc = S.term i.val := by
    change S.obj z i.val = _
    exact ite_eq_left (Nat.le_of_lt_succ i.isLt)
  let dim := fun A : GMod k => (finrank ℂ (A.part (N,M)) : ℤ)
  change (∑ i : Fin (d+1), (-1 : ℤ)^i.val * dim ((S.seq z v).obj i.castSucc)) +
    (-1 : ℤ)^(d+1) * dim ((S.seq z v).obj (Fin.last (d+1))) = 0 at h
  have hz : dim (GMod.points z d) = (Fintype.card Z : ℤ) := by
    unfold dim
    rw [GMod.finrank_points]
  simp only [hi,hlast,hz] at h
  rw [← Fin.sum_univ_eq_sum_range,Nat.card_eq_fintype_card]
  rw [pow_succ, mul_neg_one,neg_mul,← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

theorem signed_sum (N M : ℕ)
    (hf : ∀ i : Fin (d+1), (S.cols.seq i.val).ExactIn (N,M))
    (he : (S.seq z v).ExactIn (N,M)) :
    ∑ t ∈ Finset.range (d+1), (-1 : ℤ)^t * (d.choose t : ℤ) *
      kernelAltSum k (d-t) N M = (Nat.card Z : ℤ) := by
  rw [← Finset.sum_range_reflect]
  calc
    _ = (-1 : ℤ)^d * ∑ m ∈ Finset.range (d+1),
        (-1 : ℤ)^m * (finrank ℂ ((S.term m).part (N,M)) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hl := Finset.mem_range.mp hm
      have hm' := Nat.le_of_lt_succ hl
      have sign : (-1 : ℤ)^d * (-1 : ℤ)^m = (-1 : ℤ)^(d-m) := by
        rw [← pow_add,show d+m = d-m+2*m by omega,pow_add,pow_mul]
        norm_num
      rw [term_dimension S hm' N M (hf ⟨m,hl⟩),← mul_assoc,sign]
      simp [mul_assoc,Nat.sub_sub_self hm']
    _ = _ := by
      rw [second_sum S z v N M he,← mul_assoc,← mul_pow]
      norm_num
end Second

/-- A common threshold for all exterior terms and the augmentation.
The finite index type of points may be empty. -/
theorem tripleSum_large {Z : Type} [Finite Z]
    (S : ResidualSystem.System k (fiberDeg k)) (z : Z → Point k) (v : Z → G → ℂ)
    (hf : ∀ i : Fin (fiberDeg k + 1), Large (S.cols.seq i.val).ExactIn)
    (he : Large (S.seq z v).ExactIn) :
    ∃ B : ℕ, ∀ N M : ℕ, B ≤ N → B ≤ M → tripleSum k N M = (Nat.card Z : ℤ) := by
  obtain ⟨B,hB⟩ := (Large.all hf).and he
  refine ⟨B,fun N M hN hM => ?_⟩
  obtain ⟨hfirst,hsecond⟩ := hB (N,M) (Int.ofNat_le.mpr hN) (Int.ofNat_le.mpr hM)
  rw [tripleSum_eq_altSum_kernelAltSum]
  exact signed_sum S z v N M hfirst hsecond

section RestrictedPoints
open Restricted
variable {J₀ : Finset (Fin 9)} {x y : Bundle.Tracks ℂ}
    (e : Param (2-J₀.card) J₀ x) (f : Param (2-J₀.card) J₀ y)
    (z : Bundle.Tracks ℂ) (p : Fin 9 → Fin 3) (hJ : J₀.card ≤ 2)
    [Finite (ZeroSet e f z p)]

/-- Only eventual exactness of the restricted second sequence is required.
The first sequences are exact in large degrees by the two base parametrizations. -/
theorem restricted_sum (he : Large (second e f z p hJ).ExactIn) :
    ∃ B : ℕ, ∀ N M : ℕ, B ≤ N → B ≤ M →
      tripleSum (2-J₀.card) N M = (Nat.card (ZeroSet e f z p) : ℤ) := by
  let S : ResidualSystem.System (2-J₀.card) (fiberDeg (2-J₀.card)) :=
    (base e f).system J₀ x y z p hJ
  exact tripleSum_large S (basePoint e f z p) (vector e f z p hJ)
    (fun i => first_large e f i.val) he

theorem restricted_segre (he : Large (second e f z p hJ).ExactIn) :
    (Nat.card (ZeroSet e f z p) : ℤ) =
      Count.bicoeff (2-J₀.card) (2-J₀.card) Count.segre := by
  obtain ⟨B,hB⟩ := restricted_sum e f z p hJ he
  exact eq_bicoeff_segre_of_eventually_const (N₀ := B) (by omega)
    (fun n hn => hB n n hn hn)

end RestrictedPoints
end Unlabeled.BundleSum
