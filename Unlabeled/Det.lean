module

public import Unlabeled.SixPerm
public import Unlabeled.Generic
public import Unlabeled.ImageDimension

@[expose] public section
namespace Unlabeled.Det
open SixPerm (cameraMatrix cameraMatrix_apply)
open Matrix Equiv.Perm

variable {K : Type*} [CommRing K]
  (x : Fin 6 → Fin 2 → Fin 4 → K) (h : Fin 6 → Fin 3 → K)

theorem incidence [IsDomain K] (C : Matrix (Fin 3) (Fin 4) K) (hc : C ≠ 0) :
    (cameraMatrix (fun i => lineVec C (x i)) x).det = 0 :=
  (SixPerm.det_eq_zero_iff _ _).2 ⟨C, hc, fun i => lineVec_dotProduct C (x i)⟩

abbrev rows : Fin 6 × Fin 2 ≃ Fin 12 := finProdFinEquiv
abbrev cols : Fin 3 × Fin 4 ≃ Fin 12 := finProdFinEquiv
abbrev pairIndex : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
abbrev bases : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

theorem relabel (π : Equiv.Perm (Fin 6)) :
    (cameraMatrix (h ∘ π) (x ∘ π)).det = (cameraMatrix h x).det := by
  let p : Equiv.Perm (Fin 6 × Fin 2) := Equiv.prodCongrLeft (fun _ => π)
  let q := (rows.symm.trans p).trans rows
  have hs : sign q = 1 := by
    rw [sign_eq_sign_of_equiv q p rows.symm (by intro i; simp [q])]
    simp [p, sign_prodCongrLeft]
  have e : cameraMatrix (h ∘ π) (x ∘ π) = (cameraMatrix h x).submatrix q id := by
    ext i j
    simp only [submatrix_apply, cameraMatrix_apply, Function.comp_apply, id_eq]
    change _ = h (rows.symm (q i)).1 _ * x (rows.symm (q i)).1 (rows.symm (q i)).2 _
    rw [show rows.symm (q i) = p (rows.symm i) by simp [q]]
    rfl
  rw [e, det_permute, hs]
  simp

theorem scale (a : Fin 6 → K) :
    (cameraMatrix (fun i j => a i * h i j) x).det =
      (∏ i, a i ^ 2) * (cameraMatrix h x).det := by
  let v := fun i => a (rows.symm i).1
  have e : cameraMatrix (fun i j => a i * h i j) x =
      Matrix.of fun i j => v i * cameraMatrix h x i j := by
    ext i j
    simp only [of_apply, cameraMatrix_apply, mul_assoc]
    rfl
  rw [e, det_mul_column, ← Equiv.prod_comp rows v, Fintype.prod_prod_type]
  simp [v, sq]

def edge (i j : Fin 6) : K :=
  (Matrix.of fun r c : Fin 4 =>
    x (if (bases.symm r).1 = 0 then i else j) (bases.symm r).2 c).det

def standard (i : Fin 6) (j : Fin 3) : K :=
  if (pairIndex.symm i).1 = j then 1 else 0

private theorem consecutive :
    (cameraMatrix standard x).det =
      ∏ k : Fin 3, edge x (pairIndex (k,0)) (pairIndex (k,1)) := by
  let e := (Equiv.prodComm (Fin 4) (Fin 3)).trans cols
  let B := fun k : Fin 3 => Matrix.of fun r c : Fin 4 =>
    x (if (bases.symm r).1 = 0 then pairIndex (k,0) else pairIndex (k,1)) (bases.symm r).2 c
  have idx : ∀ r : Fin 4, ∀ k : Fin 3, rows.symm (e (r,k)) =
      ((if (bases.symm r).1 = 0 then pairIndex (k,0) else pairIndex (k,1)), (bases.symm r).2) := by
    unfold e
    decide
  have eq : (cameraMatrix standard x).submatrix e e = blockDiagonal B := by
    ext ⟨r,k⟩ ⟨c,l⟩
    rw [submatrix_apply, cameraMatrix_apply, blockDiagonal_apply]
    change standard (rows.symm (e (r,k))).1 (cols.symm (e (c,l))).1 *
      x (rows.symm (e (r,k))).1 (rows.symm (e (r,k))).2 (cols.symm (e (c,l))).2 = _
    rw [idx, show cols.symm (e (c,l)) = (l,c) by simp [e]]
    by_cases hr : (bases.symm r).1 = 0 <;> simp [standard, B, hr]
  rw [← det_submatrix_equiv_self e, eq, det_blockDiagonal]
  rfl

/-- Equation (4), with the three ordered pairs enumerated by π. -/
theorem matching (π : Equiv.Perm (Fin 6)) :
    (cameraMatrix (standard ∘ π.symm) x).det =
      ∏ k : Fin 3, edge x (π (pairIndex (k,0))) (π (pairIndex (k,1))) := by
  rw [← relabel x _ π, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  exact consecutive (x ∘ π)

theorem matching_ne_zero [IsDomain K] (π : Equiv.Perm (Fin 6))
    (skew : ∀ k : Fin 3, edge x (π (pairIndex (k,0))) (π (pairIndex (k,1))) ≠ 0) :
    (cameraMatrix (standard ∘ π.symm) x).det ≠ 0 := by
  rw [matching]
  exact Finset.prod_ne_zero_iff.mpr fun k _ => skew k

end Unlabeled.Det
