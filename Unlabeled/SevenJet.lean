module

public import Unlabeled.JetInput
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two differential tests for seven lines (Lemma 8, appendix)

The inputs, their ranks, the normalized kernels `H7, R7, K7, V7, Z7` and all denominators come from
`Unlabeled.JetInput`.

* Test (A). `D7 t` is the variation of the bordered matrix `S7 = [J E]` when entry `t` of the last
  camera moves. It contains the raw derivative of the cross products of the last view
  (`J7_move`). With `H S = [0 I]` and `δH S = -(H D)` the matrix `varA7 L t = δR K` is the
  variation of the first conormal block. For the directions `0, 4` and the flattened columns
  `0, 12` its minor is `775314` modulo `p`.
* Test (B). `dU7 k, dT7 k` are the variations of the image and camera blocks of the first view, with
  the representatives `h` fixed (`U7_move, T7_move`). On the kernel of `F7` the matrix
  `varB7 L v = Z (δU U⁻¹ T - δT)` has upper left entry `747319` modulo `p` at the generator.

The residues are those of the normalized matrices, before any scale. The witnesses below are
checked by the kernel against the integer matrices. The conclusions in characteristic zero use the
common scales of `Unlabeled.KernelScale`. The matrices here are defined algebraically. Their
identification with derivatives of the imaging map and of the conormal spaces is not part of this
file.
-/

@[expose] public section

namespace Unlabeled.SevenJet

open Modular KernelScale JetInput Matrix

/-! ### Variations of the blocks -/

section Variation

variable {R : Type*} [CommRing R] {ι ν γ κ : Type*}

/-- The linear part of `C x₀ × C x₁` when `C` moves in the direction `E`. -/
def lineVecDir (C E : Matrix (Fin 3) (Fin 4) R) (x : Fin 2 → Fin 4 → R) : Fin 3 → R :=
  (E *ᵥ x 0) ⨯₃ (C *ᵥ x 1) + (C *ᵥ x 0) ⨯₃ (E *ᵥ x 1)

theorem lineVec_move (C E : Matrix (Fin 3) (Fin 4) R) (x : Fin 2 → Fin 4 → R) (e : R) :
    lineVec (C + e • E) x = lineVec C x + e • lineVecDir C E x + e ^ 2 • lineVec E x := by
  simp only [lineVec, lineVecDir, Matrix.add_mulVec, Matrix.smul_mulVec, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul, sq]
  abel

/-- The linear part of the incidence matrix when the cameras move in the directions `E`. The
representatives are the raw cross products and move as well. -/
def incidenceDir [DecidableEq ι] (C E : ι → Matrix (Fin 3) (Fin 4) R) (x : ν → Fin 2 → Fin 4 → R)
    (dC : ι → γ → Matrix (Fin 3) (Fin 4) R) (dx : κ → ν → Fin 2 → Fin 4 → R) :
    Matrix (IncRow ι ν) (IncCol ι γ κ) R :=
  incidence (fun j i => lineVecDir (C j) (E j) (x i)) C x dC dx +
    incidence (fun j i => lineVec (C j) (x i)) E x 0 dx

/-- The incidence matrix along a line in the space of cameras. All higher terms are explicit. -/
theorem incidence_move [DecidableEq ι] (C E : ι → Matrix (Fin 3) (Fin 4) R)
    (x : ν → Fin 2 → Fin 4 → R) (dC : ι → γ → Matrix (Fin 3) (Fin 4) R)
    (dx : κ → ν → Fin 2 → Fin 4 → R) (e : R) :
    incidence (fun j i => lineVec (C j + e • E j) (x i)) (fun j => C j + e • E j) x dC dx =
      incidence (fun j i => lineVec (C j) (x i)) C x dC dx + e • incidenceDir C E x dC dx +
        e ^ 2 • (incidence (fun j i => lineVec (E j) (x i)) C x dC dx +
          incidence (fun j i => lineVecDir (C j) (E j) (x i)) E x 0 dx) +
        e ^ 3 • incidence (fun j i => lineVec (E j) (x i)) E x 0 dx := by
  ext ⟨j, i, s⟩ (⟨j', g⟩ | k)
  · by_cases hj : j = j'
    · subst hj
      simp only [incidenceDir, Matrix.add_apply, Matrix.smul_apply, incidence_camera_self,
        cameraBlock, Matrix.of_apply, lineVec_move, add_dotProduct, smul_dotProduct, smul_eq_mul,
        Pi.zero_apply, Matrix.zero_mulVec, dotProduct_zero]
      ring
    · simp [incidenceDir, incidence_camera_of_ne _ _ _ _ _ hj]
  · simp only [incidenceDir, Matrix.add_apply, Matrix.smul_apply, incidence_world, worldBlock,
      Matrix.of_apply, lineVec_move, add_dotProduct, smul_dotProduct, smul_eq_mul,
      Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    ring

/-- The camera block with fixed representatives is affine in the lines. -/
theorem cameraBlock_move (h : ν → Fin 3 → R) (x y : ν → Fin 2 → Fin 4 → R)
    (dC : γ → Matrix (Fin 3) (Fin 4) R) (e : R) :
    cameraBlock h (x + e • y) dC = cameraBlock h x dC + e • cameraBlock h y dC := by
  ext ⟨i, s⟩ g
  simp only [cameraBlock, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul]

theorem imageBlock_move [DecidableEq ν] (r : ν → Fin 3) (C E : Matrix (Fin 3) (Fin 4) R)
    (x y : ν → Fin 2 → Fin 4 → R) (e : R) :
    imageBlock r (C + e • E) (x + e • y) =
      imageBlock r C x + e • (imageBlock r E x + imageBlock r C y) +
        e ^ 2 • imageBlock r E y := by
  ext ⟨i, s⟩ ⟨i', t⟩
  by_cases hi : i = i'
  · simp only [imageBlock_apply, Matrix.add_apply, Matrix.smul_apply, hi, ite_true, Pi.add_apply,
      Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      smul_eq_mul]
    ring
  · simp [imageBlock_apply, hi]

end Variation

/-- An entry of a matrix, as an element of `α`. -/
def entry {α : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) α) (i : Fin m) (j : Fin n) : α := A i j

/-- Equality of matrices with decidable entries. -/
theorem eq_of_entries {α : Type*} {m n : ℕ} {A B : Matrix (Fin m) (Fin n) α}
    (h : ∀ i j, entry A i j = entry B i j) : A = B := Matrix.ext h

/-! ### The integer matrices of the seven line example -/

/-- The seven lines of the input. -/
def x7 : Fin (5 + 2) → Fin 2 → Fin 4 → ℤ :=
  normLines (t := 2) fun i => world ((normVarEquiv 2 i).castLE (by decide))

/-- The five cameras of the input. -/
def C7 (j : Fin 5) : Matrix (Fin 3) (Fin 4) ℤ := normCamera (cameras j)

/-- Only the last camera moves, in the direction of its entry `t`. -/
def lastDir (t : Fin 11) (j : Fin 5) : Matrix (Fin 3) (Fin 4) ℤ :=
  if j = 4 then normCameraDir t else 0

/-- The numbering of rows and columns of `J7`. -/
def number7 (M : Matrix (IncRow (Fin 5) (Fin (5 + 2))) (IncCol (Fin 5) (Fin 11) (NormVar 2)) ℤ) :
    Matrix (Fin 70) (Fin 68) ℤ :=
  M.submatrix (rowEquiv 5 (5 + 2)).symm (normColEquiv 5 2).symm

/-- The incidence matrix of five cameras `C` with the seven lines of the input. -/
def jac7 (C : Fin 5 → Matrix (Fin 3) (Fin 4) ℤ) : Matrix (Fin 70) (Fin 68) ℤ :=
  number7 (incidence (fun j i => lineVec (C j) (x7 i)) C x7 (fun _ => normCameraDir) normWorldDir)

theorem jac7_C7 : jac7 C7 = J7 := rfl

/-- The variation of `J7` when entry `t` of the last camera moves. -/
def dJ7 (t : Fin 11) : Matrix (Fin 70) (Fin 68) ℤ :=
  number7 (incidenceDir C7 (lastDir t) x7 (fun _ => normCameraDir) normWorldDir)

/-- `dJ7 t` is the linear coefficient of the incidence matrix along the motion of the last
camera. -/
theorem J7_move (t : Fin 11) : ∃ Q P : Matrix (Fin 70) (Fin 68) ℤ, ∀ e : ℤ,
    jac7 (fun j => C7 j + e • lastDir t j) = J7 + e • dJ7 t + e ^ 2 • Q + e ^ 3 • P := by
  refine ⟨number7 (incidence (fun j i => lineVec (lastDir t j) (x7 i)) C7 x7
      (fun _ => normCameraDir) normWorldDir +
        incidence (fun j i => lineVecDir (C7 j) (lastDir t j) (x7 i)) (lastDir t) x7 0
          normWorldDir),
    number7 (incidence (fun j i => lineVec (lastDir t j) (x7 i)) (lastDir t) x7 0 normWorldDir),
    fun e => ?_⟩
  rw [← jac7_C7]
  exact congrArg number7 (incidence_move C7 (lastDir t) x7 (fun _ => normCameraDir) normWorldDir e)

/-- The variation `[δJ 0]` of `S7`. -/
def D7 (t : Fin 11) : Matrix (Fin 70) (Fin 70) ℤ := bordered (dJ7 t) 0 split7.symm

/-- The right hand side `[0 I]`. -/
def B7 : Matrix (Fin 2) (Fin 70) ℤ := bordered 0 1 split7.symm

/-- The rows of the first view. -/
def view7 : Fin 14 → Fin 70 := Fin.castLE (by decide)

/-- The image part of the first view with numbered rows and columns. -/
def U7n : Matrix (Fin 14) (Fin 14) ℤ :=
  U7.submatrix (finProdFinEquiv (m := 5 + 2) (n := 2)).symm
    (finProdFinEquiv (m := 5 + 2) (n := 2)).symm

/-- The direction of the first camera for variable `k` of the first four views. -/
def camDir (k : Fin 57) : Matrix (Fin 3) (Fin 4) ℤ :=
  Sum.elim (fun q : Fin 4 × Fin 11 => if q.1 = 0 then normCameraDir q.2 else 0) (fun _ => 0)
    ((normColEquiv 4 2).symm k)

/-- The direction of the lines for variable `k` of the first four views. -/
def lineDir (k : Fin 57) : Fin (5 + 2) → Fin 2 → Fin 4 → ℤ :=
  Sum.elim (fun _ : Fin 4 × Fin 11 => 0) (fun w => normWorldDir w) ((normColEquiv 4 2).symm k)

/-- The camera part of the first view, with the representatives `h` of the input fixed. -/
def camPart (x : Fin (5 + 2) → Fin 2 → Fin 4 → ℤ) : Matrix (Fin 14) (Fin 11) ℤ :=
  (cameraBlock (fun i => lineVec (C7 0) (x7 i)) x normCameraDir).submatrix
    (finProdFinEquiv (m := 5 + 2) (n := 2)).symm id

/-- The image part of the first view. The third coordinate of each `h` is held fixed. -/
def imgPart (C : Matrix (Fin 3) (Fin 4) ℤ) (x : Fin (5 + 2) → Fin 2 → Fin 4 → ℤ) :
    Matrix (Fin 14) (Fin 14) ℤ :=
  (imageBlock (fun _ => 2) C x).submatrix (finProdFinEquiv (m := 5 + 2) (n := 2)).symm
    (finProdFinEquiv (m := 5 + 2) (n := 2)).symm

/-- The variation of the camera part. The camera directions do not contribute. -/
def dT7 (k : Fin 57) : Matrix (Fin 14) (Fin 11) ℤ := camPart (lineDir k)

/-- The variation of the image part. -/
def dU7 (k : Fin 57) : Matrix (Fin 14) (Fin 14) ℤ :=
  imgPart (camDir k) x7 + imgPart (C7 0) (lineDir k)

theorem imgPart_input : imgPart (C7 0) x7 = U7n := rfl

theorem camPart_input : camPart x7 = T7v0 := eq_of_entries (by decide +kernel)

theorem T7_move (k : Fin 57) (e : ℤ) : camPart (x7 + e • lineDir k) = T7v0 + e • dT7 k := by
  rw [← camPart_input, camPart, cameraBlock_move]
  rfl

theorem U7_move (k : Fin 57) (e : ℤ) :
    imgPart (C7 0 + e • camDir k) (x7 + e • lineDir k) =
      U7n + e • dU7 k + e ^ 2 • imgPart (camDir k) (lineDir k) := by
  rw [← imgPart_input, imgPart, imageBlock_move]
  rfl

/-! ### The normalized solutions over a field -/

section Solutions

variable (L : Type*) [Field L]

/-- `δH` in the direction `t`, the solution of `δH S = -(H [δJ 0])`. -/
noncomputable def dH7 (t : Fin 11) : Matrix (Fin 2) (Fin 70) L :=
  -(H7 L * (D7 t).map (Int.cast : ℤ → L)) * (S7.map (Int.cast : ℤ → L))⁻¹

/-- The matrix `δR K` of test (A) in the direction `t`. -/
noncomputable def varA7 (t : Fin 11) : Matrix (Fin 2) (Fin 12) L :=
  (dH7 L t).submatrix id view7 * K7 L

/-- The matrices `δR K` flattened in row order, one row for each direction. -/
noncomputable def flatA7 : Matrix (Fin 11) (Fin (2 * 12)) L :=
  of fun t q => varA7 L t (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

/-- Directions `0, 4` and flattened columns `0, 12`. -/
noncomputable def minorA7 : Matrix (Fin 2) (Fin 2) L := (flatA7 L).submatrix ![0, 4] ![0, 12]

/-- The matrix `Z (δU U⁻¹ T - δT)` of test (B) in the direction `v`. -/
noncomputable def varB7 (v : Fin 57 → L) : Matrix (Fin 3) (Fin 11) L :=
  Z7 L * ((∑ k, v k • (dU7 k).map (Int.cast : ℤ → L)) *
      ((U7n.map (Int.cast : ℤ → L))⁻¹ * T7v0.map (Int.cast : ℤ → L)) -
    ∑ k, v k • (dT7 k).map (Int.cast : ℤ → L))

variable {L}

theorem S7_map : S7.map (Int.cast : ℤ → L) = bordered (J7.map (Int.cast : ℤ → L))
    ((1 : Matrix (Fin 70) (Fin 70) L).submatrix id (split7 ∘ Sum.inr)) split7.symm := by
  rw [S7, bordered_map]
  congr 1
  ext i j
  simp [Matrix.one_apply]

theorem B7_map : B7.map (Int.cast : ℤ → L) = bordered 0 1 split7.symm := by
  rw [B7, bordered_map]
  congr 1 <;> ext i j <;> simp [Matrix.one_apply]

theorem D7_map (t : Fin 11) : (D7 t).map (Int.cast : ℤ → L) =
    bordered ((dJ7 t).map (Int.cast : ℤ → L)) 0 split7.symm := by
  rw [D7, bordered_map]
  congr 1
  ext i j
  simp

theorem H7_mul_S7 (u : Units7 L) :
    H7 L * S7.map (Int.cast : ℤ → L) = B7.map (Int.cast : ℤ → L) := by
  rw [S7_map, B7_map, mul_bordered_eq_unit_iff]
  refine ⟨u.kernels.2.1, ?_⟩
  rw [← (normalized7 L).2.1]
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem dH7_mul_S7 (u : Units7 L) (t : Fin 11) : dH7 L t * S7.map (Int.cast : ℤ → L) =
    -(H7 L * (D7 t).map (Int.cast : ℤ → L)) := by
  rw [dH7, Matrix.mul_assoc, nonsing_inv_mul _ u.s, Matrix.mul_one]

/-- `δH` is the derivative of `H J = 0` under the normalization `H E = I`. -/
theorem dH7_spec (u : Units7 L) (t : Fin 11) :
    dH7 L t * J7.map (Int.cast : ℤ → L) = -(H7 L * (dJ7 t).map (Int.cast : ℤ → L)) ∧
      dH7 L t * (1 : Matrix (Fin 70) (Fin 70) L).submatrix id (split7 ∘ Sum.inr) = 0 := by
  have h := dH7_mul_S7 u t
  rw [S7_map, D7_map] at h
  exact (mul_bordered_eq_deriv_iff _ _ _ _ _ _).mp h

/-- The solution of test (A) in the form of `Unlabeled.KernelScale`. -/
noncomputable def solA7 (u : Units7 L) : SolutionA (S7.map (Int.cast : ℤ → L))
    (B7.map Int.cast) (fun t => (D7 t).map Int.cast) view7 kSplit7 where
  H := H7 L
  H_mul := H7_mul_S7 u
  dH := dH7 L
  dH_mul := dH7_mul_S7 u
  K := K7 L
  mul_K := u.kernels.2.2.1
  K_free := (normalized7 L).2.2.1

/-- The first column of `δR K`, from a solution of `S X = K₀` with the first column `K₀` of the
kernel extended by zero. -/
theorem varA7_col (u : Units7 L) (t : Fin 11) {X : Matrix (Fin 70) (Fin 1) L}
    (hX : S7.map (Int.cast : ℤ → L) * X = (1 : Matrix (Fin 70) (Fin 70) L).submatrix id view7 *
      (K7 L).submatrix id fun _ : Fin 1 => 0) (i : Fin 2) :
    varA7 L t i 0 = (-(H7 L * (D7 t).map (Int.cast : ℤ → L) * X)) i 0 :=
  congrFun (congrFun ((solA7 u).value_submatrix_eq t (fun _ : Fin 1 => 0) hX) i) 0

theorem U7n_isUnit (u : Units7 L) : IsUnit (U7n.map (Int.cast : ℤ → L)).det := by
  have h : U7n.map (Int.cast : ℤ → L) = (U7.map (Int.cast : ℤ → L)).submatrix
      (finProdFinEquiv (m := 5 + 2) (n := 2)).symm
      (finProdFinEquiv (m := 5 + 2) (n := 2)).symm := rfl
  rw [h, det_submatrix_equiv_self]
  exact u.u

/-- The solution of test (B) in the form of `Unlabeled.KernelScale`. -/
noncomputable def solB7 (u : Units7 L) : SolutionB (F7.map (Int.cast : ℤ → L)) vSplit7
    (T7v0.map Int.cast) zSplit7 (U7n.map Int.cast) where
  V := V7 L
  mul_V := u.kernels.1
  V_free := (normalized7 L).1
  Z := Z7 L
  Z_mul := u.kernels.2.2.2
  Z_free := (normalized7 L).2.2.2
  Y := (U7n.map (Int.cast : ℤ → L))⁻¹ * T7v0.map (Int.cast : ℤ → L)
  mul_Y := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ (U7n_isUnit u), Matrix.one_mul]

theorem solB7_value (u : Units7 L) : (solB7 u).value (fun k => (dT7 k).map Int.cast)
    (fun k => (dU7 k).map Int.cast) 0 = varB7 L fun k => V7 L k 0 := rfl

theorem solA7_value (u : Units7 L) (t : Fin 11) : (solA7 u).value t = varA7 L t := rfl

theorem solA7_pivot (u : Units7 L) :
    (pivot ((solA7 u).H.submatrix id view7) kSplit7).det ≠ 0 := u.k.ne_zero

theorem minorA7_apply (a i : Fin 2) : minorA7 L a i = varA7 L (![0, 4] a) i 0 := by
  have h : ∀ i : Fin 2, finProdFinEquiv.symm ((![0, 12] : Fin 2 → Fin (2 * 12)) i) =
      ((i, 0) : Fin 2 × Fin 12) := by decide
  rw [minorA7, submatrix_apply, flatA7, of_apply, h]

theorem minorA7_eq : minorA7 L =
    of fun a i : Fin 2 => (fun x : Fin 11 × Fin 2 × Fin 12 => varA7 L x.1 x.2.1 x.2.2)
      ((![0, 4] : Fin 2 → Fin 11) a, i, 0) := by
  ext a i
  exact minorA7_apply a i

theorem varB7_smul (c : L) (v : Fin 57 → L) : varB7 L (c • v) = c • varB7 L v := by
  simp only [varB7, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Matrix.smul_mul,
    ← smul_sub, Matrix.mul_smul]

/-- The kernel of `F7` is the line spanned by the column of `V7`. -/
theorem eq_smul_V7 (u : Units7 L) {v : Fin 57 → L}
    (hv : F7.map (Int.cast : ℤ → L) *ᵥ v = 0) : v = v 56 • fun k => V7 L k 0 := by
  have h0 : F7.map (Int.cast : ℤ → L) * replicateCol Unit v = 0 := by
    ext i j
    exact congrFun hv i
  have h := eq_kernelMat_mul _ vSplit7 u.v h0
  ext k
  have hk := congrFun (congrFun h k) ()
  rw [Matrix.mul_apply, Fin.sum_univ_one] at hk
  exact hk.trans (mul_comm _ _)

end Solutions

/-! ### Checks modulo `p` -/

section Checks

open Elimination

/-- Linear combination of packed rows with the coefficients of a witness. -/
def comb : List ℕ → List ℕ → ℕ
  | a :: l, r :: rs => comb l rs + a * r
  | _, _ => 0

theorem dig_zero {B : ℕ} (hB : 0 < B) (j : ℕ) : dig B 0 j = 0 := by
  simpa [pack] using dig_pack hB [] (by simp) j

/-- No digit overflows, so the digits of the combination are the combinations of the digits. -/
theorem dig_comb {p B n : ℕ} (hB : 0 < B) : ∀ (l rs : List ℕ), l.length = rs.length →
    (∀ a ∈ l, a ≤ p) → (∀ r ∈ rs, ∀ j < n, dig B r j ≤ p) → l.length * (p * p) < B →
    ∀ j < n, dig B (comb l rs) j = ∑ i ∈ Finset.range l.length, l.getD i 0 * dig B (rs.getD i 0) j ∧
      dig B (comb l rs) j ≤ l.length * (p * p)
  | [], _, _, _, _, _, j, _ => by simp [comb, dig_zero hB]
  | a :: l, [], h, _, _, _, _, _ => by simp at h
  | a :: l, r :: rs, h, ha, hr, hb, j, hj => by
    have hlen : l.length = rs.length := by simpa using h
    have hb' : l.length * (p * p) + p * p < B := by
      rw [List.length_cons, Nat.succ_mul] at hb
      exact hb
    have ih := dig_comb (n := n) hB l rs hlen (fun b hb => ha b (List.mem_cons_of_mem _ hb))
      (fun s hs => hr s (List.mem_cons_of_mem _ hs)) (by omega)
    have hm : ∀ k < n, a * dig B r k ≤ p * p := fun k hk =>
      Nat.mul_le_mul (ha a List.mem_cons_self) (hr r List.mem_cons_self k hk)
    have hd : dig B (comb l rs + a * r) j = dig B (comb l rs) j + a * dig B r j :=
      dig_add_mul hB a j _ _ fun k hk =>
        (Nat.add_le_add (ih k (by omega)).2 (hm k (by omega))).trans_lt hb'
    refine ⟨?_, ?_⟩
    · rw [comb, hd, (ih j hj).1, List.length_cons, Finset.sum_range_succ']
      simp
    · rw [comb, hd, List.length_cons, Nat.succ_mul]
      exact Nat.add_le_add (ih j hj).2 (hm j hj)

/-- The matrix with the listed rows. -/
def ofL {l m : ℕ} (W : List (List ℕ)) : Matrix (Fin l) (Fin m) ℤ :=
  of fun i k => (((W.getD i []).getD k 0 : ℕ) : ℤ)

theorem ofL_cast {l m : ℕ} (W : List (List ℕ)) (i : Fin l) (k : Fin m) :
    ((ofL W i k : ℤ) : ZMod certPrime) = (((W.getD i []).getD k 0 : ℕ) : ZMod certPrime) :=
  Int.cast_natCast _

/-- The congruence `W A = C` modulo `p`. Each row of `A` is packed once, and each row of the
product is a combination of these numerals. -/
def Cong {l m n : ℕ} (W : List (List ℕ)) (A : Matrix (Fin m) (Fin n) ℤ)
    (C : Matrix (Fin l) (Fin n) ℤ) : Prop :=
  ∀ i : Fin l, (W.getD i []).length = m ∧ (∀ a ∈ W.getD i [], a ≤ certPrime) ∧
    redRow certPrime radix n (comb (W.getD i []) (List.ofFn (packRow certPrime radix A))) =
      packRow certPrime radix C i

instance {l m n : ℕ} (W : List (List ℕ)) (A : Matrix (Fin m) (Fin n) ℤ)
    (C : Matrix (Fin l) (Fin n) ℤ) : Decidable (Cong W A C) :=
  inferInstanceAs (Decidable (∀ _ : Fin l, _ ∧ _ ∧ _))

theorem Cong.mul_eq {l m n : ℕ} {W : List (List ℕ)} {A : Matrix (Fin m) (Fin n) ℤ}
    {C : Matrix (Fin l) (Fin n) ℤ} (h : Cong W A C) (hm : m ≤ 108) :
    (ofL W : Matrix (Fin l) (Fin m) ℤ).map (Int.cast : ℤ → ZMod certPrime) *
      A.map (Int.cast : ℤ → ZMod certPrime) = C.map (Int.cast : ℤ → ZMod certPrime) := by
  have hp : 0 < certPrime := by norm_num
  have hpB : certPrime ≤ radix := by norm_num
  have hB : 0 < radix := hp.trans_le hpB
  ext i j
  obtain ⟨hl, ha, he⟩ := h i
  have hb : (W.getD i []).length * (certPrime * certPrime) < radix := by
    rw [hl]
    exact (Nat.le_add_left _ _).trans_lt (radix_bound hm)
  have hc := (dig_comb (n := n) hB (W.getD i []) (List.ofFn (packRow certPrime radix A))
    (by simpa using hl) ha (fun r hr k hk => by
      obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hr
      rw [dig_packRow hp hpB A q ⟨k, hk⟩]
      exact (residue_lt hp _).le) hb j j.isLt).1
  have hj : ((dig radix (redRow certPrime radix n (comb (W.getD i [])
      (List.ofFn (packRow certPrime radix A)))) j : ℕ) : ZMod certPrime) =
        ((dig radix (packRow certPrime radix C i) j : ℕ) : ZMod certPrime) := by rw [he]
  rw [dig_redRow hp hpB _ _ _ j.isLt, ZMod.natCast_mod, hc, dig_packRow hp hpB, residue_cast hp,
    hl, Finset.sum_range, Nat.cast_sum] at hj
  rw [Matrix.mul_apply, Matrix.map_apply, ← hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (List.ofFn (packRow certPrime radix A)).getD k 0 = packRow certPrime radix A k := by
    simp [List.getD]
  rw [hk, dig_packRow hp hpB, Nat.cast_mul, residue_cast hp, Matrix.map_apply, Matrix.map_apply,
    ofL_cast]

/-- The transposed form, for products with a matrix of columns. -/
theorem Cong.mul_eq_transpose {l m n : ℕ} {W : List (List ℕ)} {A : Matrix (Fin n) (Fin m) ℤ}
    {C : Matrix (Fin n) (Fin l) ℤ} (h : Cong W Aᵀ Cᵀ) (hm : m ≤ 108) :
    A.map (Int.cast : ℤ → ZMod certPrime) *
      (ofL W : Matrix (Fin l) (Fin m) ℤ)ᵀ.map (Int.cast : ℤ → ZMod certPrime) =
        C.map (Int.cast : ℤ → ZMod certPrime) := by
  rw [← transpose_inj, transpose_mul]
  exact h.mul_eq hm

/-- A dot product of natural numbers modulo `p`. -/
def dotN {n : ℕ} (f g : Fin n → ℕ) : ℕ := (List.ofFn fun i => f i * g i).sum % certPrime

theorem dotN_cast {n : ℕ} (f g : Fin n → ℕ) :
    (dotN f g : ZMod certPrime) = ∑ i, (f i : ZMod certPrime) * (g i : ZMod certPrime) := by
  rw [dotN, ZMod.natCast_mod, List.sum_ofFn, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => Nat.cast_mul _ _

theorem zero_cast {l n : ℕ} : (0 : Matrix (Fin l) (Fin n) ℤ).map
    (Int.cast : ℤ → ZMod certPrime) = 0 := by
  ext i j
  simp

/-! The lists below are witnesses. Rows of `vL, yL, xL` are columns of the matrices. -/

/-- The kernel of `F7`. -/
private def vL : List (List ℕ) := 
  [[155594, 928238, 898398, 176726, 298060, 535244, 287946, 952941, 795149, 265441, 357642,
     447987, 714434, 147851, 104265, 478701, 582523, 26553, 900352, 137435, 571710, 321300,
     998451, 138333, 864911, 900667, 5756, 190741, 297484, 707779, 442439, 288886, 260751, 477032,
     232377, 425110, 574378, 945109, 520284, 336529, 897031, 297350, 95239, 12785, 314909, 562353,
     985521, 660452, 288329, 434771, 207170, 809422, 82123, 847815, 176892, 957046, 1]]

/-- The left kernel of `T7v0`. -/
private def zL : List (List ℕ) := 
  [[988187, 185076, 565872, 44731, 225685, 286076, 906776, 33479, 184125, 749054, 589428, 1, 0,
     0],
    [243242, 440393, 743663, 356908, 433570, 35767, 534757, 60282, 46667, 335445, 767502, 0, 1,
     0],
    [189725, 949930, 153666, 692829, 990148, 796361, 443133, 332704, 715836, 760954, 147524, 0,
     0, 1]]

/-- The columns of `U⁻¹ T`. -/
private def yL : List (List ℕ) := 
  [[285678, 857154, 0, 0, 143365, 142699, 262866, 129733, 634880, 594292, 608678, 660878,
     497851, 250570],
    [142889, 428567, 0, 0, 999559, 111, 390474, 695876, 507440, 735663, 878266, 365218, 744626,
     626678],
    [0, 0, 167120, 833169, 143365, 142699, 525732, 259466, 951588, 895695, 460813, 565241,
     774733, 116683],
    [0, 0, 166262, 833455, 999559, 111, 952367, 479371, 486459, 875142, 687020, 965203, 982799,
     5060],
    [857125, 571435, 0, 0, 142669, 642918, 129699, 787701, 594221, 152684, 660592, 481181,
     250756, 815979],
    [428590, 285712, 0, 0, 165, 749961, 695961, 14411, 735906, 60522, 365363, 416516, 626890,
     569266],
    [0, 0, 833168, 166729, 142669, 642918, 259398, 575399, 895441, 129307, 565257, 256837,
     116315, 911012],
    [0, 0, 833486, 166623, 165, 749961, 479796, 72055, 877602, 123791, 967080, 786276, 6042,
     586460],
    [13, 1000000, 0, 0, 32, 999993, 108, 999965, 239, 999918, 320, 999897, 999935, 18],
    [999992, 2, 0, 0, 999975, 7, 999958, 12, 999816, 58, 999962, 8, 999833, 53],
    [0, 0, 19, 999996, 32, 999993, 216, 999927, 1486, 999466, 952, 999643, 782, 999740]]

/-- The left kernel frame of `J7`. -/
private def hL : List (List ℕ) := 
  [[976932, 381622, 349597, 590848, 266182, 965018, 740331, 680036, 291225, 440009, 964665,
     979841, 440836, 588655, 411119, 511590, 299074, 200793, 550088, 581559, 336008, 127617,
     797866, 907439, 932802, 665897, 644411, 47119, 112195, 793610, 120806, 203820, 619377,
     906737, 900989, 35702, 419391, 4603, 393917, 79767, 161605, 376686, 355641, 422629, 52880,
     989757, 870217, 924066, 84924, 916022, 46281, 766864, 666428, 133835, 858100, 443156, 204155,
     201250, 925691, 224278, 143443, 462395, 68871, 660274, 297049, 569929, 610961, 819652, 1, 0],
    [400045, 837548, 501301, 407112, 801954, 74191, 750961, 497215, 423580, 661658, 830311,
     305690, 695456, 810717, 420521, 950783, 567230, 571377, 130068, 776707, 235551, 177581,
     488940, 245454, 960776, 378984, 468934, 681552, 971985, 152791, 653184, 3410, 767148, 697041,
     459233, 409254, 496781, 88214, 253446, 566028, 542883, 838580, 180139, 620055, 704590,
     254223, 170601, 722809, 979917, 494475, 977699, 885157, 968185, 926315, 432985, 490978,
     201714, 338952, 597254, 557269, 671752, 450899, 384581, 273433, 263265, 660235, 756446,
     790355, 0, 1]]

/-- The first block of the frame. -/
private def rL : List (List ℕ) := 
  [[976932, 381622, 349597, 590848, 266182, 965018, 740331, 680036, 291225, 440009, 964665,
     979841, 440836, 588655],
    [400045, 837548, 501301, 407112, 801954, 74191, 750961, 497215, 423580, 661658, 830311,
     305690, 695456, 810717]]

/-- The kernel of the first block. -/
private def kL : List (List ℕ) := 
  [[819309, 70441, 216975, 94668, 982051, 716793, 972795, 502575, 599494, 504512, 784749,
     761325],
    [376216, 328005, 263965, 254837, 303883, 13352, 391716, 561983, 804057, 347003, 961424,
     66081],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The solution of `S X = W`, where `W` extends the first column of the kernel by zero. -/
private def xL : List (List ℕ) := 
  [[699363, 899012, 356946, 574618, 735031, 429301, 726041, 131274, 285469, 567468, 120696,
     467123, 757163, 615036, 510959, 817041, 820798, 621339, 683589, 592954, 139128, 759443,
     480343, 723328, 357947, 576830, 294199, 686166, 794076, 128663, 771347, 233968, 78259,
     444921, 965579, 182676, 770682, 153620, 905301, 1564, 363867, 400606, 858462, 313157, 138633,
     87054, 387021, 517277, 761945, 675158, 161302, 973315, 914246, 268221, 348295, 956531,
     560823, 646804, 824230, 472767, 785759, 825736, 992865, 866305, 279418, 778880, 95681,
     527241, 0, 0]]

/-- The columns `D X` in the directions `0` and `4`. -/
private def dxL : Fin 2 → List (List ℕ) := ![
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 475945, 124233, 0,
     0, 600993, 595413, 450220, 426458, 761320, 360481, 289481, 525563, 480912, 392283]],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 692822, 818509, 0,
     0, 455020, 380157, 182419, 38914, 8275, 595281, 831593, 214803, 681557, 628519]]]

/-- The variation of the image block along the kernel vector. -/
private def duL : List (List ℕ) := 
  [[147851, 26553, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [104265, 900352, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 478701, 137435, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 582523, 571710, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 626552, 163988, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 686788, 472059, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 883220, 946515, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 514519, 395361, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 975369, 334225, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 77112, 989701, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 589436, 2953, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 507271, 452936, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 598301, 873949],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 159362, 271686]]

/-- The first column of the variation of the camera block along the kernel vector. -/
private def dtL : List (List ℕ) := 
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The first column of the kernel, extended by zero. -/
private def wCol : Matrix (Fin 70) (Fin 1) ℤ := of fun k _ =>
  if h : (k : ℕ) < 14 then (ofL kL : Matrix (Fin 14) (Fin 12) ℤ) ⟨k, h⟩ 0 else 0

/-- The first columns of `-(δR K)` in the directions `0, 4`. -/
private def valA (a : Fin 2) : Matrix (Fin 2) (Fin 1) ℤ :=
  of fun i _ => -(![![832910, 36308], ![144572, 767408]] : Fin 2 → Fin 2 → ℤ) a i

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem check_z : Cong zL T7v0 (0 : Matrix (Fin 3) (Fin 11) ℤ) := by decide +kernel
private theorem check_k : Cong rL (ofL kL : Matrix (Fin 14) (Fin 12) ℤ)
    (0 : Matrix (Fin 2) (Fin 12) ℤ) := by decide +kernel
private theorem check_y : Cong yL U7nᵀ T7v0ᵀ := by decide +kernel
private theorem check_a (a : Fin 2) :
    Cong hL (ofL (dxL a) : Matrix (Fin 1) (Fin 70) ℤ)ᵀ (valA a) := by
  revert a
  decide +kernel
private theorem check_v : Cong vL F7ᵀ (0 : Matrix (Fin 56) (Fin 1) ℤ)ᵀ := by decide +kernel
private theorem check_h : Cong hL J7 (0 : Matrix (Fin 2) (Fin 68) ℤ) := by decide +kernel
private theorem check_x : Cong xL S7ᵀ wColᵀ := by decide +kernel
private theorem check_d0 : Cong xL (D7 0)ᵀ (ofL (dxL 0) : Matrix (Fin 1) (Fin 70) ℤ) := by
  decide +kernel
private theorem check_d4 : Cong xL (D7 4)ᵀ (ofL (dxL 1) : Matrix (Fin 1) (Fin 70) ℤ) := by
  decide +kernel
private theorem check_dt : Cong vL (of fun (k : Fin 57) (a : Fin 14) => dT7 k a 0)
    (ofL dtL : Matrix (Fin 1) (Fin 14) ℤ) := by decide +kernel
private theorem check_du (a : Fin 14) : Cong vL (of fun (k : Fin 57) (b : Fin 14) => dU7 k a b)
    (of fun (_ : Fin 1) b => (ofL duL : Matrix (Fin 14) (Fin 14) ℤ) a b) := by
  fin_cases a <;> decide +kernel
private theorem check_b : dotN (fun a : Fin 14 => (zL.getD (0 : Fin 3) []).getD a 0)
      (fun a => dotN (fun b : Fin 14 => (duL.getD a []).getD b 0)
        fun b => (yL.getD (0 : Fin 11) []).getD b 0) =
    (747319 + dotN (fun a : Fin 14 => (zL.getD (0 : Fin 3) []).getD a 0)
      fun a => (dtL.getD (0 : Fin 1) []).getD a 0) % certPrime := by
  decide +kernel

private theorem V7_mod : V7 (ZMod certPrime) =
    (ofL vL : Matrix (Fin 1) (Fin 57) ℤ)ᵀ.map (Int.cast : ℤ → ZMod certPrime) := by
  refine (eq_kernelMat _ vSplit7 units7_mod.v
    ((check_v.mul_eq_transpose (by decide)).trans zero_cast) ?_).symm
  exact eq_of_entries (by decide +kernel)

private theorem Z7_mod : Z7 (ZMod certPrime) =
    (ofL zL : Matrix (Fin 3) (Fin 14) ℤ).map (Int.cast : ℤ → ZMod certPrime) := by
  refine (eq_leftKernelMat _ zSplit7 units7_mod.z
    ((check_z.mul_eq (by decide)).trans zero_cast) ?_).symm
  exact eq_of_entries (by decide +kernel)

private theorem Y7_mod : (U7n.map (Int.cast : ℤ → ZMod certPrime))⁻¹ *
    T7v0.map (Int.cast : ℤ → ZMod certPrime) =
      (ofL yL : Matrix (Fin 11) (Fin 14) ℤ)ᵀ.map (Int.cast : ℤ → ZMod certPrime) := by
  rw [← check_y.mul_eq_transpose (by decide), ← Matrix.mul_assoc,
    nonsing_inv_mul _ (U7n_isUnit units7_mod), Matrix.one_mul]

private theorem H7_mod : H7 (ZMod certPrime) =
    (ofL hL : Matrix (Fin 2) (Fin 70) ℤ).map (Int.cast : ℤ → ZMod certPrime) := by
  refine (eq_leftKernelMat _ split7 units7_mod.h
    ((check_h.mul_eq (by decide)).trans zero_cast) ?_).symm
  exact eq_of_entries (by decide +kernel)

private theorem R7_mod : R7 (ZMod certPrime) =
    (ofL rL : Matrix (Fin 2) (Fin 14) ℤ).map (Int.cast : ℤ → ZMod certPrime) := by
  rw [R7, H7_mod]
  exact eq_of_entries (by decide +kernel)

private theorem K7_mod : K7 (ZMod certPrime) =
    (ofL kL : Matrix (Fin 14) (Fin 12) ℤ).map (Int.cast : ℤ → ZMod certPrime) := by
  refine (eq_kernelMat _ kSplit7 units7_mod.k ?_ ?_).symm
  · rw [R7_mod]
    exact (check_k.mul_eq (by decide)).trans zero_cast
  · exact eq_of_entries (by decide +kernel)

private theorem wCol_map : wCol.map (Int.cast : ℤ → ZMod certPrime) =
    (1 : Matrix (Fin 70) (Fin 70) (ZMod certPrime)).submatrix id view7 *
      (K7 (ZMod certPrime)).submatrix id (fun _ : Fin 1 => 0) := by
  rw [K7_mod]
  ext k j
  simp only [Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, wCol, Matrix.map_apply, of_apply]
  by_cases h : (k : ℕ) < 14
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨k, h⟩]
    · exact (ite_eq_left (Fin.ext rfl)).symm
    · intro b _ hb
      exact ite_eq_right (show ¬ k = view7 b from fun e => hb (Fin.ext (congrArg Fin.val e).symm))
    · simp
  · rw [dite_eq_right h, Int.cast_zero]
    exact (Finset.sum_eq_zero fun b _ => ite_eq_right (show ¬ k = view7 b from fun e =>
      h ((congrArg Fin.val e).trans_lt b.isLt))).symm

private theorem varA7_col_mod (t : Fin 11) (a : Fin 2)
    (hD : Cong xL (D7 t)ᵀ (ofL (dxL a) : Matrix (Fin 1) (Fin 70) ℤ)) (i : Fin 2) :
    varA7 (ZMod certPrime) t i 0 =
      (((![![832910, 36308], ![144572, 767408]] : Fin 2 → Fin 2 → ℤ) a i : ℤ) :
        ZMod certPrime) := by
  have hD' := Cong.mul_eq_transpose (A := D7 t)
    (C := (ofL (dxL a) : Matrix (Fin 1) (Fin 70) ℤ)ᵀ) hD (by decide)
  rw [varA7_col units7_mod t ((check_x.mul_eq_transpose (by decide)).trans wCol_map) i, H7_mod,
    Matrix.mul_assoc, hD', (check_a a).mul_eq (by decide), Matrix.neg_apply, Matrix.map_apply,
    valA, of_apply, Int.cast_neg, neg_neg]

/-- The first columns of `δR K` modulo `p` in the directions `0, 4`. -/
theorem varA7_mod (a i : Fin 2) : varA7 (ZMod certPrime) (![0, 4] a) i 0 =
    (((![![832910, 36308], ![144572, 767408]] : Fin 2 → Fin 2 → ℤ) a i : ℤ) :
      ZMod certPrime) := by
  match a with
  | 0 => exact varA7_col_mod 0 0 check_d0 i
  | 1 => exact varA7_col_mod 4 1 check_d4 i

/-- The minor of test (A) for seven lines. -/
theorem minorA7_mod : (minorA7 (ZMod certPrime)).det = 775314 := by
  rw [det_fin_two]
  simp only [minorA7_apply, varA7_mod]
  decide +kernel

/-- The upper left entry of test (B) for seven lines. -/
theorem varB7_mod : varB7 (ZMod certPrime) (fun k => V7 (ZMod certPrime) k 0) 0 0 = 747319 := by
  have h := congrArg (Nat.cast : ℕ → ZMod certPrime) check_b
  rw [ZMod.natCast_mod, Nat.cast_add] at h
  simp only [dotN_cast, Nat.cast_ofNat] at h
  have hU (a b : Fin 14) := congrFun (congrFun ((check_du a).mul_eq (by decide)) 0) b
  have hT (a : Fin 14) := congrFun (congrFun (check_dt.mul_eq (by decide)) 0) a
  simp only [Matrix.mul_apply, Matrix.map_apply, of_apply, ofL_cast] at hU hT
  rw [varB7, Y7_mod, Z7_mod, V7_mod, Matrix.mul_sub, Matrix.sub_apply, sub_eq_iff_eq_add]
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, transpose_apply, ofL_cast, hU, hT]
  with_reducible exact h

end Checks

/-! ### Characteristic zero -/

section Generic

variable (L : Type*) [Field L] [CharZero L]

/-- All entries of `δR K` in all eleven directions, with their common scale `s² k`. -/
theorem commonScaleA7 : CommonScale certPrime L (scaleA S7 B7 view7 kSplit7)
    (fun x : Fin 11 × Fin 2 × Fin 12 => numA S7 B7 D7 view7 kSplit7 x.1 x.2.1 x.2.2)
    (fun x => varA7 (ZMod certPrime) x.1 x.2.1 x.2.2) (fun x => varA7 L x.1 x.2.1 x.2.2) :=
  commonScaleA (solA7 units7_mod) (solA7 (units7 L)) S7_ne (solA7_pivot units7_mod)

/-- All entries of test (B) at the generator, with their common scale `z f u`. -/
theorem commonScaleB7 : CommonScale certPrime L (scaleB F7 vSplit7 T7v0 zSplit7 U7n)
    (fun x : Fin 1 × Fin 3 × Fin 11 =>
      numB F7 vSplit7 T7v0 zSplit7 U7n dT7 dU7 x.1 x.2.1 x.2.2)
    (fun x => (solB7 units7_mod).value (fun k => (dT7 k).map Int.cast)
      (fun k => (dU7 k).map Int.cast) x.1 x.2.1 x.2.2)
    (fun x => (solB7 (units7 L)).value (fun k => (dT7 k).map Int.cast)
      (fun k => (dU7 k).map Int.cast) x.1 x.2.1 x.2.2) :=
  commonScaleB dT7 dU7 (solB7 units7_mod) (solB7 (units7 L)) units7_mod.v.ne_zero
    units7_mod.z.ne_zero (U7n_isUnit units7_mod).ne_zero

theorem minorA7_ne : (minorA7 L).det ≠ 0 := by
  rw [minorA7_eq]
  refine (commonScaleA7 L).det_ne_zero (fun a i : Fin 2 =>
    ((![0, 4] : Fin 2 → Fin 11) a, i, 0)) ?_
  rw [← minorA7_eq, minorA7_mod]
  decide +kernel

/-- Test (A) for seven lines. The variations of the first conormal block over the eleven
directions of the last camera span a space of dimension at least `2 = d + 1`. -/
theorem two_le_rank_flatA7 : 2 ≤ (flatA7 L).rank := by
  simpa using card_le_rank_of_minor (flatA7 L) ![0, 4] ![0, 12] (minorA7_ne L)

theorem varB7_V7_ne : varB7 L (fun k => V7 L k 0) 0 0 ≠ 0 := by
  rw [← solB7_value (units7 L)]
  refine (commonScaleB7 L).ne_zero (i := (0, 0, 0)) ?_
  simp only
  rw [solB7_value units7_mod, varB7_mod]
  decide +kernel

variable {L}

/-- Test (B) for seven lines. The upper left entry is nonzero in every nonzero direction that
fixes the first four images. -/
theorem varB7_apply_ne {v : Fin 57 → L} (hv : F7.map (Int.cast : ℤ → L) *ᵥ v = 0) (h0 : v ≠ 0) :
    varB7 L v 0 0 ≠ 0 := by
  have h := eq_smul_V7 (units7 L) hv
  have hc : v 56 ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at h
    exact h0 h
  rw [h, varB7_smul]
  exact mul_ne_zero hc (varB7_V7_ne L)

theorem one_le_rank_varB7 {v : Fin 57 → L} (hv : F7.map (Int.cast : ℤ → L) *ᵥ v = 0)
    (h0 : v ≠ 0) : 1 ≤ (varB7 L v).rank := by
  have h := card_le_rank_of_minor (varB7 L v) (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
    (by simpa using varB7_apply_ne hv h0)
  simpa using h

end Generic

end Unlabeled.SevenJet
