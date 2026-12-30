module

public import Unlabeled.JetInput
public import Unlabeled.CubicPencil
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The two differential tests for eight lines (Lemma 8, appendix)

The inputs, their ranks, the normalized kernels `H8, R8, K8, V8, Z8` and all denominators come from
`Unlabeled.JetInput`. The structure follows the seven line case.

* Test (A). `D8 t` is the variation of the bordered matrix `S8 = [J E]` when entry `t` of the last
  camera moves, including the derivative of the cross products of the last view (`J8_move`). With
  `H S = [0 I]` and `δH S = -(H D)` the matrix `varA8 L t = δR K` is the variation of the first
  conormal block. For the directions `0, 4, 8` and the flattened columns `0, 1, 13` its minor is
  `692652` modulo `p`. The separate minor `758919` of the direction `0` shows that the images of
  these variations span the two dimensional space `N₁ / P₁` (`span_joinA8`). The upper bound for
  this space is proved from the equations, not read off modulo `p`.
* Test (B). `dU8 k, dT8 k` are the variations of the image and camera blocks of the first view with
  fixed representatives `h` (`U8_move, T8_move`). The kernel of `F8` is a plane. The pencil
  `varB8 L v = Z (δU U⁻¹ T - δT)` on it has the table `tableB8` of cubic minors of
  `Unlabeled.CubicPencil`, with determinant `947358` modulo `p`. This gives rank at least three in
  every nonzero direction.

The residues are those of the normalized matrices, before any scale. The witnesses below are
residues, packed in base `2 ^ 20` by rows, and are checked by the kernel against the integer
matrices. The conclusions in characteristic zero use the common scales of `Unlabeled.KernelScale`.
The matrices here are defined algebraically. Their identification with derivatives of the imaging
map and of the conormal spaces is not part of this file.
-/

@[expose] public section

namespace Unlabeled.EightJet
set_option Elab.async false
set_option maxHeartbeats 120000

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

/-- The row of a view whose camera does not move vanishes. -/
theorem incidenceDir_of_eq_zero {R : Type*} [CommRing R] {ι ν γ κ : Type*} [DecidableEq ι]
    (C E : ι → Matrix (Fin 3) (Fin 4) R) (x : ν → Fin 2 → Fin 4 → R)
    (dC : ι → γ → Matrix (Fin 3) (Fin 4) R) (dx : κ → ν → Fin 2 → Fin 4 → R)
    (p : IncRow ι ν) (hE : E p.1 = 0) (q : IncCol ι γ κ) : incidenceDir C E x dC dx p q = 0 := by
  obtain ⟨j, i, s⟩ := p
  have hE' : E j = 0 := hE
  have hv (y : Fin 2 → Fin 4 → R) : lineVecDir (C j) 0 y = 0 := by
    simp [lineVecDir]
  rcases q with ⟨j', g⟩ | k
  · by_cases hj : j = j'
    · subst hj
      simp only [incidenceDir, Matrix.add_apply, incidence_camera_self, cameraBlock,
        Matrix.of_apply, hE', hv, zero_dotProduct, Pi.zero_apply, Matrix.zero_mulVec,
        dotProduct_zero, add_zero]
    · simp [incidenceDir, incidence_camera_of_ne _ _ _ _ _ hj]
  · simp only [incidenceDir, Matrix.add_apply, incidence_world, worldBlock, Matrix.of_apply, hE',
      hv, zero_dotProduct, Matrix.zero_mulVec, dotProduct_zero, add_zero]

/-- An entry of a matrix, as an element of `α`. -/
def entry {α : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) α) (i : Fin m) (j : Fin n) : α := A i j

/-- Equality of matrices with decidable entries. -/
theorem eq_of_entries {α : Type*} {m n : ℕ} {A B : Matrix (Fin m) (Fin n) α}
    (h : ∀ i j, entry A i j = entry B i j) : A = B := Matrix.ext h

/-! ### The integer matrices of the eight line example -/

/-- The eight lines of the input. -/
def x8 : Fin (5 + 3) → Fin 2 → Fin 4 → ℤ :=
  normLines (t := 3) fun i => world ((normVarEquiv 3 i).castLE (by decide))

/-- The four cameras of the input. -/
def C8 (j : Fin 4) : Matrix (Fin 3) (Fin 4) ℤ := normCamera (cameras (j.castLE (by decide)))

/-- Only the last camera moves, in the direction of its entry `t`. -/
def lastDir (t : Fin 11) (j : Fin 4) : Matrix (Fin 3) (Fin 4) ℤ :=
  if j = 3 then normCameraDir t else 0

/-- The numbering of rows and columns of `J8`. -/
def number8 (M : Matrix (IncRow (Fin 4) (Fin (5 + 3))) (IncCol (Fin 4) (Fin 11) (NormVar 3)) ℤ) :
    Matrix (Fin 64) (Fin 61) ℤ :=
  M.submatrix (rowEquiv 4 (5 + 3)).symm (normColEquiv 4 3).symm

/-- The incidence matrix of four cameras `C` with the eight lines of the input. -/
def jac8 (C : Fin 4 → Matrix (Fin 3) (Fin 4) ℤ) : Matrix (Fin 64) (Fin 61) ℤ :=
  number8 (incidence (fun j i => lineVec (C j) (x8 i)) C x8 (fun _ => normCameraDir) normWorldDir)

theorem jac8_C8 : jac8 C8 = J8 := rfl

/-- The variation of `J8` when entry `t` of the last camera moves. -/
def dJ8 (t : Fin 11) : Matrix (Fin 64) (Fin 61) ℤ :=
  number8 (incidenceDir C8 (lastDir t) x8 (fun _ => normCameraDir) normWorldDir)

/-- `dJ8 t` is the linear coefficient of the incidence matrix along the motion of the last
camera. -/
theorem J8_move (t : Fin 11) : ∃ Q P : Matrix (Fin 64) (Fin 61) ℤ, ∀ e : ℤ,
    jac8 (fun j => C8 j + e • lastDir t j) = J8 + e • dJ8 t + e ^ 2 • Q + e ^ 3 • P := by
  refine ⟨number8 (incidence (fun j i => lineVec (lastDir t j) (x8 i)) C8 x8
      (fun _ => normCameraDir) normWorldDir +
        incidence (fun j i => lineVecDir (C8 j) (lastDir t j) (x8 i)) (lastDir t) x8 0
          normWorldDir),
    number8 (incidence (fun j i => lineVec (lastDir t j) (x8 i)) (lastDir t) x8 0 normWorldDir),
    fun e => ?_⟩
  rw [← jac8_C8]
  exact congrArg number8 (incidence_move C8 (lastDir t) x8 (fun _ => normCameraDir) normWorldDir e)

/-- The variation `[δJ 0]` of `S8`. -/
def D8 (t : Fin 11) : Matrix (Fin 64) (Fin 64) ℤ := bordered (dJ8 t) 0 split8.symm

/-- The right hand side `[0 I]`. -/
def B8 : Matrix (Fin 3) (Fin 64) ℤ := bordered 0 1 split8.symm

/-- The rows of the first view. -/
def view8 : Fin 16 → Fin 64 := Fin.castLE (by decide)

/-- The numbering of the rows of one view. -/
def e8 : Fin (5 + 3) × Fin 2 ≃ Fin 16 := finProdFinEquiv (m := 5 + 3) (n := 2)

/-- The image part of the first view with numbered rows and columns. -/
def U8n : Matrix (Fin 16) (Fin 16) ℤ := U8.submatrix e8.symm e8.symm

/-- The direction of the first camera for variable `k` of the first three views. -/
def camDir (k : Fin 50) : Matrix (Fin 3) (Fin 4) ℤ :=
  Sum.elim (fun q : Fin 3 × Fin 11 => if q.1 = 0 then normCameraDir q.2 else 0) (fun _ => 0)
    ((normColEquiv 3 3).symm k)

/-- The direction of the lines for variable `k` of the first three views. -/
def lineDir (k : Fin 50) : Fin (5 + 3) → Fin 2 → Fin 4 → ℤ :=
  Sum.elim (fun _ : Fin 3 × Fin 11 => 0) (fun w => normWorldDir w) ((normColEquiv 3 3).symm k)

/-- The camera part of the first view, with the representatives `h` of the input fixed. -/
def camPart (x : Fin (5 + 3) → Fin 2 → Fin 4 → ℤ) : Matrix (Fin 16) (Fin 11) ℤ :=
  (cameraBlock (fun i => lineVec (C8 0) (x8 i)) x normCameraDir).submatrix e8.symm id

/-- The image part of the first view. The third coordinate of each `h` is held fixed. -/
def imgPart (C : Matrix (Fin 3) (Fin 4) ℤ) (x : Fin (5 + 3) → Fin 2 → Fin 4 → ℤ) :
    Matrix (Fin 16) (Fin 16) ℤ :=
  (imageBlock (fun _ => 2) C x).submatrix e8.symm e8.symm

/-- The variation of the camera part. The camera directions do not contribute. -/
def dT8 (k : Fin 50) : Matrix (Fin 16) (Fin 11) ℤ := camPart (lineDir k)

/-- The variation of the image part. -/
def dU8 (k : Fin 50) : Matrix (Fin 16) (Fin 16) ℤ :=
  imgPart (camDir k) x8 + imgPart (C8 0) (lineDir k)

theorem imgPart_input : imgPart (C8 0) x8 = U8n := rfl

theorem camPart_input : camPart x8 = T8v0 := by
  exact eq_of_entries (by decide +kernel)

theorem T8_move (k : Fin 50) (e : ℤ) : camPart (x8 + e • lineDir k) = T8v0 + e • dT8 k := by
  rw [← camPart_input, camPart, cameraBlock_move]
  rfl

theorem U8_move (k : Fin 50) (e : ℤ) :
    imgPart (C8 0 + e • camDir k) (x8 + e • lineDir k) =
      U8n + e • dU8 k + e ^ 2 • imgPart (camDir k) (lineDir k) := by
  rw [← imgPart_input, imgPart, imageBlock_move]
  rfl

/-- One entry of the variation of the image part inside the block of line `i`. -/
def dUe (k : Fin 50) (i : Fin (5 + 3)) (s t : Fin 2) : ℤ :=
  (camDir k *ᵥ x8 i s) ((2 : Fin 3).succAbove t) +
    (C8 0 *ᵥ lineDir k i s) ((2 : Fin 3).succAbove t)

theorem dU8_apply (k : Fin 50) (i i' : Fin (5 + 3)) (s t : Fin 2) :
    dU8 k (e8 (i, s)) (e8 (i', t)) = if i = i' then dUe k i s t else 0 := by
  rw [dU8, Matrix.add_apply, imgPart, imgPart, Matrix.submatrix_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, imageBlock_apply, imageBlock_apply]
  by_cases h : i = i'
  · simp only [h, ite_true, dUe]
  · simp only [h, ite_false, add_zero]

/-- The variation of the camera part vanishes in the three columns used for the minors. Only the
last two coordinates of the lines vary. -/
theorem dT8_cols (k : Fin 50) (a : Fin 16) (t : Fin 3) : dT8 k a (CubicPencil.cols t) = 0 := by
  obtain ⟨⟨i, s⟩, rfl⟩ := e8.surjective a
  have h1 : ∀ (t : Fin 3) (a : Fin 3) (b : Fin 4), b ≠ 0 →
      entry (normCameraDir (CubicPencil.cols t) : Matrix (Fin 3) (Fin 4) ℤ) a b = 0 := by
    decide +kernel
  unfold entry at h1
  have h2 : ∀ (k : Fin 50) (i : Fin (5 + 3)) (s : Fin 2), lineDir k i s 0 = 0 := by
    decide +kernel
  rw [dT8, camPart, Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq, cameraBlock_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b = 0
  · rw [hb, h2, mul_zero, zero_mul]
  · rw [h1 t a b hb, mul_zero]

/-- The columns of the first camera in `J8`. -/
def camCol (g : Fin 11) : Fin 61 := normColEquiv 4 3 (.inl (0, g))

theorem dJ8_of_ne (t : Fin 11) (i : Fin 64) (hi : ((rowEquiv 4 (5 + 3)).symm i).1 ≠ 3)
    (q : Fin 61) : dJ8 t i q = 0 := by
  rw [dJ8, number8, Matrix.submatrix_apply]
  exact incidenceDir_of_eq_zero _ _ _ _ _ _ (ite_eq_right hi) _

/-- The first camera does not move in test (A). -/
theorem dJ8_camCol (t : Fin 11) (i : Fin 64) (g : Fin 11) : dJ8 t i (camCol g) = 0 := by
  by_cases hi : ((rowEquiv 4 (5 + 3)).symm i).1 = 3
  · have h : (normColEquiv 4 3).symm (camCol g) = .inl (0, g) := Equiv.symm_apply_apply _ _
    have hj : ((rowEquiv 4 (5 + 3)).symm i).1 ≠ 0 := by
      rw [hi]
      decide
    rw [dJ8, number8, Matrix.submatrix_apply, h, incidenceDir, Matrix.add_apply]
    exact (congrArg₂ (· + ·) (incidence_camera_of_ne _ _ _ _ _ hj _ _)
      (incidence_camera_of_ne _ _ _ _ _ hj _ _)).trans (add_zero 0)
  · exact dJ8_of_ne t i hi _

/-- The columns of the first camera are supported on the first view, with block `T8v0`. -/
theorem J8_camCol (i : Fin 64) (g : Fin 11) :
    J8 i (camCol g) = if h : (i : ℕ) < 16 then T8v0 ⟨i, h⟩ g else 0 := by
  revert i g
  decide +kernel

/-! ### The normalized solutions over a field -/

section Solutions

variable (L : Type*) [Field L]

/-- `δH` in the direction `t`, the solution of `δH S = -(H [δJ 0])`. -/
noncomputable def dH8 (t : Fin 11) : Matrix (Fin 3) (Fin 64) L :=
  -(H8 L * (D8 t).map (Int.cast : ℤ → L)) * (S8.map (Int.cast : ℤ → L))⁻¹

/-- The matrix `δR K` of test (A) in the direction `t`. -/
noncomputable def varA8 (t : Fin 11) : Matrix (Fin 3) (Fin 13) L :=
  (dH8 L t).submatrix id view8 * K8 L

/-- The matrices `δR K` flattened in row order, one row for each direction. -/
noncomputable def flatA8 : Matrix (Fin 11) (Fin (3 * 13)) L :=
  of fun t q => varA8 L t (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

/-- Directions `0, 4, 8` and flattened columns `0, 1, 13`. -/
noncomputable def minorA8 : Matrix (Fin 3) (Fin 3) L :=
  (flatA8 L).submatrix ![0, 4, 8] ![0, 1, 13]

/-- The matrices `δR K` of all eleven directions, one below the other. -/
noncomputable def joinA8 : Matrix (Fin 11 × Fin 3) (Fin 13) L := of fun x => varA8 L x.1 x.2

/-- Direction `0`, rows `0, 1` and columns `0, 1`. -/
noncomputable def minorJ8 : Matrix (Fin 2) (Fin 2) L :=
  (joinA8 L).submatrix ![(0, 0), (0, 1)] ![0, 1]

/-- The matrix `Z (δU U⁻¹ T - δT)` of test (B) in the direction `v`. -/
noncomputable def varB8 (v : Fin 50 → L) : Matrix (Fin 5) (Fin 11) L :=
  Z8 L * ((∑ k, v k • (dU8 k).map (Int.cast : ℤ → L)) *
      ((U8n.map (Int.cast : ℤ → L))⁻¹ * T8v0.map (Int.cast : ℤ → L)) -
    ∑ k, v k • (dT8 k).map (Int.cast : ℤ → L))

/-- The table of the four cubic minors in the four directions, for the pencil spanned by the two
columns of `V8`. -/
noncomputable def tableB8 : Matrix (Fin 4) (Fin 4) L :=
  CubicPencil.table (varB8 L fun k => V8 L k 0) (varB8 L fun k => V8 L k 1) CubicPencil.rows
    CubicPencil.cols

variable {L}

theorem S8_map : S8.map (Int.cast : ℤ → L) = bordered (J8.map (Int.cast : ℤ → L))
    ((1 : Matrix (Fin 64) (Fin 64) L).submatrix id (split8 ∘ Sum.inr)) split8.symm := by
  rw [S8, bordered_map]
  congr 1
  ext i j
  simp [Matrix.one_apply]

theorem B8_map : B8.map (Int.cast : ℤ → L) = bordered 0 1 split8.symm := by
  rw [B8, bordered_map]
  congr 1 <;> ext i j <;> simp [Matrix.one_apply]

theorem D8_map (t : Fin 11) : (D8 t).map (Int.cast : ℤ → L) =
    bordered ((dJ8 t).map (Int.cast : ℤ → L)) 0 split8.symm := by
  rw [D8, bordered_map]
  congr 1
  ext i j
  simp

theorem H8_mul_S8 (u : Units8 L) :
    H8 L * S8.map (Int.cast : ℤ → L) = B8.map (Int.cast : ℤ → L) := by
  rw [S8_map, B8_map, mul_bordered_eq_unit_iff]
  refine ⟨u.kernels.2.1, ?_⟩
  rw [← (normalized8 L).2.1]
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem dH8_mul_S8 (u : Units8 L) (t : Fin 11) : dH8 L t * S8.map (Int.cast : ℤ → L) =
    -(H8 L * (D8 t).map (Int.cast : ℤ → L)) := by
  rw [dH8, Matrix.mul_assoc, nonsing_inv_mul _ u.s, Matrix.mul_one]

/-- `δH` is the derivative of `H J = 0` under the normalization `H E = I`. -/
theorem dH8_spec (u : Units8 L) (t : Fin 11) :
    dH8 L t * J8.map (Int.cast : ℤ → L) = -(H8 L * (dJ8 t).map (Int.cast : ℤ → L)) ∧
      dH8 L t * (1 : Matrix (Fin 64) (Fin 64) L).submatrix id (split8 ∘ Sum.inr) = 0 := by
  have h := dH8_mul_S8 u t
  rw [S8_map, D8_map] at h
  exact (mul_bordered_eq_deriv_iff _ _ _ _ _ _).mp h

/-- The solution of test (A) in the form of `Unlabeled.KernelScale`. -/
noncomputable def solA8 (u : Units8 L) : SolutionA (S8.map (Int.cast : ℤ → L))
    (B8.map Int.cast) (fun t => (D8 t).map Int.cast) view8 kSplit8 where
  H := H8 L
  H_mul := H8_mul_S8 u
  dH := dH8 L
  dH_mul := dH8_mul_S8 u
  K := K8 L
  mul_K := u.kernels.2.2.1
  K_free := (normalized8 L).2.2.1

theorem U8n_isUnit (u : Units8 L) : IsUnit (U8n.map (Int.cast : ℤ → L)).det := by
  have h : U8n.map (Int.cast : ℤ → L) =
      (U8.map (Int.cast : ℤ → L)).submatrix e8.symm e8.symm := rfl
  rw [h, det_submatrix_equiv_self]
  exact u.u

/-- The solution of test (B) in the form of `Unlabeled.KernelScale`. -/
noncomputable def solB8 (u : Units8 L) : SolutionB (F8.map (Int.cast : ℤ → L)) vSplit8
    (T8v0.map Int.cast) zSplit8 (U8n.map Int.cast) where
  V := V8 L
  mul_V := u.kernels.1
  V_free := (normalized8 L).1
  Z := Z8 L
  Z_mul := u.kernels.2.2.2
  Z_free := (normalized8 L).2.2.2
  Y := (U8n.map (Int.cast : ℤ → L))⁻¹ * T8v0.map (Int.cast : ℤ → L)
  mul_Y := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ (U8n_isUnit u), Matrix.one_mul]

theorem solB8_value (u : Units8 L) (j : Fin 2) :
    (solB8 u).value (fun k => (dT8 k).map Int.cast) (fun k => (dU8 k).map Int.cast) j =
      varB8 L fun k => V8 L k j := rfl

theorem varB8_comb (a b : L) (v w : Fin 50 → L) :
    varB8 L (a • v + b • w) = a • varB8 L v + b • varB8 L w := by
  simp only [varB8, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.mul_smul, smul_sub]
  abel

/-- The kernel of `F8` is the plane spanned by the columns of `V8`. -/
theorem eq_comb_V8 (u : Units8 L) {v : Fin 50 → L}
    (hv : F8.map (Int.cast : ℤ → L) *ᵥ v = 0) :
    v = v 48 • (fun k => V8 L k 0) + v 49 • fun k => V8 L k 1 := by
  have h0 : F8.map (Int.cast : ℤ → L) * replicateCol Unit v = 0 := by
    ext i j
    exact congrFun hv i
  have h := eq_kernelMat_mul _ vSplit8 u.v h0
  ext k
  have hk := congrFun (congrFun h k) ()
  rw [Matrix.mul_apply, Fin.sum_univ_two] at hk
  exact hk.trans (congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _))

/-! ### The conormal spaces of the first view in test (A) -/

/-- The inclusion of the rows of the first view. -/
theorem submatrix_view8 (X : Matrix (Fin 3) (Fin 64) L) (hX : ∀ i g, (X *
    (J8.map (Int.cast : ℤ → L)).submatrix id camCol) i g = 0) :
    X.submatrix id view8 * T8v0.map (Int.cast : ℤ → L) = 0 := by
  have h1 : X.submatrix id view8 = X * (1 : Matrix (Fin 64) (Fin 64) L).submatrix id view8 := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have h2 : (1 : Matrix (Fin 64) (Fin 64) L).submatrix id view8 *
      T8v0.map (Int.cast : ℤ → L) = (J8.map (Int.cast : ℤ → L)).submatrix id camCol := by
    ext i g
    rw [Matrix.submatrix_apply, Matrix.map_apply, id_eq, J8_camCol, Matrix.mul_apply]
    by_cases hi : (i : ℕ) < 16
    · rw [dite_eq_left hi, Finset.sum_eq_single (⟨i, hi⟩ : Fin 16)]
      · have hv : view8 ⟨i, hi⟩ = i := rfl
        rw [Matrix.submatrix_apply, hv, id_eq, Matrix.one_apply_eq, one_mul, Matrix.map_apply]
      · intro a _ ha
        have hne : i ≠ view8 a := by
          rintro rfl
          exact ha rfl
        rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne hne, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hi, Int.cast_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : i ≠ view8 a := by
        rintro rfl
        exact hi a.isLt
      rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne hne, zero_mul]
  rw [h1, Matrix.mul_assoc, h2]
  ext i g
  exact hX i g

/-- The rows of `R8` are conormal to the first view. -/
theorem R8_mul_T8 (u : Units8 L) : R8 L * T8v0.map (Int.cast : ℤ → L) = 0 := by
  refine submatrix_view8 (H8 L) fun i g => ?_
  exact congrFun (congrFun u.kernels.2.1 i) (camCol g)

/-- The rows of `δR` are conormal to the first view, since its camera does not move. -/
theorem dR8_mul_T8 (u : Units8 L) (t : Fin 11) :
    (dH8 L t).submatrix id view8 * T8v0.map (Int.cast : ℤ → L) = 0 := by
  refine submatrix_view8 (dH8 L t) fun i g => ?_
  refine (congrFun (congrFun (dH8_spec u t).1 i) (camCol g)).trans ?_
  rw [Matrix.neg_apply, Matrix.mul_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.map_apply, dJ8_camCol, Int.cast_zero, mul_zero]

variable (L) in
/-- The conormal space `N₁`, the left kernel of the camera block of the first view. -/
noncomputable def conormal8 : Submodule L (Fin 16 → L) :=
  LinearMap.ker (T8v0.map (Int.cast : ℤ → L)).vecMulLinear

theorem mem_conormal8 {n : Fin 16 → L} :
    n ∈ conormal8 L ↔ n ᵥ* T8v0.map (Int.cast : ℤ → L) = 0 := Iff.rfl

theorem R8_mem (u : Units8 L) (i : Fin 3) : R8 L i ∈ conormal8 L :=
  mem_conormal8.mpr (congrFun (R8_mul_T8 u) i)

theorem R8_linearIndependent (u : Units8 L) : LinearIndependent L (R8 L).row := by
  rw [← vecMul_injective_iff]
  refine (injective_iff_map_eq_zero (R8 L).vecMulLinear).mpr fun w hw => ?_
  refine eq_zero_of_vecMul_eq_zero u.k.ne_zero (funext fun j => ?_)
  exact congrFun hw (kSplit8 (Sum.inl j))

end Solutions

/-! ### Checks modulo `p` -/

section Checks

/-- The residue of an integer as a natural number. -/
abbrev res (a : ℤ) : ℕ := Elimination.residue certPrime a

theorem res_cast (a : ℤ) : (res a : ZMod certPrime) = (a : ZMod certPrime) :=
  Elimination.residue_cast (by norm_num) a

/-- A dot product of residues. All intermediate values are numerals. -/
def dotN {n : ℕ} (f g : Fin n → ℕ) : ℕ := (List.ofFn fun i => f i * g i).sum % certPrime

theorem dotN_cast {n : ℕ} (f g : Fin n → ℕ) :
    (dotN f g : ZMod certPrime) = ∑ i, (f i : ZMod certPrime) * (g i : ZMod certPrime) := by
  rw [dotN, ZMod.natCast_mod, List.sum_ofFn, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => Nat.cast_mul _ _

/-- The matrix over `ZMod p` of a table of residues. -/
def nm {l m : ℕ} (a : Fin l → Fin m → ℕ) : Matrix (Fin l) (Fin m) (ZMod certPrime) :=
  of fun i j => (a i j : ZMod certPrime)

theorem map_eq_nm {l m : ℕ} {A : Matrix (Fin l) (Fin m) ℤ} {a : Fin l → Fin m → ℕ}
    (h : ∀ i j, res (A i j) = a i j) : A.map (Int.cast : ℤ → ZMod certPrime) = nm a := by
  ext i j
  rw [Matrix.map_apply, ← res_cast, h]
  rfl

theorem nm_mul {l m n : ℕ} {a : Fin l → Fin m → ℕ} {b : Fin m → Fin n → ℕ}
    {c : Fin l → Fin n → ℕ} (h : ∀ i j, dotN (a i) (fun k => b k j) = c i j) :
    nm a * nm b = nm c := by
  ext i j
  have hij := congrArg (Nat.cast : ℕ → ZMod certPrime) (h i j)
  rw [dotN_cast] at hij
  exact hij

/-- An integer matrix times a table, without a table for the integer matrix. -/
theorem map_mul_nm {l m n : ℕ} {A : Matrix (Fin l) (Fin m) ℤ} {b : Fin m → Fin n → ℕ}
    {c : Fin l → Fin n → ℕ}
    (h : ∀ i j, dotN (fun k => res (A i k)) (fun k => b k j) = c i j) :
    A.map (Int.cast : ℤ → ZMod certPrime) * nm b = nm c := by
  rw [map_eq_nm (A := A) (a := fun i k => res (A i k)) fun _ _ => rfl]
  exact nm_mul h

theorem nm_zero {l m : ℕ} : nm (fun (_ : Fin l) (_ : Fin m) => 0) = 0 := by
  ext i j
  exact Nat.cast_zero

/-- Entry `(i, j)` of a table of residues. Each row is one number in base `2 ^ 20`. -/
def pk {l m : ℕ} (rows : List ℕ) (i : Fin l) (j : Fin m) : ℕ :=
  rows.getD i 0 / 2 ^ (20 * (j : ℕ)) % 2 ^ 20

/-- The bordered matrix `S8`. -/
private def sN : Fin 64 → Fin 64 → ℕ := pk [
    3273377514333710285445709644098596379549846620349258158137752810457254224413973202170025257798328425557192022578105305110342455154171186778305632139164516352,
    3432385100469984596271520435770329797282859969779343722427452290978025805619106364438636404721140027157058182266859348411382450255740206347248606525956571898314752,
    3599055453882808780549199589733008222520067518354693485661762174483003821834284442046115306994668911954681562778243893339164639421005987829903102825315669006452074217472,
    661810692666990353055479393294057533957371211198968026142714487630811912314442170176871669842980211497873210482812325486844786987077011484985786368,
    3598940281692941691839993563673007047319494744725243733615474059082636553549080051402121359104653557371887713610537126120295317336045602077742974244516715199183227715584,
    3432216912927312426510524984383897853258816186076965664923562462738095782064645783296856947995853979995363142723885882021946625719508466000989045939670276072538112,
    3596161752533430641880132164092347058002771054231696416893756855339239179371778926604452655997415107183759755048583552348572817078658234189386178278550404964295625356829,
    3430988114146192065066566585589131429001321812235908211775811747415424511141831026210054540587681594738942932326557677144080407700920476065113489485713929308995584,
    3547922599262815373520563657300399756714161284143433300888045069484032451200175125246981769324250243933416976908883353256148889392175548789892485698398155015158434365440,
    3591828225063279396162903084631274038236686485217139154399895215553347452390569329725441782458349051691625865029266589117834365381318894090791401159446542209919565692928,
    3573429640912358291145233667089644193960209568695958370459706888015799450423150727232022159471594441929050087803771281121595215890861672469856502311300932313557472641024,
    3547720875069380409651639644518791839053764944891734927530483987640177669606238387714741860632287052687161808099855189051475673503364135988576457901428740554514182963200,
    3587394269330624435285116865497191531627065879272757180582316644233423487060364082468779239535402253203439312648191134264874166957161863875923058503533049485506667085824,
    13708921525598691737847648265195609435519612469898705044233121146178649970072205367661779366824434495835417453380205877673212512143815502377741050402389134316966772736,
    3539050741259976013532428005890657234287623626802202126800712672478501710764328434383526208354719988991280799688169027874693822949125233739240168960859820892626402410496,
    3531542780031051027881228795023933833871106661226904661363591887961534378466034527353543791179633475069472009409482559072872293400865559147269586572124154927246070513664,
    5515393027445621505325687957474348539099429045672588409586122555503187944652723538874052107364821140792321450755783096093022444080986953690170018472312483535836699292378137999865899716093620033488531392580210906956409339904,
    5783308759146820015568388575696622493734722910995180064170178044759310802252174237498398062532174692527449257547696015768837102324664975952623717289623534736073502797204698431347385660702583720235270293506187231972723879999176704,
    84903333172695019890959825808206128716848269079695397046271276051359455410641361205529931516600523299969621677544047710421749044620487768161805067642233632865244247490954389192579981957133570663304797532680666403821496862632837120,
    10520271803096747018832970830184033149488264426485821079797691861994081006688196177591056143110068492840162252665525051701108061282568766085912135372618124334621424909771785609951863685271002330484246861794246656,
    6064153862103478565433061597627097470572229931802172377404851457937207035699638730863877493346248511806738497082173645771173713202673243646929308717862375521029140275671480727721216777560275229283016365847187381963778546638419270828032,
    5783227789018596470090178008987711372098092932585133589273139449219062826354331856616196125459678443429499317102456840815521734031334843413973017511921280223586027891117160883222697477421185049044245448410175689840059414550151168,
    485161903844192168324581995626650879651628891647808813621304544625294341199964690745304900150263135417380160759370701645024546828597418821637736640067209390168457011704353236938002443364763980581980958521316687725577669923547594871,
    231343223502163901020480886944960174321826768443591888775501140372889406026737456103413422769680380605713529790469285722989502095735423199444893836284124738242003508371482774166706809960591093968483912647713446395956955185152,
    28952036611892763466513561156643310817403200377389229692695282236485542451854941536303980318106442510344480821462807637718438508697097670904744532587377623300936057812619599667441404205421725601705794704644874076502526928528183656448,
    4136009174671818060286503449882422486661359113246689439677585299468202581661853441765860348271329112513243369585617872373273737255823151273017287189461955198623388940452328721087796687038213595791231661077000411138633747903633424384,
    11643885692257969781132300128375046948227797352228664998726455987371056450527959825980858231224307270464269718664196438295562219160627007320914435873234711990742746877349947089467744998437481459608603126856490085672790311220977598464,
    23287774160629316021514467733391665805198012066327428015734507942868403987862728749017093459136430666716459114236672321247684941102925025095666666209432042614016192863834597613673159267935583066605035004980229503393698305175426433024,
    10188399980724946772547129632121811491725230293582179803823623700012644652637029945215351422386941044170296634202006224598395273387318861262267735168118784928313465749030976211021975018048775573007506758251678213003548372514186985472,
    6052655526596263688557444632594248580812958870202112697495379446038400674188502035920179036865751416069729071812468960772508893588049818101598384420942375405809054828463683103789574913605280122434051569951263204821973496829779850035200,
    18436152346073014569460333668515121261548319084344240418570393229019737012601219540919238179169711220175895817626454189604373456112007750430773230190995353943938427518971569167381176814473073351727723528881797591234443813751393091584,
    20740673587090406709884241302737541589748238753849142160403429917664781739036641991592460843719741924085315582813501024094912910571231619682814986208299091484222207058550672303899394511970374229449536506178891491582306911234581069824,
    9293762739429364281046473422128036764023355377612715845335974527269686302165065284927138134819439908805947802273659502728586335170935866619760652502483171938013210511247751192446113270919344584255953752699952852552961452802578626748562080515559457537043650344918214586377662760425103556608,
    9745216558259885080362586915081328277872553888435631130239014825906338583979035496207758796856429021816105522716904786733130144988199247276682145958443794498074140225042121954370375669167522666780770962191105762318574108333916686121500232138683273746363082704072961778125544106675513386973790208,
    408748095392710617427225317589619498084780741152349309169992702453114256188636571599380229335599589734439320348859163520512286323348926547455073684423075368076248395268175645675143392375720881945417109794285643758769809446907110654635917031840835091451875117489683796221591228172591796505527975936,
    194992852130599185125752352386234734112619336313847281332704112371829527332154341575607104087517609833029514998385984868240729667684998537526323753306422616173601269053831679524033531004190652534059904119759428889579736452980271393544089400989600434050406198640139092276172292096,
    10218722822231828945477205604824016596914945627998728437639620334996086169179588694454805553086948487717193724179267819484683842708387009695184765153350718210757181304119781499022747106173539031855719674125522026754501244037587896427615254649693242999237173326640961168545241283970214083176658326519808,
    9745333502036885182948721476426681672824485116749773677578132663272671222208535509165202263434845456010113769163888451960762795872610761586158497478746499188923371236230622391443597246905174954432603649595988036676463727782430982391786902471092638076374957523729772068063510395068338908122054656,
    6764780978752436984649991996338470027953875753629137207455609149675282857913482577417375639181339451172007329492127738053914349684127610552891898991533593118152310746615774777700278932659862418792575541301056515990929142908138005477990724654503911814343736562477784899935897648142917307546191528299,
    3225698937780357395093449034181131300734544574442690977947676156015939970328562774503247041533658986945360717665170038223676923068775131777299866361772978620724896060040208821764034134198373269701110130213723494598385992499192372226126286212888917878052427165617155853048375081417031717748736,
    184907419653301490213592253880823439521785898189555912918144926679725300805450391417601621967437695934029670506948940984406358441990734024331533045142000853603029855367626942741039856825995317922632132948635105297954691286106713022331878378766691877425680941492112947311115381603938768523523767926784,
    26415370856390643259651948205847455613460007781473321054167406389236915330911035298774663502991479836264232377294873386160783398167193805341443280371088778398113188027271074941739414593259378014797722298665784631309371999225401507679103538978278161522370855880944443397412060380897532651268382654464,
    80891248078235832576104637261691088608884373794185374225758368598271973082984286444971318477511463695611747303032708981238084284821873566200997969129019381649192586936604439909375181667890613889916951874961088269543711882147045266553474171918653706230182384873839385728826485700837696077422823211008,
    161782515442411291012400097060130741200871143540969133394881734106408730232952874384470065942238850678192367214197387244855792809798687700165544931738743303995902418983826750948277799600173547820884845911775735776053202729078144087879134201501767643154220539405096084287488625502212777585140505247744,
    64561761667288428472920697595194672910218166445372360427099926614949501128215271379908810684458334331205089974057236043656774140733113753489216427184434020956709344775940870158125344605512439687603167804588925164821151449322753915956705534748508006903295558849201901598893541535501774792648894185472,
    10143410995908243793968248547431357548678420140839603691349218658560012259094505062570893613030965872720591096146367758648312970604795809414494268901640064715213607127318187114324055111801447003668166900914990610454568473733098057409780791668583074865399763583996015102624280909520672593449521069948928,
    178622917686634846929636053564935937104801920841841718201189660459319462060959242582209148701418715741973755237519231314654042366786903348052237597561944279067944090993910372291741491648880920400812666930428135621143254623438815003236225803963550053944429445006983652838510725495598585033338986168320,
    200950803690952472329324768476949540224831738654867410573309056931236680029688627955251083746870776606969601256924621344030727810820881597417395698491815538704968811558077993995776071442237943277694334145408646104408875215887860441374992560118396910981005374296046426858429223757154268283188533002240,
    78300579190844248937154806606180648185986743145847391277582856253863793291969878942551605821799834941389895548729687061285112105032571717259868198728147011681457278970554863738039004216400602129145577928826843555203306440850205194186376969895555766951966965948000913297560179807209497014629543280729570523415635604424223676525220726612849581061308416,
    82104108125618699173526038491882479352269235180900074156282721079251480914920607782064992626199583723502851114904780339974097710646633920997483556349565480920895747753828536798977986885216477778170953522297536307740862254520944761699174417585202283887425713285891005661902463101524505541612187975134290141161073519544734765836109848628795362310942533615616,
    430461986409643765451684698771578798457485062950039716673720209896956226498197594962480239056375847214934065026049393331879315410867355194290781667704839274352401377975650301712317551621457781262800348324303485270388928450565957988300625963755180464096695986000767051834413774952347424402715853495600077777850850333078210392720441853072074674838346201451936612352,
    268823704802550598278120810708866579079613055195380086424970244260495857751564248460348883314815443604318293263561435110619885465858983501539504816683420431736329686381405288447830997935969644352707084884386044509284838126439081775088645996494052706809552861805813730990288964294713227275156241961525355221035714191623654482560078084915018596352,
    550991342604845143484977717351477368489375851031018868197673233565833745991019774992262527958222518963210647367739180189504988466678174163610152168698360020390608486165093087612959641345488002721035228494197431557999922798455712672775209165623853079849055325645808828910339251909595769003071555209816658729688575662082774686408742702301016253921862497394134876160,
    525466292004198629027907386546070934426265271360191663712547762375402634915896640582756773969818244839017682326279467430881274951547646064502836152504811595603776031581677453937201649841112280242714279775421983486917432373303632315692507870034075133827551426220116777945608819897637787960005617408541567695811849861162266767718866718692622604408730029129728,
    8815861481673513306105079886215436587868811087208743927443594595224090525473002517664519159681084528901036347912626063688654353760807855941838146435224219107780039398133931816212730173975300771187898421828370642556964537705024373105942383803633731432913734768012215931551375009954798536597713319790940718716271176799539796901768464346486480849895317576657862082035,
    4203730336061248004517391827496772227799822236008985317466338149758199392311711777656917272832202957314740788676144715951236951428620543291322410540353323348140503214859105419758594771770368417676849180389742168363371585108394917897637364328768306247239671291029655395519439060298674352740590684822747119137651281157609814442007080056796192690194126447050752,
    235875950073059044636989338216207773831748239517513333096327109319133428487088118058992543870435612662483939703160448067955702728310739113028524061018940386496593811009701966588468472352557352560291666619634101217132380825911057423749129389341936201467056486441874998007749212365523552474300100585021722144073679230116569837991451889637541567372588176906485569159168,
    33696596431694834595809261190120161187033645176450348907526138476228432534200597737186405410226519560915665869618073135557777140075595386246127462070997298453220200008702042459436462998681820609338566721517253892487108176778989465217369802518258310893975907151231683382952373818933963920132216046830827026898365311790634986364324420125412990214424732683794277990400,
    83475188404577113942615496007405783948711228668040509252680098961031837876845798381794778812039378727806531100549954021843090491399457073744187532600190669406582205836851566581695692400134995146147660064969874661114493453075825726806588017637357469556980594451988442358359706472617755266890445349869494538204468678932640383720047842558898385772399924806764831178752,
    166950396711152047862651947449399850127860940109686424472723254531739949932811337672419296184737073246628193786152779735379677351036054827892268635981273744554875764147622125496937839307033145676686157333118063304740012153434128872311235455683096420641568771651941834907781021884472547631704727666094596144388876223937741639252055416088453017678357022569296098754560,
    100211550436180258917579888501609926230839750323021009188457819973925396817206476958819898002849943540758185707712921650308551465154759608622054336241138836147501187364822708825665640347358444602325645494252239806489001325144987773122861968835056919701831027333042977410299783768943011880351067208203552646233283094492957899948493054179277739142058052606086780813312,
    35156501966702602345088591374659895955673078910853156547413545410888369095893866377836180652937186650120794889311731560075378346208392072353557030493060824497006735383997873291653446235896448619258484574537140086864850779224489670824228395665427593650996808987320260084094715027857914634744483264000627596318876485867338596540490250454500563271646728538886503860797440,
    18931918623966399117034671060371683363328007916077276463487391906713479665661734964973311913665972943852093518230942686743524217445867277362137947911735339434659721355477782886694813111522156674535448173794466733614099884456097094876909586978215530257567024393722112290837464259891652270859776105338043033262086559274319496074281743501077247572250396666623333027339701321728,
    19851555241898624375304390473166001879604265895862741792211969702492046400609589313716134456287901354058332443212469272767570042624853741372950340187817082038687978565609024875611111472510418413928545534968882555336135130258098400514130938943166379043957955391903977905691332085762707915197065690399780747979491452543720768172108744050977819797009639001993737333483372039945322496]

/-- Witness for the kernel of `F8`. -/
private def vN : Fin 50 → Fin 2 → ℕ := pk [
    979723984921,
    1038167456461,
    298655197906,
    56590772650,
    947809319078,
    44591377720,
    749682184030,
    660083126426,
    617944188610,
    455490570764,
    814540606902,
    389643166724,
    940683617561,
    260362796058,
    854547503057,
    219020516468,
    675776864727,
    82923583212,
    374502442915,
    2510672403,
    726021705091,
    932170013681,
    277997605623,
    534854351752,
    79360056299,
    503386235556,
    8889151836,
    120867616721,
    703911017136,
    327417295222,
    82016788808,
    710087991839,
    433169359161,
    841841232198,
    604254791323,
    132414736220,
    1006398350391,
    648710431156,
    803263343288,
    501247141313,
    74862788000,
    781144227121,
    477845087482,
    283840029313,
    814507842295,
    868772596157,
    124311887178,
    285304700583,
    1,
    1048576]

/-- Witness for the left kernel of `T8v0`. -/
private def zN : Fin 5 → Fin 16 → ℕ := pk [
    2632172092170587074091986657200040207407837783441818082555334693915,
    1766848298107061242481761698768877516691419004482630017208851177254663722,
    1852673427797296189871336681420426951080153296015554680777817822573384366744861,
    1942668892225729071424314845010152868005181966293381153765103754044262205934162277247,
    2037035976334486086268446068470181828284890223573872163446396880075451548419785355482562794]

/-- Witness for the columns `0, 4, 8` of `U⁻¹ T`. -/
private def yN : Fin 16 → Fin 3 → ℕ := pk [
    15192412150766,
    1099512226969883714,
    0,
    0,
    35333971521541,
    1099504605343133035,
    118883255321298,
    1099473970833521349,
    263406365552640,
    1099421627923894644,
    352536402413990,
    1099398882633848206,
    1099440422457415867,
    20646825546442,
    454548731405122,
    1099362653499199291]

private def uN : Fin 16 → Fin 16 → ℕ := pk [
    11534338,
    13631491,
    19599671075874537472,
    21905516284111486976,
    35494225268871160544311912693760,
    40564831296561536994186249633792,
    62720861821603327004559682487508240099704832,
    150530080600745546032169268685044730818461696,
    286576750909016181705380149890828114881119355892421099520,
    366266558494586610274392986802134675768935320956147073024,
    69084876190077868545756430496184542330496002760384167245170683674624,
    539199103678445487346309509188374401635978755804328790598112746930176,
    314954576368394484806482547138398648735575697147188868595129408946652381129474048,
    1852554770844814390346549064668348770635524403612681375610544145473619044184537169920,
    454259158709412853038898352877624807560800916755982517541625807832895711570524049843492487168,
    841296128257118773005208927118278228983384469878582299760119459585284430509953703177724362752]

/-- Witness for the left kernel frame of `J8`. -/
private def hN : Fin 3 → Fin 64 → ℕ := pk [
    26750987772701783598278507299338776461254641262002834792165656981423742221938259671226652674918910744225742411521913918265984095603256313379800313436620175205300763037850282517788490422955805786115505259296112597295913219895639390972241899990339259795061840326570181824315014112299412042291032611447976708628144101476433761916797547458545911877033387943480759843370495,
    18931925387483183947526892975186751497878580260721589799598291578312668424248683858721113171395854216760991572150842236147154483233415350486594028527687456478818070639191557405420667189332934098270249444597226679886479399838005760604923459038065614664189915799447934492002867536669108300146552791319622172361598739875522090999302199512034631164873157670240776356042240527774,
    19851555241913708663476821257970323267011053393306932597191631638069832753878855045851354358258173287446670114525291331284746021426424732772467544359861644877543467167731107841768529008124172159141478774595180596883680541366185477523295872393837981069622912022047006834344467703947161116804264197786922996374625289424627624160884205727007544007768194342644674483195586361007304557]

/-- The pivot rows of the kernel of the first block of the frame. -/
private def kTop : Fin 3 → Fin 13 → ℕ := pk [
    1029523127832718402530808569767141735804647161395293283264868308041690132043598,
    840733654617740304868190567346802202270476490501353286197122481004357746137059,
    1541870594227275342783103013559812824917697357088609944406557323656620951238212]

/-- Witness for the kernel of the first block of the frame. -/
private def kN (i : Fin 16) (j : Fin 13) : ℕ :=
  if h : (i : ℕ) < 3 then kTop ⟨i, h⟩ j else if (i : ℕ) = j + 3 then 1 else 0

/-- Witness for the solution of `S X = W`, where `W` extends the first two columns of the kernel by
zero. -/
private def xN : Fin 64 → Fin 2 → ℕ := pk [
    207274606808,
    375958742426,
    440086005095,
    366905414562,
    963089507072,
    932033392976,
    268285354744,
    757355342171,
    1039628321777,
    472672948667,
    339790644316,
    774010269185,
    467642919191,
    218575732643,
    393951170784,
    663901419771,
    17279817315,
    258996242795,
    16232555994,
    1015704850062,
    466033831332,
    607307119526,
    682687677041,
    1043577003059,
    446246285953,
    938356892671,
    1027549849695,
    504545442641,
    746732969326,
    827799414144,
    31724471475,
    263046491544,
    925583084416,
    995392952010,
    603884016677,
    10812461320,
    256816053093,
    929532583515,
    117911540961,
    377728464289,
    565610294596,
    883903962700,
    745836303140,
    929209272132,
    16694572795,
    333561305139,
    19504855989,
    240592739810,
    643804640888,
    590380523529,
    814110004879,
    430617986407,
    104718831374,
    42225912407,
    99983121494,
    375107497972,
    244245953954,
    918387140090,
    793197203718,
    771781377402,
    742592621580,
    0,
    0,
    0]

/-- The last sixteen rows of `D` in the directions `0, 4, 8`. -/
private def dN (a : Fin 3) : Fin 16 → Fin 64 → ℕ := pk ((![[
    31320231676337699582634277980924365029318940587843636722041064454713641226058470207762761046521654351942372602552985031618865227702121206358069255249441852107623789802174958297110784242111800978938743831782199766085078076416044849042823570729290187686816487615663044523237319302416507910538212540808413408632100392235945473625605085282423474380341248,
    32841643250247479677560320668125746984983137445838729219450931201665811062255486456575044927117490233742325294094598832514783225002979446078118827392438739515603723015605409071351237697456623823291672252154851901922426829056030643629927768501036187843891285318081492573998095324850692198800516753190722898369813300889198760952442477905102477071840704462848,
    0,
    0,
    137747835651211285885487093536715728228896944034359689403887250638803166788808373424172689631148351470635800928564335859363121406646758673279847685543500491933005827040817779907994723716445683148271155523677808043299372753707103948633450905283657650129818816240653066459505660898007652040737497227595191849839271035458000432243999874541733947310026863731913261056,
    131366587935565512226525004701416628703901809399673501879884850265491734782608233736418974073968212111411807051518562344868653385556748121324391681994049996791326033489202558308442080038794306073768318414206818384535245243610893024340389346082654555721008026525664223686600681701581570990679107453716878839334336312041532187405327346139161798768769156251648,
    1101982685209189163277376069025821338846357946222641922242905941316619968968179676857468837687114600352182325805540019856615359865762546494563235652265493660090561567816601173673325141597252463598204939907398356149440811024433342861538649727390770741896022333008540598996315099679712752491172070267406603159970500375362075839300960480368257348641875615992424431724,
    525466306937758666380379591822695411091802615427623110147844572821772837769229033720709673616997825140178546493145047615413006472272443889591718511007116550165946358323081890350170783304332461558555247547522390795137830707011511475836242239771584529810262837955017444415797287232161724892099599817315044658274657965590383921830251642293918778561122825928704,
    8075466865045981201403185986164213218335522150152926251939325954049498595526469120215506655820072583994589515273660774403498500945110117120996130961549538964045635353291317630707073037638054831235255051373966249091379355743159504284965131650854768407416023157635136420873738128026783089473043237995748224788607265473275593844600763878381254261900742501898838343680,
    1153639223772909105960492146008787364026176462257069128892400597927521175369843435817433985550373641720541057919452219736109101902364804006387166907508531888777307355237697893122295163455516253843905649496553228215521886222155381394003664063582192840455679112441914086771611975929667152888359429520167810443135649440048766682199418143070334057453487437406026072064,
    3305948055626815805438181200042021231467399875285270849355846156510559575202573669591087084463543871808987977256548224093586649193875532587094144857186298288537601109324527261223473553518433333942148728886766157176770175018133270282086659590031955723811647068891599078830997575183606218805267138534877799882981975478514590745706678128403581931852734603589893226496,
    6611896899451581172610219924858810401583620355665090262690732710048968348542123291288752839860238490271291350827377861803640276138611258251536962444593136164992053858095785642182527378967081233809466231439705652982391197536364956711870885679219339664630722198281033247197606997678790230106929664955858852434279241734489824647609017218609326088909071310882514927616,
    2169528411504933440846739570634266559238632339007178949588704822336533926286669263736165462616910378885029182745516676394833209982501831684206320752484341660787985044040568006387825182882292539246038288459575242821265383884677387451210668362469856129275808269123340793185582204610359854601161239140701397984937941610021347840711819906995060862009368162172284174336,
    17215999995688868324106347203381287841601324419212969945290571196355241627727562911168036312277958701035549142417123401010098461011201042658027097025752909903231766166711535452071693694548872125584933965420469997702839559900933744527358971729093727488316069880661592332805609388514276903737264971938189716526729280015854631013525139302585153688754299945650446795800576,
    9780096331228233151188374508522061742794865430924576583445893707914111981500060287845278074301280002744941565615518102535284570040162691091283229046014600811474980482417521261331402214615249513817079317619186368916335000641647526853492204705554722300331412365717253164322238975642308652420542898446298354807508540384732063647452926709129412054228940946050975268864,
    11002609538508844954314818689115603471555644741706804719738377413814436238921131817943929482762450983569853372026882476803257080746564408519359827092422003638980882407839989220399876150294133908841410613370469615337386888723724347857303413194151589898777461598715696226948215276640220220034070292215626910370740808610356060565922562547910775703235359983650933309440], [
    46980347514506549354520878376349998189416304955037539273053104046932717660832824117871609841324709689019631108464779521324890046991191650216554927840613387631126235519860217906786775478360145021924946583352465818587444070459419802751825563489184096819954403957748892242279639772414179542173358544583702493715041302247287938048841165646292731884994560,
    49262464875371219495966084564359575701465391384533442780780931629116521353925439382221341160976898786873448709189564651352767905913835775817474300015399023548695823536472947851826849883996967426509972788585395198191147753626056579090298242061234703507080509084400502431840615553998970727613971609245400426049743148545252196927501674108727047629040055746560,
    0,
    0,
    17218462237921954332494812640290929938896265039470417272473761438555038707162285414647716003117336622446244130779987711808749727046303478810545016216654181201658581308654886087957815028574549259139053582438694808762804148329653997806484328294626360570121213932158284740371245012301144728760557555350940294559895405855398359113098025864593764322294582119506729043492864,
    16420805204302114708248862866091670447296662135579717550593190564966995848961314904686130842615412811571035878722202071638064341675599541604551581464183435692465835804213658763280415758966246066568772020322638922617923134722895428884533108646991512577115686007624317373808514867865929765685714120116272203919253823536131616843817502947941434766507328147805962240,
    17217429129154570748974485128901372805239052064719040771694732189544043941524043788075335261440728148670868113420946111141957267645145144068123106551694515651698901894546770127920086185560869337628373230165626282793176625243404718027876646037701132625714512657772002415935330685388256504330633527599521324794843750882442193861462618717364162451864770789536144500408839,
    16420345421296611243533567182635736424590757515224239467502900007504032237012924086159750220093006114499831397664467189858081708214828666956020966644901717120294231402040953974168452301519510019761050201841664286686405650208388085362475407635166528105253636110555215028778464124524228342481595718341922051707052581924720672217006449695074476142620964304002744320,
    17209250351412786812725690406897507485571175955993261400670545519737535129205134986451449637620373823839881088645874514594868091360353622926404995187516219005304940344958864206590912742698817423538059951092443665168964700919116906063660300516857926381079552733929475482466194005927223760824913822668039795200140348388444594763815915593093988424193296273594245737086976,
    17217221708512462396002315951230818955825170788365536009230178444521656908910788814227707992114486716012241564217191957625684526965123463215839663188100183441339350658893493932611733085267503225523626659192539038626270708265627538447448749960234282357188254976968181559298766331068712859414660491848912228632887807528026603942026733018189250956139269833457800650424320,
    17212745702742433010480347217387857676692305487823569717858910439497745582641244508911435316128614393840497144893848484712956066433239188106475956612357007418956965313656018760458490236101081871467214185097077267213011994494149135434754938375834990303168129541221325932287411648519216939977245065594617299696084412852989935073243967395373283754874999473995605056946176,
    17206976713120967123008699682677746773728935058098866238576384309567043292004688492776695726839001511611257329344108809222641964033588541394135114874613584640141759567350927752295242060022684492427009185342943821763892892894380563398993018481917092717841580069096214256313146959845755566766612342984810947559344227457076823177060658816414845883835231517954635687002112,
    1033108767383301638242424350261006531955069908653511233725884559404947644946468578086556881818208163417108938622412153961221065102323848993988258740295476218843562302047127601406013277594265835011710549196560441160973234263822725265155629412853672727085175767313245157524189524813633364955064759963826078456682086475367222245820263217143909668316720063069510696960,
    17217325818426380989027204580066886905550402496222693079167481835077755001865887870362212854897211416230979263301955789089797454489373912788056783616297439156242132383732877980401108399914372544091365106067627275641078683731508495237227297265211930311952937692378864443833750421085731963649220161974740061968564220175141376285915451972399347474390613540945507540533248,
    17202690110739903246655804885579019607520805905776144392964477775011808440521114271519215305511564072743926609975247714182773489669066775416790946841660788882581097350158512970144761147442704858488291854570746811325641071185839018991114269420258147801621613935546308700618648935169140501496708000806838055016885652522555480406868823144624105683580512608036944420536320,
    17200726404569253625155505289782430126550013266268560808789341805447959753260067172159826100533313822445574936191101975842404575560346554202584271325823963712655639850725040325284190531007048654293830897314677343948978477098206688203756945945365868817793908205090036073426816274992760137706510760645888900901480141315896252569673482840154529851958165142071856961945600], [
    12953744211667879574559712905107494599916697742365070425350392545909272835804831974663785764286190727564447276524996103075685993720695904780132640935911993010974474278713806403475384604865675237845154783482281821364172728035240439940186644818471060945846801549894072872358330169485801045079779163150836483307732757022488941220069376,
    13582985290493858492773525519185996257602251251898196086332213214219361673076887492665053821572156728346617867429474313778690516551672429050732364102014853983475570341276608263330604887431630278198721022244717143118758782472280279550721151277173111202352255781981727356206008415798743316645574515780051516320889183427613364028775466008576,
    0,
    0,
    56971169535911367640301896393863845071421071730595304344769421130911998303186451389470863652412433346051144155356718921139116330939026749933301258413864696538257224061116915724765126457655528107407756315067348590058071080881983082851589856899391007757850537665853706803033198916867470525494512376831528025536690931792321116991647276597248,
    59738601067287798234797201313092175209610421710980701848620940531767179532762036452165800325192019708268924533847326899452370045830720913338061300342576588037299606977109731023011317240462603040753195485828060115168731941706906293084188685788135825350695885383510216464697339587453224773740933810048496330905161230495064907570633534705235918848,
    911538712574167362253336768071642625974423762136932628754447331383973900937937708202268787892585867481141594801537924331971975455474756982242474214176693685056806125023998207637543732356139157677197171515559234128951795775114071795359919150617987274410092208033190820659407851202114571924853375152725661256678198570165707981050136815944131,
    2389544042689773306792912896760671987739723596265967814711682002025717522475579496013887128109187676239572439460092048214556265156736697326959285487808281677135608106965600746176799028987974534135408569180385580082500519178551186706331502075179090218120395927850201369410690123568081705974284215795150871489685251554541891047010572593536200343552,
    3449911888497827635828523728146967892850062583839323850203588064133370069780743992868998343675324142090947862442049510412718894198857545862405996681019482968309353103376204747306361738882128773875648531056274409471548163927406673939769662820348790550085117096395598445892478416552118089036763546009692724683587598613985081266622429045818696663040,
    12649649872682745940237487272738567024494662762473653663754098209067489261126873116639796285440927128387633218064026991620941691373897219933131965291607900045541433344595126795518664114829417344549949249285857159936025565853563723182213800306505517637770844000123105489658768704901811580359996627647102975666932170324078631420469626620032801832960,
    14932186054299921430849596293882309300676329759595639377894189141861340706098873190565603746414592820668266144725969961600182006086969924439533517255350246956947590697329041024502717923285698856421358823922730304585800004370446191744918811526166932571168625242416898689332892355235050983131525645585109070298916292509787708493741360316172582057410560,
    11290605172864748122343824249424780390055410412498071360603178471195449019442307147012469398208113456300973239767881158712224671357219580432815569925306445288018775527011355066433469473311212018761402326444088699878392930394972061029424476639130956234104621621589162341690594977902093169042232755048072246968434493322024231456142548814340187750400,
    14934261273231707556378840153396418246472640099810020196228227014288766272086005101138461005214748213530356071304154354167567867317840907397426779856749187356099676720254484660847144301691340585288045074278267336172479582136670407085158771811118078348198212062109727899786710416758806288182530944646339016603229494146467029669660941355802190313160704,
    14934396378764409185175864525517795081035768435301688222651410225273371005024487871493106768490001870447703124806339874153079481028970284213124966506117513086034371442145463941287824039797482667562064309236827498457948772833285360559660415033447705187327520690263795539739499249380193339774593893442368672242372492585587467037449411907432824315052032,
    6869952226100841871546528629410372622755889873390981349954877007716193586023393760909985191786869327960589146521857044884740738561673077991901723707636607737485299026084744250504431235695327540063139411127730560285830697283672189973631833985622742403992752600279901550315796545467101692032288238994849632327803537904978826813062240023206506266624,
    22327316890170187469609008605088116837223348430292645475040969690592411402134622151606647639403916300144151322848738777672789189536465477806325077178356086023693087899266797225040396423064609822868215840535707323279150226694412095187129464504015570527773685991264523943120457597368054227158773505634514169701050588393611454054641741502324213284864]] : Fin 3 → List ℕ) a)

/-- The last sixteen rows of `D X` in the directions `0, 4, 8`. -/
private def dxT (a : Fin 3) : Fin 16 → Fin 2 → ℕ := pk ((![[
    886513556981,
    1014971560465,
    0,
    0,
    95266687227,
    20615497647,
    151440241063,
    385959993779,
    974984333249,
    891187374464,
    724448128980,
    693235951654,
    722054920222,
    231879555079,
    170107881889,
    471899963211], [
    738299625187,
    86772308409,
    0,
    0,
    158886243086,
    695617680880,
    338461504100,
    456602818956,
    572177257209,
    117150446861,
    145437277957,
    145920253557,
    434976468117,
    891420095754,
    1008330517628,
    939669082775], [
    168991917225,
    110601824732,
    0,
    0,
    317771486169,
    342655216029,
    441229589119,
    549378554653,
    142034061092,
    3612184047,
    925584859922,
    151686145000,
    421640255449,
    143409868321,
    1545840637,
    1017795634391]] : Fin 3 → List ℕ) a)

private def dxN (a : Fin 3) (i : Fin 64) (j : Fin 2) : ℕ :=
  if h : 48 ≤ (i : ℕ) then dxT a ⟨i - 48, by omega⟩ j else 0

/-- The diagonal blocks of the image variation along the two kernel vectors. Row `i` lists the
block of line `i`. -/
private def duT (j : Fin 2) : Fin 8 → Fin 4 → ℕ := pk ((![[
    213381975632501917447916,
    782708325218577516188179,
    996090300850030854490367,
    365860479268875265913475,
    704142912567804309685666,
    312712888150852876082561,
    499150091000973695584706,
    229797757100497272931706], [
    305661789074671227974890,
    87257319522351785707866,
    392918009081048123653700,
    524423311437649050044247,
    901323236661573504131097,
    1066899540500395034807882,
    239753281427852342585226,
    732597328435327696399264]] : Fin 2 → List ℕ) j)

private def duN (j : Fin 2) (a b : Fin 16) : ℕ :=
  if (e8.symm a).1 = (e8.symm b).1 then
    duT j (e8.symm a).1 (finProdFinEquiv (m := 2) (n := 2) ((e8.symm a).2, (e8.symm b).2)) else 0

/-- The products `δU U⁻¹ T` in the columns `0, 4, 8`. -/
private def pN (j : Fin 2) : Fin 16 → Fin 3 → ℕ := pk ((![[
    394184621885083416,
    405700140431041615,
    0,
    0,
    1078446876990950750,
    1078343148986365333,
    623363425458187702,
    116716524783363888,
    8137251331248807,
    630796449208264084,
    274558405431994587,
    437014717878719388,
    248623393115747928,
    617983364954337690,
    173341192516110523,
    1035318913198536498], [
    397049195908316191,
    931972044948034229,
    0,
    0,
    678012180024397330,
    194836287181457857,
    518402047533443666,
    735541874806849199,
    1006116081200897581,
    1083459629414725622,
    849999225106686004,
    733890802764838611,
    785826040325419344,
    77239973137697275,
    315410067504632201,
    1079588156112234031]] : Fin 2 → List ℕ) j)

/-- The columns `0, 4, 8` of the two matrices spanning the pencil. -/
def resB : Fin 2 → Fin 5 → Fin 3 → ℕ :=
  ![![![548037, 899980, 64879], ![290834, 726200, 141521], ![919648, 418323, 870671], ![758640, 944053, 812492], ![256400, 866494, 334767]],
    ![![195353, 969790, 543219], ![732281, 237824, 333967], ![147990, 449977, 807967], ![784394, 809690, 38405], ![750708, 411142, 343120]]]

/-- The first two columns of `δR K` in the directions `0, 4, 8`. -/
def resA : Fin 3 → Fin 3 → Fin 2 → ℕ :=
  ![![![740406, 387089], ![874771, 633403], ![646885, 516503]],
    ![![323532, 328757], ![660678, 118004], ![592027, 734100]],
    ![![163695, 652834], ![783703, 454550], ![883715, 655742]]]

set_option maxRecDepth 10000
set_option maxHeartbeats 400000
private theorem check_s : ∀ i j, res (S8 i j) = sN i j := by
  decide +kernel
private theorem check_v : ∀ i j, dotN (fun k => res (F8 i k)) (fun k => vN k j) = 0 := by
  decide +kernel
private theorem check_t : ∀ i j, res (T8v0 i j) = sN (view8 i) (split8 (.inl (camCol j))) := by
  decide +kernel
private theorem check_z : ∀ i j,
    dotN (zN i) (fun k => sN (view8 k) (split8 (.inl (camCol j)))) = 0 := by decide +kernel
private theorem check_u : ∀ i j, res (U8n i j) = uN i j := by decide +kernel
private theorem check_y : ∀ i j, dotN (uN i) (fun k => yN k j) =
    sN (view8 i) (split8 (.inl (camCol (CubicPencil.cols j)))) := by decide +kernel
private theorem check_h : ∀ i j, dotN (hN i) (fun k => sN k (split8 (.inl j))) = 0 := by
  decide +kernel
private theorem check_k : ∀ i j, dotN (fun k => hN i (view8 k)) (fun k => kN k j) = 0 := by
  decide +kernel
private theorem check_x : ∀ (i : Fin 64) (j : Fin 2), dotN (sN i) (fun k => xN k j) =
    if h : (i : ℕ) < 16 then kN ⟨i, h⟩ (j.castLE (by decide)) else 0 := by decide +kernel
private theorem check_d : ∀ (a : Fin 3) (i : Fin 16) (k : Fin 64),
    res (D8 (![0, 4, 8] a) ⟨48 + i, by omega⟩ k) = dN a i k := by
  intro a
  fin_cases a <;> decide +kernel
private theorem check_dx : ∀ a i j, dotN (dN a i) (fun k => xN k j) = dxT a i j := by
  decide +kernel
private theorem check_a : ∀ a i j,
    (dotN (hN i) (fun k => dxN a k j) + resA a i j) % certPrime = 0 := by decide +kernel
private theorem check_du : ∀ j i s t, dotN (fun k => vN k j) (fun k => res (dUe k i s t)) =
    duT j i (finProdFinEquiv (m := 2) (n := 2) (s, t)) := by decide +kernel
private theorem check_p : ∀ j a t, dotN (duN j a) (fun k => yN k t) = pN j a t := by
  decide +kernel
private theorem check_b : ∀ j i t, dotN (zN i) (fun k => pN j k t) = resB j i t := by
  decide +kernel

set_option maxHeartbeats 80000
set_option maxRecDepth 1500

private theorem J8_mod : J8.map (Int.cast : ℤ → ZMod certPrime) =
    nm fun i j => sN i (split8 (.inl j)) := by
  refine map_eq_nm fun i j => ?_
  rw [← check_s]
  refine congrArg res ?_
  rw [S8, bordered, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

private theorem T8_mod : T8v0.map (Int.cast : ℤ → ZMod certPrime) =
    nm fun i j => sN (view8 i) (split8 (.inl (camCol j))) := map_eq_nm check_t

private theorem V8_mod : V8 (ZMod certPrime) = nm vN := by
  refine (eq_kernelMat _ vSplit8 units8_mod.v ((map_mul_nm check_v).trans nm_zero) ?_).symm
  exact eq_of_entries (by decide +kernel)

private theorem Z8_mod : Z8 (ZMod certPrime) = nm zN := by
  refine (eq_leftKernelMat _ zSplit8 units8_mod.z ?_ ?_).symm
  · rw [T8_mod]
    exact (nm_mul check_z).trans nm_zero
  · exact eq_of_entries (by decide +kernel)

private theorem Y8_mod : ((U8n.map (Int.cast : ℤ → ZMod certPrime))⁻¹ *
    T8v0.map (Int.cast : ℤ → ZMod certPrime)).submatrix id CubicPencil.cols = nm yN := by
  have h : (T8v0.map (Int.cast : ℤ → ZMod certPrime)).submatrix id CubicPencil.cols =
      U8n.map (Int.cast : ℤ → ZMod certPrime) * nm yN := by
    rw [T8_mod, map_eq_nm check_u, nm_mul check_y]
    rfl
  have h' : ((U8n.map (Int.cast : ℤ → ZMod certPrime))⁻¹ *
      T8v0.map (Int.cast : ℤ → ZMod certPrime)).submatrix id CubicPencil.cols =
      (U8n.map (Int.cast : ℤ → ZMod certPrime))⁻¹ *
        (T8v0.map (Int.cast : ℤ → ZMod certPrime)).submatrix id CubicPencil.cols := rfl
  rw [h', h, ← Matrix.mul_assoc, nonsing_inv_mul _ (U8n_isUnit units8_mod), Matrix.one_mul]

private theorem H8_mod : H8 (ZMod certPrime) = nm hN := by
  refine (eq_leftKernelMat _ split8 units8_mod.h ?_ ?_).symm
  · rw [J8_mod]
    exact (nm_mul check_h).trans nm_zero
  · exact eq_of_entries (by decide +kernel)

private theorem K8_mod : K8 (ZMod certPrime) = nm kN := by
  refine (eq_kernelMat _ kSplit8 units8_mod.k ?_ ?_).symm
  · have hR : R8 (ZMod certPrime) = nm fun i k => hN i (view8 k) := by
      rw [R8, H8_mod]
      rfl
    rw [hR]
    exact (nm_mul check_k).trans nm_zero
  · exact eq_of_entries (by decide +kernel)

private theorem D8_mod (a : Fin 3) :
    (D8 (![0, 4, 8] a)).map (Int.cast : ℤ → ZMod certPrime) * nm xN = nm (dxN a) := by
  ext i j
  have hdx : nm (dxN a) i j = ((dxN a i j : ℕ) : ZMod certPrime) := rfl
  rw [Matrix.mul_apply, hdx, dxN]
  by_cases hi : 48 ≤ (i : ℕ)
  · rw [dite_eq_left hi, ← check_dx, dotN_cast]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := check_d a ⟨i - 48, by omega⟩ k
    have hi' : (⟨48 + (i - 48 : ℕ), by omega⟩ : Fin 64) = i := Fin.ext (by simp only; omega)
    simp only [hi'] at hk
    rw [← hk, res_cast]
    rfl
  · rw [dite_eq_right hi, Nat.cast_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hrow : ∀ i : Fin 64, ¬ 48 ≤ (i : ℕ) → ((rowEquiv 4 (5 + 3)).symm i).1 ≠ 3 := by
      decide +kernel
    have h0 : D8 (![0, 4, 8] a) i k = 0 := by
      rw [D8, bordered, Matrix.submatrix_apply]
      rcases split8.symm k with q | q
      · exact dJ8_of_ne _ _ (hrow i hi) q
      · rfl
    rw [Matrix.map_apply, h0, Int.cast_zero, zero_mul]

private theorem varA8_col {L : Type*} [Field L] (u : Units8 L) (t : Fin 11)
    {X : Matrix (Fin 64) (Fin 2) L}
    (hX : S8.map (Int.cast : ℤ → L) * X =
      (1 : Matrix (Fin 64) (Fin 64) L).submatrix id view8 *
      (K8 L).submatrix id (Fin.castLE (by decide) : Fin 2 → Fin 13)) (i : Fin 3) (j : Fin 2) :
    varA8 L t i (j.castLE (by decide)) =
      (-(H8 L * (D8 t).map (Int.cast : ℤ → L) * X)) i j :=
  congrFun (congrFun ((solA8 u).value_submatrix_eq t
    (Fin.castLE (by decide) : Fin 2 → Fin 13) hX) i) j

/-- The first two columns of `δR K` modulo `p` in the directions `0, 4, 8`. -/
theorem varA8_mod (a i : Fin 3) (j : Fin 2) :
    varA8 (ZMod certPrime) (![0, 4, 8] a) i (j.castLE (by decide)) =
      (resA a i j : ZMod certPrime) := by
  have hX : S8.map (Int.cast : ℤ → ZMod certPrime) * nm xN =
      (1 : Matrix (Fin 64) (Fin 64) (ZMod certPrime)).submatrix id view8 *
        (K8 (ZMod certPrime)).submatrix id (Fin.castLE (by decide) : Fin 2 → Fin 13) := by
    rw [K8_mod, map_eq_nm check_s, nm_mul check_x]
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : (i : ℕ) < 16
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin 16)]
      · have hv : view8 ⟨i, hi⟩ = i := rfl
        rw [Matrix.submatrix_apply, hv, id_eq i, Matrix.one_apply_eq, one_mul]
        simp only [nm, of_apply, dite_eq_left hi, submatrix_apply, id_eq]
      · intro b _ hb
        have hne : i ≠ view8 b := by
          rintro rfl
          exact hb rfl
        rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne hne, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp only [nm, of_apply, dite_eq_right hi, Nat.cast_zero]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      have hne : i ≠ view8 b := by
        rintro rfl
        exact hi b.isLt
      rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne hne, zero_mul]
  rw [varA8_col units8_mod _ hX, H8_mod, Matrix.mul_assoc, D8_mod]
  have hc := congrArg (Nat.cast : ℕ → ZMod certPrime) (check_a a i j)
  rw [ZMod.natCast_mod, Nat.cast_add, dotN_cast, Nat.cast_zero] at hc
  rw [Matrix.neg_apply, Matrix.mul_apply]
  simp only [nm, of_apply]
  have aux (x y : ZMod certPrime) (e : x + y = 0) : -x = y := by
    rw [← neg_add_cancel_left x y, e, add_zero]
  exact aux _ _ hc

/-- The minor of test (A) for eight lines. -/
theorem minorA8_mod : (minorA8 (ZMod certPrime)).det = 692652 := by
  have hi : ∀ c : Fin 3, finProdFinEquiv.symm ((![0,1,13] : Fin 3 → Fin (3*13)) c) =
      ((![0,0,1] : Fin 3 → Fin 3) c,
       ((![0,1,0] : Fin 3 → Fin 2) c).castLE (by decide)) := by decide +kernel
  have h : minorA8 (ZMod certPrime) = of fun a c : Fin 3 =>
      (resA a (![0,0,1] c) (![0,1,0] c) : ZMod certPrime) := by
    ext a c
    rw [minorA8, submatrix_apply, flatA8, of_apply, hi, of_apply]
    exact varA8_mod a _ _
  rw [h, det_fin_three]
  decide +kernel

/-- The minor of the direction `0` for the sum of the images. -/
theorem minorJ8_mod : (minorJ8 (ZMod certPrime)).det = 758919 := by
  have hi : ∀ i : Fin 2, (![(0,0),(0,1)] : Fin 2 → Fin 11 × Fin 3) i =
      ((![0,4,8] : Fin 3 → Fin 11) 0, i.castLE (by decide)) := by decide +kernel
  have hj : ∀ j : Fin 2, (![0,1] : Fin 2 → Fin 13) j = j.castLE (by decide) := by decide +kernel
  have h : minorJ8 (ZMod certPrime) = of fun i j : Fin 2 =>
      (resA 0 (i.castLE (by decide)) j : ZMod certPrime) := by
    ext i j
    rw [minorJ8, submatrix_apply, joinA8, of_apply, hi, hj, of_apply]
    exact varA8_mod 0 _ j
  rw [h, det_fin_two]
  decide +kernel

private theorem dU8_mod (j : Fin 2) :
    (∑ k, V8 (ZMod certPrime) k j • (dU8 k).map (Int.cast : ℤ → ZMod certPrime)) =
      nm (duN j) := by
  ext a b
  obtain ⟨⟨i, s⟩, rfl⟩ := e8.surjective a
  obtain ⟨⟨i', t⟩, rfl⟩ := e8.surjective b
  have hr : nm (duN j) (e8 (i, s)) (e8 (i', t)) =
      ((duN j (e8 (i, s)) (e8 (i', t)) : ℕ) : ZMod certPrime) := rfl
  rw [hr, duN, Equiv.symm_apply_apply, Equiv.symm_apply_apply, V8_mod, Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.map_apply, dU8_apply, smul_eq_mul]
  by_cases h : i = i'
  · subst h
    simp only [ite_true]
    have hd := check_du j i s t
    rw [← hd, dotN_cast]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [res_cast]
    rfl
  · simp only [h, ite_false, Int.cast_zero, mul_zero, Finset.sum_const_zero, Nat.cast_zero]

private theorem restrictB {L : Type*} [Field L]
    (Z : Matrix (Fin 5) (Fin 16) L) (U : Matrix (Fin 16) (Fin 16) L)
    (Y T : Matrix (Fin 16) (Fin 11) L) :
    (Z * (U * Y - T)).submatrix id CubicPencil.cols =
      Z * (U * Y.submatrix id CubicPencil.cols - T.submatrix id CubicPencil.cols) := rfl

/-- The columns `0, 4, 8` of the two matrices of test (B) modulo `p`. -/
theorem varB8_mod (j : Fin 2) (i : Fin 5) (t : Fin 3) :
    varB8 (ZMod certPrime) (fun k => V8 (ZMod certPrime) k j) i (CubicPencil.cols t) =
      (resB j i t : ZMod certPrime) := by
  have hT : (∑ k, V8 (ZMod certPrime) k j • (dT8 k).map (Int.cast : ℤ → ZMod certPrime)).submatrix
      id CubicPencil.cols = 0 := by
    ext a t
    rw [Matrix.submatrix_apply, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.smul_apply, Matrix.map_apply, dT8_cols, Int.cast_zero, smul_zero]
  have h : (varB8 (ZMod certPrime) fun k => V8 (ZMod certPrime) k j).submatrix id
      CubicPencil.cols = nm (resB j) := by
    rw [varB8, restrictB, hT, dU8_mod, Y8_mod, Z8_mod, sub_zero]
    exact (congrArg (nm zN * ·) (nm_mul (check_p j))).trans (nm_mul (check_b j))
  have he := congrFun (congrFun h i) t
  rw [submatrix_apply, id_eq] at he
  exact he


private theorem check_g : ∀ i k : Fin 4, (of fun s t : Fin 3 =>
    CubicPencil.dirA (ZMod certPrime) k * (resB 0 (CubicPencil.rows i s) t : ZMod certPrime) +
      CubicPencil.dirB (ZMod certPrime) k *
        (resB 1 (CubicPencil.rows i s) t : ZMod certPrime)).det =
    entry (!![299041, 765004, 388552, 129736; 466432, 5604, 411661, 152058;
      231352, 454851, 187808, 663404; 755634, 169993, 665778, 451324] :
        Matrix (Fin 4) (Fin 4) (ZMod certPrime)) i k := by
  intro i k
  rw [det_fin_three]
  revert i k
  decide +kernel

/-- The sixteen values of the cubic minors printed in the appendix. -/
theorem tableB8_mod : tableB8 (ZMod certPrime) =
    !![299041, 765004, 388552, 129736; 466432, 5604, 411661, 152058;
      231352, 454851, 187808, 663404; 755634, 169993, 665778, 451324] := by
  ext i k
  have hg := check_g i k
  unfold entry at hg
  rw [tableB8, CubicPencil.table, of_apply, CubicPencil.minors, ← hg]
  refine congrArg Matrix.det ?_
  ext s t
  rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    varB8_mod, varB8_mod]
  rfl

/-- The determinant of the table of test (B) for eight lines. -/
theorem det_tableB8_mod : (tableB8 (ZMod certPrime)).det = 947358 := by
  rw [tableB8_mod, det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three]
  decide +kernel

end Checks

/-! ### Characteristic zero -/

section Generic

variable (L : Type*) [Field L] [CharZero L]

/-- All entries of `δR K` in all eleven directions, with their common scale `s² k`. -/
theorem commonScaleA8 : CommonScale certPrime L (scaleA S8 B8 view8 kSplit8)
    (fun x : Fin 11 × Fin 3 × Fin 13 => numA S8 B8 D8 view8 kSplit8 x.1 x.2.1 x.2.2)
    (fun x => varA8 (ZMod certPrime) x.1 x.2.1 x.2.2) (fun x => varA8 L x.1 x.2.1 x.2.2) :=
  commonScaleA (solA8 units8_mod) (solA8 (units8 L)) S8_ne units8_mod.k.ne_zero

/-- All entries of test (B) on the basis of the kernel, with their common scale `z f u`. -/
theorem commonScaleB8 : CommonScale certPrime L (scaleB F8 vSplit8 T8v0 zSplit8 U8n)
    (fun x : Fin 2 × Fin 5 × Fin 11 =>
      numB F8 vSplit8 T8v0 zSplit8 U8n dT8 dU8 x.1 x.2.1 x.2.2)
    (fun x => varB8 (ZMod certPrime) (fun k => V8 (ZMod certPrime) k x.1) x.2.1 x.2.2)
    (fun x => varB8 L (fun k => V8 L k x.1) x.2.1 x.2.2) :=
  commonScaleB dT8 dU8 (solB8 units8_mod) (solB8 (units8 L)) units8_mod.v.ne_zero
    units8_mod.z.ne_zero (U8n_isUnit units8_mod).ne_zero

private def indexA : Fin 3 → Fin 3 → Fin 11 × Fin 3 × Fin 13 :=
  fun a j : Fin 3 =>
    ((![0, 4, 8] : Fin 3 → Fin 11) a,
      finProdFinEquiv.symm ((![0, 1, 13] : Fin 3 → Fin (3 * 13)) j))

omit [CharZero L] in
private theorem minorA8_eq : minorA8 L =
    of fun i j => (fun x : Fin 11 × Fin 3 × Fin 13 => varA8 L x.1 x.2.1 x.2.2)
      (indexA i j) := rfl

theorem minorA8_ne : (minorA8 L).det ≠ 0 := by
  rw [minorA8_eq]
  refine (commonScaleA8 L).det_ne_zero indexA ?_
  rw [← minorA8_eq, minorA8_mod]
  decide +kernel

private def indexJ : Fin 2 → Fin 2 → Fin 11 × Fin 3 × Fin 13 :=
  fun i j : Fin 2 =>
    (((![(0, 0), (0, 1)] : Fin 2 → Fin 11 × Fin 3) i).1,
      ((![(0, 0), (0, 1)] : Fin 2 → Fin 11 × Fin 3) i).2, (![0, 1] : Fin 2 → Fin 13) j)

omit [CharZero L] in
private theorem minorJ8_eq : minorJ8 L =
    of fun i j => (fun x : Fin 11 × Fin 3 × Fin 13 => varA8 L x.1 x.2.1 x.2.2)
      (indexJ i j) := rfl

theorem minorJ8_ne : (minorJ8 L).det ≠ 0 := by
  rw [minorJ8_eq]
  refine (commonScaleA8 L).det_ne_zero indexJ ?_
  rw [← minorJ8_eq, minorJ8_mod]
  decide +kernel

/-- Test (A) for eight lines. The variations of the first conormal block over the eleven
directions of the last camera span a space of dimension at least `3 = d + 1`. -/
theorem three_le_rank_flatA8 : 3 ≤ (flatA8 L).rank := by
  simpa using card_le_rank_of_minor (flatA8 L) ![0, 4, 8] ![0, 1, 13] (minorA8_ne L)

theorem two_le_rank_joinA8 : 2 ≤ (joinA8 L).rank := by
  simpa using card_le_rank_of_minor (joinA8 L) ![(0, 0), (0, 1)] ![0, 1] (minorJ8_ne L)

/-- The conormal space of the first view has dimension `b = 5`. -/
theorem finrank_conormal8 : Module.finrank L (conormal8 L) = 5 := by
  have h := LinearMap.finrank_range_add_finrank_ker (T8v0.map (Int.cast : ℤ → L)).vecMulLinear
  rw [range_vecMulLinear, ← rank_eq_finrank_span_row, T8v0_rank L, Module.finrank_fin_fun] at h
  change 11 + Module.finrank L (conormal8 L) = 16 at h
  omega

/-- Restriction to the kernel of `R8` maps `N₁` onto a space of dimension at most two. The rows of
`R8`, which span `P₁`, are in its kernel. -/
theorem finrank_map_conormal8_le :
    Module.finrank L ((conormal8 L).map (K8 L).vecMulLinear) ≤ 2 := by
  let f := (K8 L).vecMulLinear.domRestrict (conormal8 L)
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict, finrank_conormal8] at h
  let r : Fin 3 → LinearMap.ker f := fun i =>
    ⟨⟨R8 L i, R8_mem (units8 L) i⟩, congrFun (units8 L).kernels.2.2.1 i⟩
  have hr : LinearIndependent L r :=
    LinearIndependent.of_comp ((conormal8 L).subtype ∘ₗ (LinearMap.ker f).subtype)
      (R8_linearIndependent (units8 L))
  have h3 := hr.fintype_card_le_finrank
  rw [Fintype.card_fin] at h3
  omega

/-- The images of the maps `P₁ → N₁ / P₁` of test (A) together span `N₁ / P₁`. The quotient is
represented by restriction to the kernel of `R8`. -/
theorem span_joinA8 : Submodule.span L (Set.range (joinA8 L).row) =
    (conormal8 L).map (K8 L).vecMulLinear := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨⟨t, i⟩, rfl⟩
    exact ⟨(dH8 L t).submatrix id view8 i,
      mem_conormal8.mpr (congrFun (dR8_mul_T8 (units8 L) t) i), rfl⟩
  · rw [← rank_eq_finrank_span_row]
    exact (finrank_map_conormal8_le L).trans (two_le_rank_joinA8 L)

/-- The represented quotient has dimension `b - c = 2`. -/
theorem finrank_map_conormal8 :
    Module.finrank L ((conormal8 L).map (K8 L).vecMulLinear) = 2 := by
  refine (finrank_map_conormal8_le L).antisymm ?_
  rw [← span_joinA8, ← rank_eq_finrank_span_row]
  exact two_le_rank_joinA8 L

theorem rank_joinA8 : (joinA8 L).rank = 2 := by
  rw [rank_eq_finrank_span_row, span_joinA8, finrank_map_conormal8]

omit [CharZero L] in
/-- The table as determinants of integer combinations of the entries on the basis. -/
theorem tableB8_eq : tableB8 L = of fun i k : Fin 4 => (of fun s t : Fin 3 =>
    ∑ j : Fin 2, ((![CubicPencil.dirA ℤ k, CubicPencil.dirB ℤ k] j : ℤ) : L) *
      varB8 L (fun l => V8 L l j) (CubicPencil.rows i s) (CubicPencil.cols t)).det := by
  have hA (k : Fin 4) : ((CubicPencil.dirA ℤ k : ℤ) : L) = CubicPencil.dirA L k := by
    fin_cases k <;> simp [CubicPencil.dirA]
  have hB (k : Fin 4) : ((CubicPencil.dirB ℤ k : ℤ) : L) = CubicPencil.dirB L k := by
    fin_cases k <;> simp [CubicPencil.dirB]
  ext i k
  rw [tableB8, CubicPencil.table, of_apply, CubicPencil.minors, of_apply]
  refine congrArg Matrix.det ?_
  ext s t
  rw [of_apply, Fin.sum_univ_two]
  change _ = ((CubicPencil.dirA ℤ k : ℤ) : L) * _ + ((CubicPencil.dirB ℤ k : ℤ) : L) * _
  rw [hA, hB]
  rfl

/-- The table of test (B) is regular in characteristic zero. The scale of its determinant is the
twelfth power of `z f u`. -/
theorem tableB8_ne : (tableB8 L).det ≠ 0 := by
  have h1 := (commonScaleB8 L).sum (Y := Fin 4 × Fin 5 × Fin 11) (ι := Fin 2)
    (fun y j => (![CubicPencil.dirA ℤ y.1, CubicPencil.dirB ℤ y.1] : Fin 2 → ℤ) j)
    (fun y j => (j, y.2))
  have h2 := h1.det (Y := Fin 4 × Fin 4) (ι := Fin 3)
    (fun y s t => (y.2, CubicPencil.rows y.1 s, CubicPencil.cols t))
  have h3 : (tableB8 (ZMod certPrime)).det ≠ 0 := by
    rw [det_tableB8_mod]
    decide +kernel
  rw [tableB8_eq] at h3 ⊢
  exact h2.det_ne_zero (ι := Fin 4) (fun i k => (i, k)) h3

variable {L}

/-- Test (B) for eight lines. The rank is at least three in every nonzero direction that fixes the
first three images. -/
theorem three_le_rank_varB8 {v : Fin 50 → L} (hv : F8.map (Int.cast : ℤ → L) *ᵥ v = 0)
    (h0 : v ≠ 0) : 3 ≤ (varB8 L v).rank := by
  have h := eq_comb_V8 (units8 L) hv
  have hab : v 48 ≠ 0 ∨ v 49 ≠ 0 := by
    by_contra! hc
    rw [hc.1, hc.2, zero_smul, zero_smul, add_zero] at h
    exact h0 h
  rw [h, varB8_comb]
  exact CubicPencil.appendix_three_le_rank (tableB8_ne L) _ _ hab

end Generic

end Unlabeled.EightJet
